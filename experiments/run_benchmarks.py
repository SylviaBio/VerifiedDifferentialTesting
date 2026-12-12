"""Reproducible empirical benchmarks for Verified Differential Testing (Section 11.2).

Compares five approaches under unified exact rational semantics:
1. Exact symbolic polynomial expansion
2. Full grid {0, ..., d}^n
3. Random differential testing (sound for refutation only; NEVER proves equivalence)
4. Deterministic sparse hitting set (P0-P4) + independent certificate checking
5. Structured block-disjoint depth-4 hitting set (P5) + independent certificate checking

Outputs:
- experiments/results/benchmark_results.json
- experiments/results/summary.md
"""

from __future__ import annotations

import itertools
import json
import random
import sys
import time
import tracemalloc
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.vdt import (  # noqa: E402
    BlockSumOfProducts,
    Budget,
    Equivalent,
    ExprProgram,
    NotEquivalent,
    SLP,
    SLPBuilder,
    Unknown,
    certificate_size_bytes,
    check_block_eq_certificate,
    check_eq_certificate,
    check_neq_certificate,
    const,
    eval_program,
    expand_poly,
    infer_block_bounds,
    infer_bounds,
    poly_max_var_degree,
    poly_sparsity,
    sparse_hitting_set_analytical_params,
    structured_p5_analytical_params,
    var,
    verify_block_equivalence,
    verify_equivalence,
)


# ---------------------------------------------------------------------------
# Baseline Implementations (Expansion, Full Grid, Random Differential Testing)
# ---------------------------------------------------------------------------


def run_symbolic_expansion(P: Any, Q: Any, max_terms: int = 100_000) -> dict[str, Any]:
    tracemalloc.start()
    t0 = time.perf_counter()
    try:
        poly_p = expand_poly(P, max_terms=max_terms)
        poly_q = expand_poly(Q, max_terms=max_terms)
        elapsed = time.perf_counter() - t0
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        eq = poly_p == poly_q
        return {
            "status": "Equivalent" if eq else "NotEquivalent",
            "total_time_sec": elapsed,
            "peak_memory_kb": round(peak / 1024.0, 2),
            "true_sparsity_p": poly_sparsity(poly_p),
            "true_sparsity_q": poly_sparsity(poly_q),
            "true_degree_p": poly_max_var_degree(poly_p),
            "true_degree_q": poly_max_var_degree(poly_q),
        }
    except OverflowError as exc:
        elapsed = time.perf_counter() - t0
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        return {
            "status": "Unknown",
            "reason": str(exc),
            "total_time_sec": elapsed,
            "peak_memory_kb": round(peak / 1024.0, 2),
        }


def run_full_grid(P: Any, Q: Any, max_queries: int = 50_000) -> dict[str, Any]:
    d1, _ = infer_bounds(P)
    d2, _ = infer_bounds(Q)
    d = max(d1, d2)
    n = P.num_vars
    theoretical_points = (d + 1) ** n

    tracemalloc.start()
    t0 = time.perf_counter()
    queries = 0
    gen_time = 0.0
    eval_time = 0.0
    max_coord_bits = 0
    total_input_bits = 0

    grid_iter = itertools.product(range(d + 1), repeat=n)
    while True:
        tg0 = time.perf_counter()
        try:
            pt = next(grid_iter)
        except StopIteration:
            gen_time += time.perf_counter() - tg0
            break
        gen_time += time.perf_counter() - tg0

        if queries >= max_queries:
            elapsed = time.perf_counter() - t0
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            return {
                "status": "Unknown",
                "reason": f"grid query budget exhausted ({max_queries} < {theoretical_points})",
                "theoretical_points": theoretical_points,
                "queries_evaluated": queries,
                "generation_time_sec": gen_time,
                "eval_time_sec": eval_time,
                "total_time_sec": elapsed,
                "max_coord_bits": max_coord_bits,
                "total_input_bits": total_input_bits,
                "peak_memory_kb": round(peak / 1024.0, 2),
            }

        bits = [max(1, c.bit_length()) for c in pt]
        max_coord_bits = max(max_coord_bits, max(bits))
        total_input_bits += sum(bits)

        te0 = time.perf_counter()
        vp = eval_program(P, pt)
        vq = eval_program(Q, pt)
        eval_time += time.perf_counter() - te0
        queries += 1

        if vp != vq:
            elapsed = time.perf_counter() - t0
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            return {
                "status": "NotEquivalent",
                "theoretical_points": theoretical_points,
                "queries_evaluated": queries,
                "queries_to_first_ce": queries,
                "generation_time_sec": gen_time,
                "eval_time_sec": eval_time,
                "total_time_sec": elapsed,
                "max_coord_bits": max_coord_bits,
                "total_input_bits": total_input_bits,
                "peak_memory_kb": round(peak / 1024.0, 2),
            }

    elapsed = time.perf_counter() - t0
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return {
        "status": "Equivalent",
        "theoretical_points": theoretical_points,
        "queries_evaluated": queries,
        "generation_time_sec": gen_time,
        "eval_time_sec": eval_time,
        "total_time_sec": elapsed,
        "max_coord_bits": max_coord_bits,
        "total_input_bits": total_input_bits,
        "peak_memory_kb": round(peak / 1024.0, 2),
    }


def run_random_diff_testing(
    P: Any,
    Q: Any,
    num_samples: int = 200,
    seed: int = 20261212,
) -> dict[str, Any]:
    """Random differential testing baseline.

    EXPLICITLY sound for refutation only; passing all random tests returns
    ``NoCounterexampleFound (Incomplete)`` and NEVER proves equivalence.
    """
    d1, _ = infer_bounds(P)
    d2, _ = infer_bounds(Q)
    bound_range = max(100, 2 * max(d1, d2))
    n = P.num_vars
    rng = random.Random(seed)

    tracemalloc.start()
    t0 = time.perf_counter()
    gen_time = 0.0
    eval_time = 0.0
    max_coord_bits = 0
    total_input_bits = 0

    for q_idx in range(1, num_samples + 1):
        tg0 = time.perf_counter()
        pt = tuple(rng.randint(1, bound_range) for _ in range(n))
        gen_time += time.perf_counter() - tg0

        bits = [c.bit_length() for c in pt]
        max_coord_bits = max(max_coord_bits, max(bits))
        total_input_bits += sum(bits)

        te0 = time.perf_counter()
        vp = eval_program(P, pt)
        vq = eval_program(Q, pt)
        eval_time += time.perf_counter() - te0

        if vp != vq:
            elapsed = time.perf_counter() - t0
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            return {
                "status": "NotEquivalent",
                "sound_for_refutation_only": True,
                "queries_evaluated": q_idx,
                "queries_to_first_ce": q_idx,
                "generation_time_sec": gen_time,
                "eval_time_sec": eval_time,
                "total_time_sec": elapsed,
                "max_coord_bits": max_coord_bits,
                "total_input_bits": total_input_bits,
                "peak_memory_kb": round(peak / 1024.0, 2),
            }

    elapsed = time.perf_counter() - t0
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return {
        "status": "NoCounterexampleFound (Incomplete)",
        "sound_for_refutation_only": True,
        "queries_evaluated": num_samples,
        "generation_time_sec": gen_time,
        "eval_time_sec": eval_time,
        "total_time_sec": elapsed,
        "max_coord_bits": max_coord_bits,
        "total_input_bits": total_input_bits,
        "peak_memory_kb": round(peak / 1024.0, 2),
    }


def run_p0_sparse(
    P: Any,
    Q: Any,
    budget: Budget | None = None,
    dedup: bool = True,
) -> dict[str, Any]:
    tracemalloc.start()
    res = verify_equivalence(P, Q, budget=budget, dedup=dedup)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    out: dict[str, Any] = {
        "status": type(res).__name__,
        "theoretical_points": res.stats.get("theoretical_points"),
        "queries_evaluated": res.stats.get("queries_evaluated", 0),
        "generation_time_sec": res.stats.get("generation_time_sec", 0.0),
        "eval_time_sec": res.stats.get("eval_time_sec", 0.0),
        "total_time_sec": res.stats.get("total_time_sec", 0.0),
        "max_coord_bits": res.stats.get("max_coord_bits_seen", 0),
        "total_input_bits": res.stats.get("total_input_bits", 0),
        "peak_memory_kb": round(peak / 1024.0, 2),
    }
    if isinstance(res, Equivalent):
        tc0 = time.perf_counter()
        valid = check_eq_certificate(P, Q, res.cert)
        check_t = time.perf_counter() - tc0
        assert valid, "Generated EqCertificate failed independent check!"
        out["cert_size_bytes"] = certificate_size_bytes(res.cert)
        out["cert_check_time_sec"] = check_t
        out["cert_valid"] = valid
    elif isinstance(res, NotEquivalent):
        tc0 = time.perf_counter()
        valid = check_neq_certificate(P, Q, res.cert)
        check_t = time.perf_counter() - tc0
        assert valid, "Generated NeqCertificate failed independent check!"
        out["queries_to_first_ce"] = res.cert.queries_used
        out["cert_size_bytes"] = certificate_size_bytes(res.cert)
        out["cert_check_time_sec"] = check_t
        out["cert_valid"] = valid
    else:
        assert isinstance(res, Unknown)
        out["reason"] = res.reason
    return out


def run_p5_structured(
    P: BlockSumOfProducts,
    Q: BlockSumOfProducts,
    budget: Budget | None = None,
    dedup: bool = True,
) -> dict[str, Any]:
    tracemalloc.start()
    res = verify_block_equivalence(P, Q, budget=budget, dedup=dedup)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    out: dict[str, Any] = {
        "status": type(res).__name__,
        "theoretical_points": res.stats.get("theoretical_points"),
        "queries_evaluated": res.stats.get("queries_evaluated", 0),
        "generation_time_sec": res.stats.get("generation_time_sec", 0.0),
        "eval_time_sec": res.stats.get("eval_time_sec", 0.0),
        "total_time_sec": res.stats.get("total_time_sec", 0.0),
        "max_coord_bits": res.stats.get("max_coord_bits_seen", 0),
        "total_input_bits": res.stats.get("total_input_bits", 0),
        "peak_memory_kb": round(peak / 1024.0, 2),
    }
    if isinstance(res, Equivalent):
        tc0 = time.perf_counter()
        valid = check_block_eq_certificate(P, Q, res.cert)  # type: ignore[arg-type]
        check_t = time.perf_counter() - tc0
        assert valid, "Generated BlockEqCertificate failed independent check!"
        out["cert_size_bytes"] = certificate_size_bytes(res.cert)
        out["cert_check_time_sec"] = check_t
        out["cert_valid"] = valid
    elif isinstance(res, NotEquivalent):
        tc0 = time.perf_counter()
        valid = check_neq_certificate(P, Q, res.cert)
        check_t = time.perf_counter() - tc0
        assert valid, "Generated NeqCertificate failed independent check!"
        out["queries_to_first_ce"] = res.cert.queries_used
        out["cert_size_bytes"] = certificate_size_bytes(res.cert)
        out["cert_check_time_sec"] = check_t
        out["cert_valid"] = valid
    else:
        assert isinstance(res, Unknown)
        out["reason"] = res.reason
    return out


# ---------------------------------------------------------------------------
# Benchmark Constructors
# ---------------------------------------------------------------------------


def make_e06_pair(
    m: int,
    factor_degree: int = 1,
    equivalent: bool = True,
) -> tuple[BlockSumOfProducts, BlockSumOfProducts]:
    """Construct prod_{j=0}^{m-1} (x_j^factor_degree + 1) vs equivalent scalar-rescaled
    or mutated factorization.
    """
    blocks = tuple((j,) for j in range(m))

    def build_factor(j: int, exp: int, add_const: Fraction, scale: Fraction) -> SLP:
        b = SLPBuilder(m)
        pw = b.pow_repeated_squaring(b.var(j), exp)
        sm = b.add(pw, b.const(add_const))
        if scale != 1:
            sm = b.mul(b.const(scale), sm)
        return b.build(sm)

    p_term = tuple(build_factor(j, factor_degree, Fraction(1), Fraction(1)) for j in range(m))
    P = BlockSumOfProducts(m, blocks, (p_term,), name=f"E06_m{m}_d{factor_degree}_P")

    if equivalent:
        # Nontrivial rational rescaling with product == 1
        scales: list[Fraction] = []
        prod_scale = Fraction(1)
        for j in range(m - 1):
            sc = Fraction(j + 2, j + 1)
            scales.append(sc)
            prod_scale *= sc
        scales.append(Fraction(1, 1) / prod_scale)
        q_term = tuple(
            build_factor(j, factor_degree, Fraction(1), scales[j]) for j in range(m)
        )
    else:
        q_term = tuple(
            build_factor(
                j,
                factor_degree,
                Fraction(2) if j == m - 1 else Fraction(1),
                Fraction(1),
            )
            for j in range(m)
        )

    Q = BlockSumOfProducts(
        m,
        blocks,
        (q_term,),
        name=f"E06_m{m}_d{factor_degree}_{'Qeq' if equivalent else 'Qneq'}",
    )
    return P, Q


def make_high_degree_sparse_pair(
    n: int,
    d: int,
    equivalent: bool = True,
) -> tuple[SLP, SLP]:
    """Build compact repeated-squaring SLP for x_0^d + x_{n-1}^d (vs x_0^d + x_{n-1}^{d-1})."""
    def build_one(exp_last: int, label: str) -> SLP:
        b = SLPBuilder(n, name=label)
        p0 = b.pow_repeated_squaring(b.var(0), d)
        pn = b.pow_repeated_squaring(b.var(n - 1), exp_last)
        return b.build(b.add(p0, pn))

    P = build_one(d, f"hd_n{n}_d{d}_P")
    Q = build_one(d if equivalent else max(0, d - 1), f"hd_n{n}_d{d}_Q")
    return P, Q


def build_comparative_suite() -> list[dict[str, Any]]:
    x, y, z = var(0), var(1), var(2)
    cases: list[dict[str, Any]] = []

    # E01 - E05
    cases.append({
        "id": "E01_sq_sum_eq",
        "expected": "Equivalent",
        "P": ExprProgram(2, (x + y) * (x + y)),
        "Q": ExprProgram(2, x * x + const(2) * x * y + y * y),
        "p5_pair": None,
    })
    cases.append({
        "id": "E02_sq_sum_neq",
        "expected": "NotEquivalent",
        "P": ExprProgram(2, (x + y) * (x + y)),
        "Q": ExprProgram(2, x * x + x * y + y * y),
        "p5_pair": None,
    })
    cases.append({
        "id": "E03_zero_cancel",
        "expected": "Equivalent",
        "P": ExprProgram(1, x - x),
        "Q": ExprProgram(1, const(0)),
        "p5_pair": None,
    })
    cases.append({
        "id": "E04_const_d0",
        "expected": "Equivalent",
        "P": ExprProgram(3, const(Fraction(11, 7))),
        "Q": ExprProgram(3, const(Fraction(11, 7))),
        "p5_pair": None,
    })
    cases.append({
        "id": "E05_x1_minus_x2",
        "expected": "NotEquivalent",
        "P": ExprProgram(2, x - y),
        "Q": ExprProgram(2, const(0)),
        "p5_pair": None,
    })

    # Shared DAG cancellation
    b_dag = SLPBuilder(2, name="dag_cancel")
    rx, ry = b_dag.var(0), b_dag.var(1)
    t = b_dag.add(rx, ry)
    t2 = b_dag.mul(t, t)
    rhs = b_dag.add(b_dag.add(b_dag.mul(rx, rx), b_dag.mul(b_dag.const(2), b_dag.mul(rx, ry))), b_dag.mul(ry, ry))
    cases.append({
        "id": "SLP_dag_cancel_eq",
        "expected": "Equivalent",
        "P": b_dag.build(b_dag.sub(t2, rhs)),
        "Q": ExprProgram(2, const(0)),
        "p5_pair": None,
    })

    # High-degree sparse SLP (n=4, d=16, s=2)
    hd_p, hd_q_eq = make_high_degree_sparse_pair(n=4, d=16, equivalent=True)
    _, hd_q_neq = make_high_degree_sparse_pair(n=4, d=16, equivalent=False)
    cases.append({
        "id": "SLP_hd_n4_d16_eq",
        "expected": "Equivalent",
        "P": hd_p,
        "Q": hd_q_eq,
        "p5_pair": None,
    })
    cases.append({
        "id": "SLP_hd_n4_d16_neq",
        "expected": "NotEquivalent",
        "P": hd_p,
        "Q": hd_q_neq,
        "p5_pair": None,
    })

    # E06 factorized benchmarks (m=4 and m=6)
    e06_4_p, e06_4_q = make_e06_pair(m=4, factor_degree=1, equivalent=True)
    cases.append({
        "id": "E06_prod_m4_eq",
        "expected": "Equivalent",
        "P": e06_4_p.to_slp(),
        "Q": e06_4_q.to_slp(),
        "p5_pair": (e06_4_p, e06_4_q),
    })

    e06_6_p, e06_6_q_eq = make_e06_pair(m=6, factor_degree=1, equivalent=True)
    cases.append({
        "id": "E06_prod_m6_eq",
        "expected": "Equivalent",
        "P": e06_6_p.to_slp(),
        "Q": e06_6_q_eq.to_slp(),
        "p5_pair": (e06_6_p, e06_6_q_eq),
    })

    _, e06_6_q_neq = make_e06_pair(m=6, factor_degree=1, equivalent=False)
    cases.append({
        "id": "E06_prod_m6_neq",
        "expected": "NotEquivalent",
        "P": e06_6_p.to_slp(),
        "Q": e06_6_q_neq.to_slp(),
        "p5_pair": (e06_6_p, e06_6_q_neq),
    })

    # P5 k=2 diagonal-vanishing inequivalent
    p_diag2 = BlockSumOfProducts(2, ((0,), (1,)), ((x, y + const(1)),))
    q_diag2 = BlockSumOfProducts(2, ((0,), (1,)), ((x + const(1), y),))
    cases.append({
        "id": "P5_k2_diag_vanish_neq",
        "expected": "NotEquivalent",
        "P": p_diag2.to_slp(),
        "Q": q_diag2.to_slp(),
        "p5_pair": (p_diag2, q_diag2),
    })

    # P5 k=3 equivalent 3-term cancellation
    g, h = y + const(3), z - const(2)
    p_k3_eq = BlockSumOfProducts(3, ((0,), (1,), (2,)), ((x + const(1), g, h), (x + const(2), g, h)))
    q_k3_eq = BlockSumOfProducts(3, ((0,), (1,), (2,)), ((const(2) * x + const(3), g, h),))
    cases.append({
        "id": "P5_k3_cancel_eq",
        "expected": "Equivalent",
        "P": p_k3_eq.to_slp(),
        "Q": q_k3_eq.to_slp(),
        "p5_pair": (p_k3_eq, q_k3_eq),
    })

    # P5 k=3 inequivalent diagonal-vanishing
    p_k3_neq = BlockSumOfProducts(
        3, ((0,), (1,), (2,)), ((x, y, z + const(1)), (x + const(1), y + const(1), z))
    )
    q_k3_neq = BlockSumOfProducts(
        3, ((0,), (1,), (2,)), ((const(2) * x + const(1), y, z + const(1)),)
    )
    cases.append({
        "id": "P5_k3_diag_vanish_neq",
        "expected": "NotEquivalent",
        "P": p_k3_neq.to_slp(),
        "Q": q_k3_neq.to_slp(),
        "p5_pair": (p_k3_neq, q_k3_neq),
    })

    # P5 multi-variable blocks with high-degree SLP factors: (x0^8 + x1^8)(x2^8 + x3^8)
    blocks_mv = ((0, 1), (2, 3))

    def mv_factor(i: int, j: int, scale: Fraction) -> SLP:
        b = SLPBuilder(4)
        pi = b.pow_repeated_squaring(b.var(i), 8)
        pj = b.pow_repeated_squaring(b.var(j), 8)
        sm = b.add(pi, pj)
        return b.build(b.mul(b.const(scale), sm) if scale != 1 else sm)

    p_mv = BlockSumOfProducts(
        4, blocks_mv, ((mv_factor(0, 1, Fraction(1)), mv_factor(2, 3, Fraction(1))),)
    )
    q_mv = BlockSumOfProducts(
        4, blocks_mv, ((mv_factor(0, 1, Fraction(5, 2)), mv_factor(2, 3, Fraction(2, 5))),)
    )
    cases.append({
        "id": "P5_mv_d8_eq",
        "expected": "Equivalent",
        "P": p_mv.to_slp(),
        "Q": q_mv.to_slp(),
        "p5_pair": (p_mv, q_mv),
    })

    return cases


# ---------------------------------------------------------------------------
# Experiment Runners
# ---------------------------------------------------------------------------


def run_suite_a() -> list[dict[str, Any]]:
    cases = build_comparative_suite()
    p0_budget = Budget(max_queries=20_000, max_primes=5_000, max_time_sec=5.0)
    p5_budget = Budget(max_queries=50_000, max_primes=5_000, max_time_sec=5.0)

    rows: list[dict[str, Any]] = []
    for case in cases:
        P, Q = case["P"], case["Q"]
        d1, s1 = infer_bounds(P)
        d2, s2 = infer_bounds(Q)
        static_d, static_s = max(d1, d2), max(s1, s2, 1)

        exp_res = run_symbolic_expansion(P, Q, max_terms=100_000)
        grid_res = run_full_grid(P, Q, max_queries=20_000)
        rand_res = run_random_diff_testing(P, Q, num_samples=200)
        p0_res = run_p0_sparse(P, Q, budget=p0_budget, dedup=True)
        p5_res = (
            run_p5_structured(case["p5_pair"][0], case["p5_pair"][1], budget=p5_budget, dedup=True)
            if case["p5_pair"] is not None
            else None
        )

        # Verify soundness invariants against ground truth
        expected = case["expected"]
        if exp_res["status"] in ("Equivalent", "NotEquivalent"):
            assert exp_res["status"] == expected
        if grid_res["status"] in ("Equivalent", "NotEquivalent"):
            assert grid_res["status"] == expected
        if rand_res["status"] == "NotEquivalent":
            assert expected == "NotEquivalent"
        assert rand_res["status"] != "Equivalent"
        if p0_res["status"] in ("Equivalent", "NotEquivalent"):
            assert p0_res["status"] == expected
        if p5_res is not None and p5_res["status"] in ("Equivalent", "NotEquivalent"):
            assert p5_res["status"] == expected

        true_s = max(exp_res.get("true_sparsity_p", 0), exp_res.get("true_sparsity_q", 0))
        true_d = max(exp_res.get("true_degree_p", 0), exp_res.get("true_degree_q", 0))
        sparsity_gap = (
            round(static_s / true_s, 2) if (exp_res["status"] != "Unknown" and true_s > 0) else None
        )

        rows.append({
            "id": case["id"],
            "expected": expected,
            "num_vars": P.num_vars,
            "static_d": static_d,
            "static_s": static_s,
            "true_d": true_d if exp_res["status"] != "Unknown" else None,
            "true_s": true_s if exp_res["status"] != "Unknown" else None,
            "sparsity_overapprox_ratio": sparsity_gap,
            "expansion": exp_res,
            "grid": grid_res,
            "random": rand_res,
            "p0_sparse": p0_res,
            "p5_structured": p5_res,
        })
    return rows


def run_suite_b_high_degree_scaling() -> list[dict[str, Any]]:
    """Scaling Table 1: High-degree sparse programs x_0^d + x_3^d (n=4, s=2) as d = 2^r grows."""
    n = 4
    s = 2
    degrees = [2, 4, 8, 16, 32, 64, 256, 1024, 65536]
    rows: list[dict[str, Any]] = []

    for d in degrees:
        grid_points = (d + 1) ** n
        p0_params, p0_exact = sparse_hitting_set_analytical_params(n=n, d=d, s=s)
        # P5 comparison on 2 blocks of 2 variables: (x0^d + x1^d)(x2^d + x3^d), k=2, s=2, m=2, max_block_vars=2
        p5_params, p5_exact = structured_p5_analytical_params(
            m=2, d=d, s=s, k=2, max_block_vars=2
        )

        live_p0: dict[str, Any] | None = None
        if d <= 32:
            P, Q = make_high_degree_sparse_pair(n=n, d=d, equivalent=True)
            live_p0 = run_p0_sparse(P, Q, budget=Budget(max_time_sec=5.0), dedup=True)
            assert live_p0["status"] == "Equivalent"

        rows.append({
            "n": n,
            "d": d,
            "s": s,
            "grid_points": grid_points,
            "p0_L": p0_params.L,
            "p0_K": p0_params.K,
            "p0_p_max": p0_params.p_max,
            "p0_p_max_exact": p0_exact,
            "p0_points": p0_params.max_points,
            "p0_max_coord_bits": p0_params.max_coord_bits,
            "p5_2x2_K": p5_params.K,
            "p5_2x2_points": p5_params.max_points,
            "p5_2x2_max_coord_bits": p5_params.max_coord_bits,
            "p5_p_max_exact": p5_exact,
            "live_p0": live_p0,
        })
    return rows


def run_suite_c_e06_scaling() -> dict[str, list[dict[str, Any]]]:
    """Scaling Table 2: Factorized E06 prod_{j=1}^m (x_j^d + 1) for d=1 and d=4 as m grows."""
    results: dict[str, list[dict[str, Any]]] = {"d1": [], "d4": []}

    for d_label, factor_d, m_list, live_max_m in [
        ("d1", 1, [2, 4, 6, 8, 10, 12, 16, 20], 10),
        ("d4", 4, [2, 4, 6, 8, 10, 12, 16], 8),
    ]:
        for m in m_list:
            # Flat static bounds for prod_{j=1}^m (x_j^{factor_d} + 1)
            flat_d = m * factor_d
            flat_s = 2 ** m
            expansion_terms = 2 ** m
            grid_true_deg_points = (factor_d + 1) ** m
            grid_static_deg_points = (flat_d + 1) ** m
            p0_params, p0_exact = sparse_hitting_set_analytical_params(n=m, d=flat_d, s=flat_s)
            p5_params, p5_exact = structured_p5_analytical_params(
                m=m, d=factor_d, s=2, k=2, max_block_vars=1
            )

            live_p5_eq: dict[str, Any] | None = None
            live_p5_neq: dict[str, Any] | None = None
            if m <= live_max_m:
                P, Q_eq = make_e06_pair(m=m, factor_degree=factor_d, equivalent=True)
                _, Q_neq = make_e06_pair(m=m, factor_degree=factor_d, equivalent=False)
                live_p5_eq = run_p5_structured(P, Q_eq, budget=Budget(max_time_sec=5.0), dedup=True)
                assert live_p5_eq["status"] == "Equivalent"
                live_p5_neq = run_p5_structured(P, Q_neq, budget=Budget(max_time_sec=5.0), dedup=True)
                assert live_p5_neq["status"] == "NotEquivalent"

            results[d_label].append({
                "m": m,
                "factor_d": factor_d,
                "expansion_terms": expansion_terms,
                "grid_true_deg_points": grid_true_deg_points,
                "grid_static_deg_points": grid_static_deg_points,
                "p0_static_s": flat_s,
                "p0_K": p0_params.K,
                "p0_points": p0_params.max_points,
                "p0_p_max_exact": p0_exact,
                "p5_K": p5_params.K,
                "p5_theoretical_points": p5_params.max_points,
                "p5_max_coord_bits": p5_params.max_coord_bits,
                "p5_p_max_exact": p5_exact,
                "live_p5_eq": live_p5_eq,
                "live_p5_neq": live_p5_neq,
            })
    return results


def run_suite_d_budget_sweep() -> dict[str, list[dict[str, Any]]]:
    """Measure Unknown rate and confirm 0% false Equivalent under varying query & bit budgets."""
    cases = build_comparative_suite()

    query_sweep: list[dict[str, Any]] = []
    for q_lim in [1, 5, 10, 25, 50, 100, 500, 2000]:
        eq_cnt = 0
        neq_cnt = 0
        unk_cnt = 0
        false_eq = 0
        for case in cases:
            res = verify_equivalence(
                case["P"],
                case["Q"],
                budget=Budget(max_queries=q_lim, max_primes=2000, max_time_sec=2.0),
                dedup=True,
            )
            if isinstance(res, Equivalent):
                eq_cnt += 1
                if case["expected"] != "Equivalent":
                    false_eq += 1
            elif isinstance(res, NotEquivalent):
                neq_cnt += 1
                assert case["expected"] == "NotEquivalent"
            else:
                unk_cnt += 1
        assert false_eq == 0
        total = len(cases)
        query_sweep.append({
            "max_queries": q_lim,
            "total_cases": total,
            "equivalent": eq_cnt,
            "not_equivalent": neq_cnt,
            "unknown": unk_cnt,
            "unknown_rate": round(unk_cnt / total, 4),
            "false_equivalent": false_eq,
        })

    bit_sweep: list[dict[str, Any]] = []
    for b_lim in [4, 16, 64, 256, 1024, 4096]:
        eq_cnt = 0
        neq_cnt = 0
        unk_cnt = 0
        false_eq = 0
        for case in cases:
            res = verify_equivalence(
                case["P"],
                case["Q"],
                budget=Budget(max_coord_bits=b_lim, max_queries=20_000, max_primes=2000, max_time_sec=2.0),
                dedup=True,
            )
            if isinstance(res, Equivalent):
                eq_cnt += 1
                if case["expected"] != "Equivalent":
                    false_eq += 1
            elif isinstance(res, NotEquivalent):
                neq_cnt += 1
                assert case["expected"] == "NotEquivalent"
            else:
                unk_cnt += 1
        assert false_eq == 0
        total = len(cases)
        bit_sweep.append({
            "max_coord_bits": b_lim,
            "total_cases": total,
            "equivalent": eq_cnt,
            "not_equivalent": neq_cnt,
            "unknown": unk_cnt,
            "unknown_rate": round(unk_cnt / total, 4),
            "false_equivalent": false_eq,
        })

    return {"query_budget_sweep": query_sweep, "bit_budget_sweep": bit_sweep}


# ---------------------------------------------------------------------------
# Markdown Summary Formatter
# ---------------------------------------------------------------------------


def _fmt_int(v: int | None) -> str:
    if v is None:
        return "—"
    if v >= 10**9:
        # Exact rounded scientific notation from arbitrary-precision integer (no float overflow!)
        s = str(v)
        exp = len(s) - 1
        shift = exp - 2
        # Round half-up to 3 significant digits (1 digit before decimal, 2 after)
        q, r = divmod(v, 10**shift)
        if 2 * r >= 10**shift:
            q += 1
        if q == 1000:
            q = 100
            exp += 1
        qs = str(q)
        return f"{qs[0]}.{qs[1:3]}e+{exp}"
    return f"{v:,}"


def _fmt_ms(sec: float | None) -> str:
    if sec is None:
        return "—"
    return f"{sec * 1000.0:.2f} ms"


def format_summary_md(results: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# Verified Differential Testing (VDT) — Empirical Benchmark Summary")
    lines.append("")
    lines.append("All results below are measured directly from exact rational (`fractions.Fraction`) executions of `experiments/run_benchmarks.py`.")
    lines.append("Random differential testing is explicitly marked **refutation-only** (`NoCE` never implies equivalence).")
    lines.append("")

    # Table 1: Comparative Suite A
    lines.append("## 1. End-to-End Comparative Benchmarks (Suite A)")
    lines.append("")
    lines.append(
        "| Case | Expected | Static $(d, s)$ | True $(d, s)$ | Gap | Expansion | Grid | Random (200) | P0 Sparse (Queries / Time / Cert) | P5 Structured (Queries / Time / Cert) |"
    )
    lines.append("|---|---|---:|---:|---:|---|---|---|---|---|")
    for r in results["suite_a_comparative"]:
        static_ds = f"({r['static_d']}, {r['static_s']})"
        true_ds = f"({r['true_d']}, {r['true_s']})" if r["true_s"] is not None else "—"
        gap = f"{r['sparsity_overapprox_ratio']}x" if r["sparsity_overapprox_ratio"] is not None else "—"

        exp_s = f"{r['expansion']['status']} ({_fmt_ms(r['expansion']['total_time_sec'])})"

        g = r["grid"]
        grid_s = (
            f"{g['status']} ({_fmt_int(g['queries_evaluated'])}q, {_fmt_ms(g['total_time_sec'])})"
            if g["status"] != "Unknown"
            else f"Unknown (>{_fmt_int(g['queries_evaluated'])}q / {_fmt_int(g['theoretical_points'])})"
        )

        rd = r["random"]
        rand_lbl = "NotEq" if rd["status"] == "NotEquivalent" else "NoCE (Incomp.)"
        rand_s = f"{rand_lbl} ({rd['queries_evaluated']}q)"

        p0 = r["p0_sparse"]
        if p0["status"] == "Unknown":
            p0_s = f"Unknown ({_fmt_int(p0['queries_evaluated'])}q / {_fmt_int(p0['theoretical_points'])})"
        else:
            p0_s = (
                f"{p0['status']} ({_fmt_int(p0['queries_evaluated'])}q, "
                f"{_fmt_ms(p0['total_time_sec'])}, {_fmt_int(p0.get('cert_size_bytes'))} B, "
                f"chk {_fmt_ms(p0.get('cert_check_time_sec'))})"
            )

        p5 = r["p5_structured"]
        if p5 is None:
            p5_s = "N/A"
        elif p5["status"] == "Unknown":
            p5_s = f"Unknown ({_fmt_int(p5['queries_evaluated'])}q)"
        else:
            p5_s = (
                f"{p5['status']} ({_fmt_int(p5['queries_evaluated'])}q, "
                f"{_fmt_ms(p5['total_time_sec'])}, {_fmt_int(p5.get('cert_size_bytes'))} B, "
                f"chk {_fmt_ms(p5.get('cert_check_time_sec'))})"
            )

        lines.append(
            f"| `{r['id']}` | {r['expected']} | {static_ds} | {true_ds} | {gap} | {exp_s} | {grid_s} | {rand_s} | {p0_s} | {p5_s} |"
        )

    lines.append("")

    # Table 2: High-Degree Sparse Scaling
    lines.append("## 2. High-Degree Sparse Scaling (`n = 4, s = 2`, $x_0^d + x_3^d$ vs Grid & P5)")
    lines.append("")
    lines.append(
        "| Degree $d$ | Grid $(d+1)^4$ | P0 $K$ | P0 Points ($2sK$) | P0 Max Bits | P5 (2×2 blocks, $k=2$) Points | Live P0 Queries / Time / Max Bits |"
    )
    lines.append("|---:|---:|---:|---:|---:|---:|---|")
    for r in results["suite_b_high_degree_scaling"]:
        live = r["live_p0"]
        live_s = (
            f"{_fmt_int(live['queries_evaluated'])}q / {_fmt_ms(live['total_time_sec'])} / {live['max_coord_bits']}b"
            if live is not None
            else "(analytical)"
        )
        lines.append(
            f"| {r['d']} | {_fmt_int(r['grid_points'])} | {_fmt_int(r['p0_K'])} | {_fmt_int(r['p0_points'])} | {_fmt_int(r['p0_max_coord_bits'])} | {_fmt_int(r['p5_2x2_points'])} | {live_s} |"
        )

    lines.append("")

    # Table 3: Factorized E06 Scaling
    lines.append("## 3. Factorized Benchmark Scaling — E06 ($\\prod_{j=1}^m (x_j^d + 1)$, $k=2$)")
    lines.append("")
    for label, title in [("d1", "### 3.1 Degree $d = 1$ Factors: $\\prod_{j=1}^m (x_j + 1)$"), ("d4", "### 3.2 Degree $d = 4$ Factors: $\\prod_{j=1}^m (x_j^4 + 1)$")]:
        lines.append(title)
        lines.append("")
        lines.append(
            "| $m$ | Expansion ($2^m$) | Grid $(d+1)^m$ | P0 Static $s=2^m$ | P0 Points | P5 Theory Points | Live P5 Eq (Dedup Q / Time / Cert / Check) | Live P5 Neq (CE Q) |"
        )
        lines.append("|---:|---:|---:|---:|---:|---:|---|---|")
        for r in results["suite_c_e06_scaling"][label]:
            leq = r["live_p5_eq"]
            lneq = r["live_p5_neq"]
            leq_s = (
                f"{_fmt_int(leq['queries_evaluated'])}q / {_fmt_ms(leq['total_time_sec'])} / {_fmt_int(leq['cert_size_bytes'])} B / {_fmt_ms(leq['cert_check_time_sec'])}"
                if leq is not None
                else "(analytical)"
            )
            lneq_s = f"{lneq['queries_to_first_ce']}q ({_fmt_ms(lneq['total_time_sec'])})" if lneq is not None else "—"
            lines.append(
                f"| {r['m']} | {_fmt_int(r['expansion_terms'])} | {_fmt_int(r['grid_true_deg_points'])} | {_fmt_int(r['p0_static_s'])} | {_fmt_int(r['p0_points'])} | {_fmt_int(r['p5_theoretical_points'])} | {leq_s} | {lneq_s} |"
            )
        lines.append("")

    # Table 4: Budget Sweep
    lines.append("## 4. Budget Sweep (`Unknown` Rate & Zero False-Equivalence Guarantee, T15d)")
    lines.append("")
    lines.append("### 4.1 Varying Query Budget (`max_queries`)")
    lines.append("")
    lines.append("| `max_queries` | Total Cases | Equivalent | NotEquivalent | Unknown | `Unknown` Rate | False Equivalent |")
    lines.append("|---:|---:|---:|---:|---:|---:|---:|")
    for r in results["suite_d_budget_sweep"]["query_budget_sweep"]:
        lines.append(
            f"| {r['max_queries']} | {r['total_cases']} | {r['equivalent']} | {r['not_equivalent']} | {r['unknown']} | {r['unknown_rate'] * 100:.1f}% | {r['false_equivalent']} |"
        )
    lines.append("")

    lines.append("### 4.2 Varying Coordinate Bit-Length Budget (`max_coord_bits`)")
    lines.append("")
    lines.append("| `max_coord_bits` | Total Cases | Equivalent | NotEquivalent | Unknown | `Unknown` Rate | False Equivalent |")
    lines.append("|---:|---:|---:|---:|---:|---:|---:|")
    for r in results["suite_d_budget_sweep"]["bit_budget_sweep"]:
        lines.append(
            f"| {r['max_coord_bits']} | {r['total_cases']} | {r['equivalent']} | {r['not_equivalent']} | {r['unknown']} | {r['unknown_rate'] * 100:.1f}% | {r['false_equivalent']} |"
        )
    lines.append("")

    return "\n".join(lines)


def main() -> None:
    t_start = time.perf_counter()
    print("Running Suite A: End-to-End Comparative Benchmarks...")
    suite_a = run_suite_a()
    print(f"  Completed {len(suite_a)} comparative cases.")

    print("Running Suite B: High-Degree Sparse Scaling...")
    suite_b = run_suite_b_high_degree_scaling()
    print(f"  Completed {len(suite_b)} scaling points.")

    print("Running Suite C: Factorized E06 Scaling (P0 vs Grid vs P5)...")
    suite_c = run_suite_c_e06_scaling()
    print(f"  Completed d=1 ({len(suite_c['d1'])} pts) and d=4 ({len(suite_c['d4'])} pts).")

    print("Running Suite D: Budget Sweep (Unknown Rate & Soundness)...")
    suite_d = run_suite_d_budget_sweep()
    print("  Completed query and bit-length sweeps.")

    total_elapsed = time.perf_counter() - t_start

    results = {
        "metadata": {
            "exact_arithmetic": "fractions.Fraction",
            "random_seed": 20261212,
            "total_benchmark_time_sec": round(total_elapsed, 4),
        },
        "suite_a_comparative": suite_a,
        "suite_b_high_degree_scaling": suite_b,
        "suite_c_e06_scaling": suite_c,
        "suite_d_budget_sweep": suite_d,
    }

    results_dir = Path(__file__).resolve().parent / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    json_path = results_dir / "benchmark_results.json"
    md_path = results_dir / "summary.md"

    json_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    md_path.write_text(format_summary_md(results), encoding="utf-8")

    print(f"\nDone in {total_elapsed:.2f}s.")
    print(f"Saved JSON: {json_path}")
    print(f"Saved Markdown: {md_path}")


if __name__ == "__main__":
    main()
