"""End-to-end verified differential testing algorithms (P4.2 & P5) with strict budget enforcement."""

from __future__ import annotations

import itertools
import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Union

from .certificate import BlockEqCertificate, EqCertificate, NeqCertificate
from .hitting_set import (
    ceil_log2_succ,
    iter_first_primes,
    kronecker_weights,
    _p5_points_per_prime,
)
from .programs import (
    BlockSumOfProducts,
    ExprProgram,
    Program,
    SLP,
    eval_block_program,
    eval_program,
)
from .static_analysis import infer_block_bounds, infer_bounds


@dataclass(frozen=True)
class Budget:
    """Resource limits enforced strictly before and during verification.

    Whenever any budget is exhausted prior to completing the full hitting set
    (and without finding a real counterexample), the verifier MUST return ``Unknown``
    and NEVER ``Equivalent`` (T15d).
    """

    max_queries: int | None = None
    max_coord_bits: int | None = None
    max_total_bits: int | None = None
    max_time_sec: float | None = None
    max_primes: int | None = None
    max_hitting_set_size: int | None = None


@dataclass(frozen=True)
class Equivalent:
    cert: EqCertificate | BlockEqCertificate
    stats: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class NotEquivalent:
    cert: NeqCertificate
    stats: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class Unknown:
    reason: str
    stats: dict[str, Any] = field(default_factory=dict)


VerificationResult = Union[Equivalent, NotEquivalent, Unknown]


def _time_exhausted(start: float, budget: Budget | None) -> bool:
    if budget is None or budget.max_time_sec is None:
        return False
    return (time.perf_counter() - start) >= budget.max_time_sec


def _is_supported_general(prog: object) -> bool:
    return isinstance(prog, (ExprProgram, SLP, BlockSumOfProducts)) and prog.num_vars >= 1


def verify_equivalence(
    P: Program,
    Q: Program,
    budget: Budget | None = None,
    dedup: bool = False,
) -> VerificationResult:
    """Verify exact equivalence ``P == Q`` using the P0-P4 sparse hitting set ``H_{n, d, s}``.

    Budget limits are checked before and during bound inference, prime generation,
    point construction, and exact evaluation. Never returns ``Equivalent`` unless
    every single point of ``H_{n, d, s}`` has been evaluated with ``P(x) == Q(x)``.
    """
    t0 = time.perf_counter()
    stats: dict[str, Any] = {
        "method": "sparse_p0_p4",
        "dedup": dedup,
        "queries_evaluated": 0,
        "max_coord_bits_seen": 0,
        "total_input_bits": 0,
        "analysis_time_sec": 0.0,
        "generation_time_sec": 0.0,
        "eval_time_sec": 0.0,
        "total_time_sec": 0.0,
    }

    if not (_is_supported_general(P) and _is_supported_general(Q)):
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("unsupported program model", stats=stats)
    if P.num_vars != Q.num_vars:
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown(
            f"input dimension mismatch: {P.num_vars} vs {Q.num_vars}",
            stats=stats,
        )

    if _time_exhausted(t0, budget):
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("time budget exhausted before static analysis", stats=stats)

    # 1. Conservative static analysis (P4.1)
    ta0 = time.perf_counter()
    d1, s1 = infer_bounds(P)
    if _time_exhausted(t0, budget):
        stats["analysis_time_sec"] = time.perf_counter() - ta0
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("time budget exhausted during static analysis", stats=stats)
    d2, s2 = infer_bounds(Q)
    stats["analysis_time_sec"] = time.perf_counter() - ta0

    n = P.num_vars
    d = max(d1, d2)
    s = max(s1, s2, 1)
    L = n * ceil_log2_succ(d)
    K = s * (2 * s - 1) * L + 1
    theoretical_points = 2 * s * K

    stats.update(
        {
            "num_vars": n,
            "degree_bound": d,
            "sparsity_bound": s,
            "L": L,
            "K": K,
            "theoretical_points": theoretical_points,
        }
    )

    if budget is not None and budget.max_hitting_set_size is not None:
        if theoretical_points > budget.max_hitting_set_size:
            stats["total_time_sec"] = time.perf_counter() - t0
            return Unknown(
                f"hitting-set size limit exceeded ({theoretical_points} > {budget.max_hitting_set_size})",
                stats=stats,
            )

    # 2. Stream primes and test points with strict budget checks at every step.
    primes_used: list[int] = []
    records: list[tuple[tuple[int, ...], Fraction]] = []
    seen: set[tuple[int, ...]] | None = set() if dedup else None

    primes_completed = 0
    gen_time = 0.0
    eval_time = 0.0
    queries = 0
    max_coord_bits_seen = 0
    total_input_bits = 0

    prime_iter = iter_first_primes(K)

    while primes_completed < K:
        if _time_exhausted(t0, budget):
            stats.update(
                {
                    "queries_evaluated": queries,
                    "max_coord_bits_seen": max_coord_bits_seen,
                    "total_input_bits": total_input_bits,
                    "generation_time_sec": gen_time,
                    "eval_time_sec": eval_time,
                    "total_time_sec": time.perf_counter() - t0,
                }
            )
            return Unknown("time budget exhausted during prime generation", stats=stats)

        if budget is not None and budget.max_primes is not None and primes_completed >= budget.max_primes:
            stats.update(
                {
                    "queries_evaluated": queries,
                    "max_coord_bits_seen": max_coord_bits_seen,
                    "total_input_bits": total_input_bits,
                    "generation_time_sec": gen_time,
                    "eval_time_sec": eval_time,
                    "total_time_sec": time.perf_counter() - t0,
                }
            )
            return Unknown(
                f"prime budget exhausted ({primes_completed} < required {K})",
                stats=stats,
            )

        tg0 = time.perf_counter()
        p = next(prime_iter)
        weights = kronecker_weights(n, d, p)
        gen_time += time.perf_counter() - tg0
        primes_used.append(p)

        for j in range(2 * s):
            if _time_exhausted(t0, budget):
                stats.update(
                    {
                        "queries_evaluated": queries,
                        "max_coord_bits_seen": max_coord_bits_seen,
                        "total_input_bits": total_input_bits,
                        "generation_time_sec": gen_time,
                        "eval_time_sec": eval_time,
                        "total_time_sec": time.perf_counter() - t0,
                    }
                )
                return Unknown("time budget exhausted during testing", stats=stats)

            # Check bit-length BEFORE allocating 1 << (j * w)
            pt_max_bits = 1 + j * max(weights)
            pt_total_bits = sum(1 + j * w for w in weights)
            if budget is not None and budget.max_coord_bits is not None and pt_max_bits > budget.max_coord_bits:
                stats.update(
                    {
                        "queries_evaluated": queries,
                        "max_coord_bits_seen": max(max_coord_bits_seen, pt_max_bits),
                        "total_input_bits": total_input_bits,
                        "generation_time_sec": gen_time,
                        "eval_time_sec": eval_time,
                        "total_time_sec": time.perf_counter() - t0,
                    }
                )
                return Unknown(
                    f"coordinate bit-length budget exhausted ({pt_max_bits} > {budget.max_coord_bits})",
                    stats=stats,
                )

            tg1 = time.perf_counter()
            pt = tuple(1 << (j * w) for w in weights)
            gen_time += time.perf_counter() - tg1

            if seen is not None:
                if pt in seen:
                    continue
                seen.add(pt)

            if budget is not None and budget.max_total_bits is not None:
                if total_input_bits + pt_total_bits > budget.max_total_bits:
                    stats.update(
                        {
                            "queries_evaluated": queries,
                            "max_coord_bits_seen": max_coord_bits_seen,
                            "total_input_bits": total_input_bits,
                            "generation_time_sec": gen_time,
                            "eval_time_sec": eval_time,
                            "total_time_sec": time.perf_counter() - t0,
                        }
                    )
                    return Unknown(
                        f"total bit-length budget exhausted ({total_input_bits + pt_total_bits} > {budget.max_total_bits})",
                        stats=stats,
                    )

            if budget is not None and budget.max_queries is not None and queries >= budget.max_queries:
                stats.update(
                    {
                        "queries_evaluated": queries,
                        "max_coord_bits_seen": max_coord_bits_seen,
                        "total_input_bits": total_input_bits,
                        "generation_time_sec": gen_time,
                        "eval_time_sec": eval_time,
                        "total_time_sec": time.perf_counter() - t0,
                    }
                )
                return Unknown(
                    f"query budget exhausted ({queries} queries)",
                    stats=stats,
                )

            if pt_max_bits > max_coord_bits_seen:
                max_coord_bits_seen = pt_max_bits
            total_input_bits += pt_total_bits

            te0 = time.perf_counter()
            val_p = eval_program(P, pt)
            val_q = eval_program(Q, pt)
            eval_time += time.perf_counter() - te0
            queries += 1

            if val_p != val_q:
                stats.update(
                    {
                        "queries_evaluated": queries,
                        "max_coord_bits_seen": max_coord_bits_seen,
                        "total_input_bits": total_input_bits,
                        "generation_time_sec": gen_time,
                        "eval_time_sec": eval_time,
                        "total_time_sec": time.perf_counter() - t0,
                    }
                )
                cert = NeqCertificate(
                    point=tuple(Fraction(c) for c in pt),
                    val_p=val_p,
                    val_q=val_q,
                    queries_used=queries,
                )
                return NotEquivalent(cert=cert, stats=stats)

            records.append((pt, val_p))

        primes_completed += 1

    # Complete hitting set exhausted with P(x) == Q(x) on every single point!
    assert primes_completed == K and len(primes_used) == K
    stats.update(
        {
            "queries_evaluated": queries,
            "max_coord_bits_seen": max_coord_bits_seen,
            "total_input_bits": total_input_bits,
            "generation_time_sec": gen_time,
            "eval_time_sec": eval_time,
            "total_time_sec": time.perf_counter() - t0,
        }
    )
    cert = EqCertificate(
        num_vars=n,
        degree_bound=d,
        sparsity_bound=s,
        L=L,
        K=K,
        primes=tuple(primes_used),
        dedup=dedup,
        records=tuple(records),
    )
    return Equivalent(cert=cert, stats=stats)


def verify_block_equivalence(
    P: BlockSumOfProducts,
    Q: BlockSumOfProducts,
    budget: Budget | None = None,
    dedup: bool = False,
) -> VerificationResult:
    """Verify exact equivalence ``P == Q`` for P5 ``BlockSumOfProducts`` programs.

    Tests ``D = P - Q`` as a sum of ``k = k_P + k_Q`` block-disjoint products using
    our P5 deterministic structured hitting set.
    """
    t0 = time.perf_counter()
    stats: dict[str, Any] = {
        "method": "structured_p5",
        "dedup": dedup,
        "queries_evaluated": 0,
        "max_coord_bits_seen": 0,
        "total_input_bits": 0,
        "analysis_time_sec": 0.0,
        "generation_time_sec": 0.0,
        "eval_time_sec": 0.0,
        "total_time_sec": 0.0,
    }

    if not (isinstance(P, BlockSumOfProducts) and isinstance(Q, BlockSumOfProducts)):
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("unsupported program model: expected BlockSumOfProducts", stats=stats)
    if P.num_vars != Q.num_vars:
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown(f"input dimension mismatch: {P.num_vars} vs {Q.num_vars}", stats=stats)
    if P.blocks != Q.blocks:
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("incompatible variable block partitions", stats=stats)

    if _time_exhausted(t0, budget):
        stats["total_time_sec"] = time.perf_counter() - t0
        return Unknown("time budget exhausted before static analysis", stats=stats)

    ta0 = time.perf_counter()
    bp = infer_block_bounds(P)
    bq = infer_block_bounds(Q)
    stats["analysis_time_sec"] = time.perf_counter() - ta0

    n = P.num_vars
    blocks = P.blocks
    m = len(blocks)
    k = bp.k + bq.k
    d = max(bp.d, bq.d)
    s = max(bp.s, bq.s, 1)
    max_block_vars = max(len(b) for b in blocks)

    if k == 0:
        stats.update(
            {
                "num_vars": n,
                "k": 0,
                "m": m,
                "degree_bound": d,
                "sparsity_bound": s,
                "max_block_vars": max_block_vars,
                "L_max": 0,
                "K": 0,
                "theoretical_points": 0,
                "total_time_sec": time.perf_counter() - t0,
            }
        )
        cert = BlockEqCertificate(
            num_vars=n,
            blocks=blocks,
            k=0,
            m=m,
            degree_bound=d,
            sparsity_bound=s,
            max_block_vars=max_block_vars,
            L_max=0,
            K=0,
            primes=(),
            dedup=dedup,
            records=(),
        )
        return Equivalent(cert=cert, stats=stats)

    L_max = max_block_vars * ceil_log2_succ(d)
    ks = k * s
    K = m * (ks * (ks - 1) // 2) * L_max + 1
    u_max, points_per_prime = _p5_points_per_prime(m, k, s)
    theoretical_points = K * points_per_prime

    stats.update(
        {
            "num_vars": n,
            "k": k,
            "m": m,
            "degree_bound": d,
            "sparsity_bound": s,
            "max_block_vars": max_block_vars,
            "L_max": L_max,
            "ks": ks,
            "K": K,
            "u_max": u_max,
            "points_per_prime": points_per_prime,
            "theoretical_points": theoretical_points,
        }
    )

    if budget is not None and budget.max_hitting_set_size is not None:
        if theoretical_points > budget.max_hitting_set_size:
            stats["total_time_sec"] = time.perf_counter() - t0
            return Unknown(
                f"hitting-set size limit exceeded ({theoretical_points} > {budget.max_hitting_set_size})",
                stats=stats,
            )

    max_t = max(u_max, ks)
    variation_values = tuple(range(1, ks + 1))
    max_radius = min(k - 1, m)

    primes_used: list[int] = []
    records: list[tuple[tuple[int, ...], Fraction]] = []
    seen: set[tuple[int, ...]] | None = set() if dedup else None

    primes_completed = 0
    gen_time = 0.0
    eval_time = 0.0
    queries = 0
    max_coord_bits_seen = 0
    total_input_bits = 0

    prime_iter = iter_first_primes(K)

    def _finish_unknown(reason: str) -> Unknown:
        stats.update(
            {
                "queries_evaluated": queries,
                "max_coord_bits_seen": max_coord_bits_seen,
                "total_input_bits": total_input_bits,
                "generation_time_sec": gen_time,
                "eval_time_sec": eval_time,
                "total_time_sec": time.perf_counter() - t0,
            }
        )
        return Unknown(reason, stats=stats)

    while primes_completed < K:
        if _time_exhausted(t0, budget):
            return _finish_unknown("time budget exhausted during prime generation")
        if budget is not None and budget.max_primes is not None and primes_completed >= budget.max_primes:
            return _finish_unknown(f"prime budget exhausted ({primes_completed} < required {K})")

        tg0 = time.perf_counter()
        p = next(prime_iter)
        shared_weights = kronecker_weights(max_block_vars, d, p)
        distinct_weights = sorted(set(shared_weights))
        gen_time += time.perf_counter() - tg0
        primes_used.append(p)

        # Lazily compute pow_table while checking bit-length budget before large exponentiation.
        pow_cache: dict[tuple[int, int], int] = {}

        def _get_pow(val: int, w: int) -> int | None:
            key = (val, w)
            cached = pow_cache.get(key)
            if cached is not None:
                return cached
            if budget is not None and budget.max_coord_bits is not None:
                if val >= 2 and w >= 1:
                    lower_bits = w * (val.bit_length() - 1) + 1
                    if lower_bits > budget.max_coord_bits:
                        return None
            res = pow(val, w)
            if budget is not None and budget.max_coord_bits is not None:
                if res.bit_length() > budget.max_coord_bits:
                    return None
            pow_cache[key] = res
            return res

        for u in range(1, u_max + 1):
            if _time_exhausted(t0, budget):
                return _finish_unknown("time budget exhausted during P5 testing")

            tg_base = time.perf_counter()
            base_x = [1] * n
            for blk in blocks:
                for r, var_idx in enumerate(blk):
                    c = _get_pow(u, shared_weights[r])
                    if c is None:
                        gen_time += time.perf_counter() - tg_base
                        return _finish_unknown("coordinate bit-length budget exhausted")
                    base_x[var_idx] = c
            gen_time += time.perf_counter() - tg_base

            v_choices = tuple(v for v in variation_values if v != u)

            for radius in range(max_radius + 1):
                if radius == 0:
                    combos_iter = [((), ())]
                elif not v_choices:
                    continue
                else:
                    combos_iter = (
                        (positions, repls)
                        for positions in itertools.combinations(range(m), radius)
                        for repls in itertools.product(v_choices, repeat=radius)
                    )

                for positions, repls in combos_iter:
                    if _time_exhausted(t0, budget):
                        return _finish_unknown("time budget exhausted during P5 testing")

                    tg_pt = time.perf_counter()
                    if radius == 0:
                        pt = tuple(base_x)
                    else:
                        x_vec = list(base_x)
                        for pos, val in zip(positions, repls):
                            blk = blocks[pos]
                            for r, var_idx in enumerate(blk):
                                c = _get_pow(val, shared_weights[r])
                                if c is None:
                                    gen_time += time.perf_counter() - tg_pt
                                    return _finish_unknown("coordinate bit-length budget exhausted")
                                x_vec[var_idx] = c
                        pt = tuple(x_vec)
                    gen_time += time.perf_counter() - tg_pt

                    if seen is not None:
                        if pt in seen:
                            continue
                        seen.add(pt)

                    pt_bits = [c.bit_length() for c in pt]
                    pt_max_bits = max(pt_bits)
                    pt_total_bits = sum(pt_bits)

                    if budget is not None and budget.max_coord_bits is not None and pt_max_bits > budget.max_coord_bits:
                        return _finish_unknown(
                            f"coordinate bit-length budget exhausted ({pt_max_bits} > {budget.max_coord_bits})"
                        )
                    if budget is not None and budget.max_total_bits is not None:
                        if total_input_bits + pt_total_bits > budget.max_total_bits:
                            return _finish_unknown(
                                f"total bit-length budget exhausted ({total_input_bits + pt_total_bits} > {budget.max_total_bits})"
                            )
                    if budget is not None and budget.max_queries is not None and queries >= budget.max_queries:
                        return _finish_unknown(f"query budget exhausted ({queries} queries)")

                    if pt_max_bits > max_coord_bits_seen:
                        max_coord_bits_seen = pt_max_bits
                    total_input_bits += pt_total_bits

                    te0 = time.perf_counter()
                    val_p = eval_block_program(P, pt)
                    val_q = eval_block_program(Q, pt)
                    eval_time += time.perf_counter() - te0
                    queries += 1

                    if val_p != val_q:
                        stats.update(
                            {
                                "queries_evaluated": queries,
                                "max_coord_bits_seen": max_coord_bits_seen,
                                "total_input_bits": total_input_bits,
                                "generation_time_sec": gen_time,
                                "eval_time_sec": eval_time,
                                "total_time_sec": time.perf_counter() - t0,
                            }
                        )
                        cert = NeqCertificate(
                            point=tuple(Fraction(c) for c in pt),
                            val_p=val_p,
                            val_q=val_q,
                            queries_used=queries,
                        )
                        return NotEquivalent(cert=cert, stats=stats)

                    records.append((pt, val_p))

        primes_completed += 1

    assert primes_completed == K and len(primes_used) == K
    stats.update(
        {
            "queries_evaluated": queries,
            "max_coord_bits_seen": max_coord_bits_seen,
            "total_input_bits": total_input_bits,
            "generation_time_sec": gen_time,
            "eval_time_sec": eval_time,
            "total_time_sec": time.perf_counter() - t0,
        }
    )
    cert = BlockEqCertificate(
        num_vars=n,
        blocks=blocks,
        k=k,
        m=m,
        degree_bound=d,
        sparsity_bound=s,
        max_block_vars=max_block_vars,
        L_max=L_max,
        K=K,
        primes=tuple(primes_used),
        dedup=dedup,
        records=tuple(records),
    )
    return Equivalent(cert=cert, stats=stats)
