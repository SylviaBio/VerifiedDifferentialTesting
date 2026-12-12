"""Comprehensive pytest suite for Verified Differential Testing (VDT).

Covers:
- Exact rational semantics & floating-point rejection
- Roadmap E01-E08 scenarios (Section 11.1)
- Negative certificate-forgery tests (P0-P4 and P5)
- Strict budget exhaustion tests (T15d)
- Repeated squaring & shared DAG/SLP subexpressions
- P5 structured block-disjoint depth-4 equivalence & subtle cancellation (k=2, k=3)
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

import pytest

from experiments.vdt import (
    BlockEqCertificate,
    BlockSumOfProducts,
    Budget,
    Const,
    EqCertificate,
    Equivalent,
    ExprProgram,
    NeqCertificate,
    NotEquivalent,
    SLP,
    SLPBuilder,
    Unknown,
    Var,
    ceil_log2_succ,
    certificate_size_bytes,
    check_block_eq_certificate,
    check_block_eq_certificate_verbose,
    check_eq_certificate,
    check_eq_certificate_verbose,
    check_neq_certificate,
    check_neq_certificate_verbose,
    const,
    eval_block_program,
    eval_expr,
    eval_program,
    eval_slp,
    expand_poly,
    first_primes,
    generate_sparse_hitting_set,
    generate_structured_p5_hitting_set,
    infer_block_bounds,
    infer_bounds,
    poly_eval,
    poly_max_var_degree,
    poly_sparsity,
    pow_expr,
    sparse_hitting_set_analytical_params,
    sparse_hitting_set_params,
    structured_p5_analytical_params,
    structured_p5_hitting_set_params,
    var,
    verify_block_equivalence,
    verify_equivalence,
)


# ---------------------------------------------------------------------------
# 1. Exact Rational Semantics & Polynomial Semantics Consistency (T01)
# ---------------------------------------------------------------------------


def test_exact_rational_rejects_floats_and_bools() -> None:
    with pytest.raises(TypeError):
        Const(0.5)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        const("0.5")
    with pytest.raises(TypeError):
        const(True)  # type: ignore[arg-type]

    e = var(0) + const(Fraction(1, 3))
    with pytest.raises(TypeError):
        eval_expr(e, [0.5])  # type: ignore[list-item]

    assert eval_expr(const(Fraction(1, 3)) + const(Fraction(1, 3)) + const(Fraction(1, 3)), [0]) == Fraction(1)


def test_eval_matches_symbolic_expansion_ast_slp_and_block() -> None:
    x, y, z = var(0), var(1), var(2)
    expr = (x + const(Fraction(2, 3)) * y) * (z - x) + const(Fraction(5, 7))
    ep = ExprProgram(3, expr)

    b = SLPBuilder(3)
    rx, ry, rz = b.var(0), b.var(1), b.var(2)
    c23 = b.const(Fraction(2, 3))
    c57 = b.const(Fraction(5, 7))
    t1 = b.add(rx, b.mul(c23, ry))
    t2 = b.sub(rz, rx)
    out = b.add(b.mul(t1, t2), c57)
    slp = b.build(out)

    poly_e = expand_poly(ep)
    poly_s = expand_poly(slp)
    assert poly_e == poly_s

    for pt in [
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(-3, 5), Fraction(7, 11)),
        (Fraction(13), Fraction(17), Fraction(-19)),
    ]:
        ve = eval_program(ep, pt)
        vs = eval_program(slp, pt)
        vp = poly_eval(poly_e, pt)
        assert ve == vs == vp


# ---------------------------------------------------------------------------
# 2. Hitting Set Mathematics & Exact Parameter Formulas (P2 / P3 / P5)
# ---------------------------------------------------------------------------


def test_ceil_log2_succ_exact() -> None:
    expected = {0: 0, 1: 1, 2: 2, 3: 2, 4: 3, 7: 3, 8: 4, 15: 4, 16: 5, 1023: 10, 1024: 11}
    for d, ans in expected.items():
        assert ceil_log2_succ(d) == ans


def test_first_primes_and_sparse_params_match_generator() -> None:
    assert first_primes(0) == []
    assert first_primes(10) == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

    params = sparse_hitting_set_params(n=3, d=2, s=2)
    # L = 3 * ceil(log2(3)) = 6; K = comb(4, 2) * 6 + 1 = 37; max_points = 4 * 37 = 148
    assert params.L == 6
    assert params.K == 37
    assert params.p_max == first_primes(37)[-1]
    assert params.max_points == 148
    assert params.max_coord_bits == 1 + 3 * (params.p_max - 1)

    pts = list(generate_sparse_hitting_set(n=3, d=2, s=2, dedup=False))
    assert len(pts) == params.max_points
    assert max(c.bit_length() for pt in pts for c in pt) <= params.max_coord_bits

    dedup_pts = list(generate_sparse_hitting_set(n=3, d=2, s=2, dedup=True))
    assert len(dedup_pts) <= len(pts)
    assert set(dedup_pts) == set(pts)


def test_p5_params_match_generator_exact_count() -> None:
    blocks = [[0, 1], [2, 3], [4]]
    params = structured_p5_hitting_set_params(blocks=blocks, d=2, s=2, k=2)
    pts = list(generate_structured_p5_hitting_set(blocks=blocks, d=2, s=2, k=2, dedup=False))
    assert len(pts) == params.max_points
    assert max(c.bit_length() for pt in pts for c in pt) <= params.max_coord_bits


# ---------------------------------------------------------------------------
# 3. Roadmap E01 - E08 Scenarios (Section 11.1)
# ---------------------------------------------------------------------------


def test_E01_square_of_sum_equivalent() -> None:
    """E01: (x+y)^2 vs x^2 + 2xy + y^2 -> Equivalent, certificate accepted."""
    x, y = var(0), var(1)
    P = ExprProgram(2, (x + y) * (x + y), name="E01_P")
    Q = ExprProgram(2, x * x + const(2) * x * y + y * y, name="E01_Q")

    res = verify_equivalence(P, Q)
    assert isinstance(res, Equivalent)
    assert isinstance(res.cert, EqCertificate)
    assert check_eq_certificate(P, Q, res.cert)
    assert certificate_size_bytes(res.cert) > 0

    # Also test deduplicated certificate mode
    res_dedup = verify_equivalence(P, Q, dedup=True)
    assert isinstance(res_dedup, Equivalent)
    assert check_eq_certificate(P, Q, res_dedup.cert)
    assert len(res_dedup.cert.records) <= len(res.cert.records)


def test_E02_square_of_sum_inequivalent() -> None:
    """E02: (x+y)^2 vs x^2 + xy + y^2 -> NotEquivalent, counterexample verified."""
    x, y = var(0), var(1)
    P = ExprProgram(2, (x + y) * (x + y), name="E02_P")
    Q = ExprProgram(2, x * x + x * y + y * y, name="E02_Q")

    res = verify_equivalence(P, Q)
    assert isinstance(res, NotEquivalent)
    assert isinstance(res.cert, NeqCertificate)
    assert check_neq_certificate(P, Q, res.cert)
    assert eval_program(P, res.cert.point) != eval_program(Q, res.cert.point)


def test_E03_zero_polynomial_cancellation() -> None:
    """E03: x - x vs 0 -> Equivalent (zero polynomial)."""
    x = var(0)
    P = ExprProgram(1, x - x, name="E03_P")
    Q = ExprProgram(1, const(0), name="E03_Q")

    assert expand_poly(P) == {}
    assert expand_poly(Q) == {}

    res = verify_equivalence(P, Q)
    assert isinstance(res, Equivalent)
    assert check_eq_certificate(P, Q, res.cert)


def test_E04_constants_degree_zero() -> None:
    """E04: identical constants with d = 0 -> Equivalent; distinct constants -> NotEquivalent."""
    P = ExprProgram(3, const(Fraction(11, 7)), name="E04_P")
    Q = ExprProgram(3, const(Fraction(11, 7)), name="E04_Q")
    R = ExprProgram(3, const(Fraction(12, 7)), name="E04_R")

    assert infer_bounds(P) == (0, 1)
    res_eq = verify_equivalence(P, Q)
    assert isinstance(res_eq, Equivalent)
    assert isinstance(res_eq.cert, EqCertificate)
    assert res_eq.cert.degree_bound == 0
    assert res_eq.cert.L == 0
    assert res_eq.cert.K == 1
    assert check_eq_certificate(P, Q, res_eq.cert)

    res_neq = verify_equivalence(P, R)
    assert isinstance(res_neq, NotEquivalent)
    assert check_neq_certificate(P, R, res_neq.cert)


def test_E05_incomplete_test_set_rejected_and_caught() -> None:
    """E05: x_1 - x_2 passes on {(1, 1)} -> incomplete cert rejected; verifier catches bug."""
    x1, x2 = var(0), var(1)
    P = ExprProgram(2, x1 - x2, name="E05_P")
    Q = ExprProgram(2, const(0), name="E05_Q")

    # Passes on {(1, 1)}
    assert eval_program(P, (1, 1)) == eval_program(Q, (1, 1)) == Fraction(0)

    # Attempt to forge an EqCertificate containing only {(1, 1)}
    d, s = 1, 2
    L = 2 * ceil_log2_succ(d)
    K = s * (2 * s - 1) * L + 1
    forged_incomplete = EqCertificate(
        num_vars=2,
        degree_bound=d,
        sparsity_bound=s,
        L=L,
        K=K,
        primes=tuple(first_primes(K)),
        dedup=True,
        records=(((1, 1), Fraction(0)),),
    )
    ok, reason = check_eq_certificate_verbose(P, Q, forged_incomplete)
    assert not ok
    assert "missing" in reason.lower() or "incomplete" in reason.lower()

    # Complete hitting set catches x_1 - x_2 != 0
    res = verify_equivalence(P, Q)
    assert isinstance(res, NotEquivalent)
    assert check_neq_certificate(P, Q, res.cert)


def test_E06_exponential_p0_bound_vs_polynomial_p5() -> None:
    """E06: prod_{i=1}^n (x_i + 1) -> exponential static sparsity 2^n under P0, polynomial under P5."""
    # Verify exact exponential growth of P0 static sparsity bound for n = 1..15
    for n in [1, 4, 8, 12, 15]:
        blocks = tuple((i,) for i in range(n))
        term = tuple(var(i) + const(1) for i in range(n))
        prog = BlockSumOfProducts(num_vars=n, blocks=blocks, terms=(term,), name=f"E06_n{n}")
        d_flat, s_flat = infer_bounds(prog.to_slp())
        assert s_flat == 2**n
        assert d_flat == n
        bb = infer_block_bounds(prog)
        assert (bb.k, bb.m, bb.d, bb.s, bb.max_block_vars) == (1, n, 1, 2, 1)

    # Compare analytical sizes at n = 16: P0 is > 10^15 points, P5 (k=2) is < 300k points!
    p0_params, _ = sparse_hitting_set_analytical_params(n=16, d=16, s=2**16)
    p5_params, _ = structured_p5_analytical_params(m=16, d=1, s=2, k=2, max_block_vars=1)
    assert p0_params.max_points > 10**15
    assert p5_params.max_points < 300_000

    # End-to-end P5 equivalence verification for n = 6 (where P0 already needs > 18M points!)
    n = 6
    blocks = tuple((i,) for i in range(n))
    P = BlockSumOfProducts(
        num_vars=n,
        blocks=blocks,
        terms=(tuple(var(i) + const(1) for i in range(n)),),
        name="E06_P",
    )
    # Equivalent factorization with nontrivial scalar rescaling prod(lambdas) == 1:
    # 2 * 3 * (1/6) * 5 * (1/5) * 1 = 1
    lambdas = [Fraction(2), Fraction(3), Fraction(1, 6), Fraction(5), Fraction(1, 5), Fraction(1)]
    Q_eq = BlockSumOfProducts(
        num_vars=n,
        blocks=blocks,
        terms=(tuple(const(lam) * (var(i) + const(1)) for i, lam in enumerate(lambdas)),),
        name="E06_Q_eq",
    )
    Q_neq = BlockSumOfProducts(
        num_vars=n,
        blocks=blocks,
        terms=(
            tuple(
                (var(i) + const(2)) if i == n - 1 else (var(i) + const(1))
                for i in range(n)
            ),
        ),
        name="E06_Q_neq",
    )

    res_eq = verify_block_equivalence(P, Q_eq, dedup=True)
    assert isinstance(res_eq, Equivalent)
    assert isinstance(res_eq.cert, BlockEqCertificate)
    assert check_eq_certificate(P, Q_eq, res_eq.cert)
    assert check_block_eq_certificate(P, Q_eq, res_eq.cert)

    res_neq = verify_block_equivalence(P, Q_neq, dedup=True)
    assert isinstance(res_neq, NotEquivalent)
    assert check_neq_certificate(P, Q_neq, res_neq.cert)


def test_E07_negative_certificate_forgery_tests() -> None:
    """E07: tampered bounds, primes, dropped points, forged outputs, invalid counterexamples -> ALL rejected."""
    x, y = var(0), var(1)
    P = ExprProgram(2, (x + y) * (x + y))
    Q = ExprProgram(2, x * x + const(2) * x * y + y * y)
    res = verify_equivalence(P, Q)
    assert isinstance(res, Equivalent)
    valid_cert = res.cert
    assert isinstance(valid_cert, EqCertificate)
    assert check_eq_certificate(P, Q, valid_cert)

    # 1. Underestimated degree bound (rebuild consistent L, K, primes for d=1 < required 2)
    d_bad, s_ok = 1, valid_cert.sparsity_bound
    L_bad = 2 * ceil_log2_succ(d_bad)
    K_bad = s_ok * (2 * s_ok - 1) * L_bad + 1
    pts_bad = list(generate_sparse_hitting_set(2, d_bad, s_ok))
    cert_low_d = EqCertificate(
        num_vars=2,
        degree_bound=d_bad,
        sparsity_bound=s_ok,
        L=L_bad,
        K=K_bad,
        primes=tuple(first_primes(K_bad)),
        dedup=False,
        records=tuple((pt, eval_program(P, pt)) for pt in pts_bad),
    )
    ok, _ = check_eq_certificate_verbose(P, Q, cert_low_d)
    assert not ok

    # 2. Underestimated sparsity bound (s=1 < required 4)
    d_ok, s_bad = valid_cert.degree_bound, 1
    L_ok = 2 * ceil_log2_succ(d_ok)
    K_bad_s = s_bad * (2 * s_bad - 1) * L_ok + 1
    pts_bad_s = list(generate_sparse_hitting_set(2, d_ok, s_bad))
    cert_low_s = EqCertificate(
        num_vars=2,
        degree_bound=d_ok,
        sparsity_bound=s_bad,
        L=L_ok,
        K=K_bad_s,
        primes=tuple(first_primes(K_bad_s)),
        dedup=False,
        records=tuple((pt, eval_program(P, pt)) for pt in pts_bad_s),
    )
    assert not check_eq_certificate(P, Q, cert_low_s)

    # 3. Tampered prime list
    tampered_primes = list(valid_cert.primes)
    tampered_primes[-1] += 2
    assert not check_eq_certificate(P, Q, replace(valid_cert, primes=tuple(tampered_primes)))

    # 4. Dropped single test point (non-dedup and dedup)
    assert not check_eq_certificate(P, Q, replace(valid_cert, records=valid_cert.records[:-1]))
    assert not check_eq_certificate(P, Q, replace(valid_cert, records=valid_cert.records[1:]))

    res_dedup = verify_equivalence(P, Q, dedup=True)
    assert isinstance(res_dedup, Equivalent)
    assert isinstance(res_dedup.cert, EqCertificate)
    assert check_eq_certificate(P, Q, res_dedup.cert)
    assert not check_eq_certificate(P, Q, replace(res_dedup.cert, records=res_dedup.cert.records[:-1]))

    # 5. Forged evaluation output
    forged_records = list(valid_cert.records)
    pt0, val0 = forged_records[0]
    forged_records[0] = (pt0, val0 + Fraction(1))
    assert not check_eq_certificate(P, Q, replace(valid_cert, records=tuple(forged_records)))

    # 6. Certificate for P == Q tested against inequivalent Q_bad
    Q_bad = ExprProgram(2, x * x + x * y + y * y)
    assert not check_eq_certificate(P, Q_bad, valid_cert)

    # 7. Invalid NeqCertificates
    res_neq = verify_equivalence(P, Q_bad)
    assert isinstance(res_neq, NotEquivalent)
    valid_neq = res_neq.cert
    assert check_neq_certificate(P, Q_bad, valid_neq)

    # 7a. Counterexample where P(x) == Q_bad(x) (at (0, 0), both evaluate to 0)
    bad_ce_agree = NeqCertificate(point=(Fraction(0), Fraction(0)), val_p=Fraction(0), val_q=Fraction(0))
    ok, reason = check_neq_certificate_verbose(P, Q_bad, bad_ce_agree)
    assert not ok
    assert "invalid counterexample" in reason.lower()

    # 7b. Forged val_p / val_q
    assert not check_neq_certificate(P, Q_bad, replace(valid_neq, val_p=valid_neq.val_p + 1))
    assert not check_neq_certificate(P, Q_bad, replace(valid_neq, val_q=valid_neq.val_q + 1))

    # 7c. Wrong dimension
    assert not check_neq_certificate(
        P, Q_bad, NeqCertificate(point=(Fraction(1),), val_p=Fraction(1), val_q=Fraction(2))
    )

    # 8. Tampered P5 BlockEqCertificate
    blocks = ((0,), (1,))
    BP = BlockSumOfProducts(2, blocks, ((x + const(1), y + const(1)),))
    BQ = BlockSumOfProducts(2, blocks, ((const(2) * (x + const(1)), const(Fraction(1, 2)) * (y + const(1))),))
    bres = verify_block_equivalence(BP, BQ)
    assert isinstance(bres, Equivalent)
    bcert = bres.cert
    assert isinstance(bcert, BlockEqCertificate)
    assert check_block_eq_certificate(BP, BQ, bcert)

    # 8a. Underestimated k (k=1 < required 2)
    b_low_k_pts = list(generate_structured_p5_hitting_set(blocks, bcert.degree_bound, bcert.sparsity_bound, 1))
    L_m = bcert.max_block_vars * ceil_log2_succ(bcert.degree_bound)
    ks1 = 1 * bcert.sparsity_bound
    K1 = bcert.m * (ks1 * (ks1 - 1) // 2) * L_m + 1
    bcert_low_k = BlockEqCertificate(
        num_vars=2,
        blocks=blocks,
        k=1,
        m=2,
        degree_bound=bcert.degree_bound,
        sparsity_bound=bcert.sparsity_bound,
        max_block_vars=1,
        L_max=L_m,
        K=K1,
        primes=tuple(first_primes(K1)),
        dedup=False,
        records=tuple((pt, eval_block_program(BP, pt)) for pt in b_low_k_pts),
    )
    ok_b, _ = check_block_eq_certificate_verbose(BP, BQ, bcert_low_k)
    assert not ok_b

    # 8b. Dropped point from BlockEqCertificate
    assert not check_block_eq_certificate(BP, BQ, replace(bcert, records=bcert.records[:-1]))

    # 8c. Forged output in BlockEqCertificate
    brecs = list(bcert.records)
    brecs[0] = (brecs[0][0], brecs[0][1] + Fraction(1))
    assert not check_block_eq_certificate(BP, BQ, replace(bcert, records=tuple(brecs)))


def test_E08_budget_exhaustion_returns_unknown_never_equivalent() -> None:
    """E08: budget exhaustion (query/bits/primes/size/time) -> Unknown, NEVER Equivalent."""
    x, y = var(0), var(1)
    P = ExprProgram(2, (x + y) * (x + y))
    Q = ExprProgram(2, x * x + const(2) * x * y + y * y)

    # Query budget exhaustion
    for q_lim in [0, 1, 10]:
        res = verify_equivalence(P, Q, budget=Budget(max_queries=q_lim))
        assert isinstance(res, Unknown), f"Expected Unknown for max_queries={q_lim}, got {res}"

    # Bit-length budget exhaustion
    res_bits = verify_equivalence(P, Q, budget=Budget(max_coord_bits=2))
    assert isinstance(res_bits, Unknown)
    assert "bit-length" in res_bits.reason.lower()

    # Total bit-length budget exhaustion
    res_tbits = verify_equivalence(P, Q, budget=Budget(max_total_bits=10))
    assert isinstance(res_tbits, Unknown)

    # Prime budget exhaustion
    res_primes = verify_equivalence(P, Q, budget=Budget(max_primes=1))
    assert isinstance(res_primes, Unknown)
    assert "prime" in res_primes.reason.lower()

    # Hitting set size cap
    res_size = verify_equivalence(P, Q, budget=Budget(max_hitting_set_size=5))
    assert isinstance(res_size, Unknown)

    # Time budget exhaustion
    res_time = verify_equivalence(P, Q, budget=Budget(max_time_sec=0.0))
    assert isinstance(res_time, Unknown)
    assert "time" in res_time.reason.lower()

    # Massive E06 (n=20, s=2^20) under P0 with query budget: returns Unknown quickly, never hangs!
    n = 20
    b = SLPBuilder(n)
    acc = b.add(b.var(0), b.const(1))
    for i in range(1, n):
        acc = b.mul(acc, b.add(b.var(i), b.const(1)))
    big_slp = b.build(acc)
    res_big = verify_equivalence(big_slp, big_slp, budget=Budget(max_queries=5, max_coord_bits=64))
    assert isinstance(res_big, Unknown)

    # T15d: tight query budget STILL returns verified NotEquivalent if counterexample found within budget!
    Q_neq = ExprProgram(2, x * x + x * y + y * y)
    res_fast_neq = verify_equivalence(P, Q_neq, budget=Budget(max_queries=5))
    assert isinstance(res_fast_neq, NotEquivalent)
    assert check_neq_certificate(P, Q_neq, res_fast_neq.cert)

    # Budget exhaustion on P5 verify_block_equivalence
    blocks = ((0,), (1,), (2,))
    BP = BlockSumOfProducts(3, blocks, ((var(0) + 1, var(1) + 1, var(2) + 1),))
    res_p5_q = verify_block_equivalence(BP, BP, budget=Budget(max_queries=2))
    assert isinstance(res_p5_q, Unknown)
    res_p5_t = verify_block_equivalence(BP, BP, budget=Budget(max_time_sec=0.0))
    assert isinstance(res_p5_t, Unknown)
    res_p5_b = verify_block_equivalence(BP, BP, budget=Budget(max_coord_bits=1))
    assert isinstance(res_p5_b, Unknown)


# ---------------------------------------------------------------------------
# 4. Repeated Squaring & Shared DAG/SLP Subexpressions
# ---------------------------------------------------------------------------


def test_repeated_squaring_and_shared_dag_slp() -> None:
    # Repeated squaring x^8 in 3 multiplications vs linear product
    b1 = SLPBuilder(1, name="x8_sq")
    r_x = b1.var(0)
    r_x8 = b1.pow_repeated_squaring(r_x, 8)
    slp_sq = b1.build(r_x8)

    b2 = SLPBuilder(1, name="x8_lin")
    r_x2 = b2.var(0)
    acc = r_x2
    for _ in range(7):
        acc = b2.mul(acc, r_x2)
    slp_lin = b2.build(acc)

    assert slp_sq.size < slp_lin.size
    assert infer_bounds(slp_sq) == (8, 1)
    assert infer_bounds(slp_lin) == (8, 1)

    res = verify_equivalence(slp_sq, slp_lin)
    assert isinstance(res, Equivalent)
    assert check_eq_certificate(slp_sq, slp_lin, res.cert)

    # Repeated squaring of (x + 1)^4 vs expanded binomial x^4 + 4x^3 + 6x^2 + 4x + 1
    b3 = SLPBuilder(1, name="binom4_sq")
    xp1 = b3.add(b3.var(0), b3.const(1))
    slp_binom_sq = b3.build(b3.pow_repeated_squaring(xp1, 4))

    x = var(0)
    expanded_binom = ExprProgram(
        1,
        pow_expr(x, 4)
        + const(4) * pow_expr(x, 3)
        + const(6) * pow_expr(x, 2)
        + const(4) * x
        + const(1),
    )
    assert infer_bounds(slp_binom_sq) == (4, 16)
    poly = expand_poly(slp_binom_sq)
    assert poly_sparsity(poly) == 5
    assert poly_max_var_degree(poly) == 4
    assert poly == expand_poly(expanded_binom)

    # Shared DAG subexpression cancellation: t = x + y; t^2 - (x^2 + 2xy + y^2) == 0
    b4 = SLPBuilder(2, name="shared_dag_cancel")
    rx, ry = b4.var(0), b4.var(1)
    t = b4.add(rx, ry)
    t_sq = b4.mul(t, t)
    rhs = b4.add(b4.add(b4.mul(rx, rx), b4.mul(b4.const(2), b4.mul(rx, ry))), b4.mul(ry, ry))
    slp_zero = b4.build(b4.sub(t_sq, rhs))

    zero_prog = ExprProgram(2, const(0))
    res_dag = verify_equivalence(slp_zero, zero_prog, dedup=True)
    assert isinstance(res_dag, Equivalent)
    assert check_eq_certificate(slp_zero, zero_prog, res_dag.cert)


# ---------------------------------------------------------------------------
# 5. P5 Structured Depth-4 Tests: Rescaling & Subtle Cancellation (k=2, k=3)
# ---------------------------------------------------------------------------


def test_p5_multivar_blocks_scalar_rescaling_equivalent() -> None:
    """Equivalent P5 programs with multi-variable blocks and nontrivial scalar rescaling prod(lambda_j) = 1."""
    x0, x1, x2, x3 = var(0), var(1), var(2), var(3)
    blocks = ((0, 1), (2, 3))

    P = BlockSumOfProducts(
        num_vars=4,
        blocks=blocks,
        terms=((x0 + x1, x2 + const(2) * x3),),
        name="P5_mv_P",
    )
    Q = BlockSumOfProducts(
        num_vars=4,
        blocks=blocks,
        terms=((const(Fraction(3, 5)) * x0 + const(Fraction(3, 5)) * x1, const(Fraction(5, 3)) * x2 + const(Fraction(10, 3)) * x3),),
        name="P5_mv_Q",
    )
    assert expand_poly(P) == expand_poly(Q)
    res = verify_block_equivalence(P, Q, dedup=True)
    assert isinstance(res, Equivalent)
    assert check_block_eq_certificate(P, Q, res.cert)


def test_p5_k2_diagonal_vanishing_inequivalent() -> None:
    """k=2 subtle inequivalence: P(u, u) == Q(u, u) for ALL u in Q, yet P != Q!

    P(x0, x1) = x0 * (x1 + 1)
    Q(x0, x1) = (x0 + 1) * x1
    Every diagonal point (u, u) cancels to 0, so Hamming radius 1 is essential.
    """
    x0, x1 = var(0), var(1)
    blocks = ((0,), (1,))
    P = BlockSumOfProducts(2, blocks, ((x0, x1 + const(1)),))
    Q = BlockSumOfProducts(2, blocks, ((x0 + const(1), x1),))

    for u in range(1, 20):
        assert eval_block_program(P, (u, u)) == eval_block_program(Q, (u, u))

    res = verify_block_equivalence(P, Q)
    assert isinstance(res, NotEquivalent)
    assert check_neq_certificate(P, Q, res.cert)


def test_p5_k3_nontrivial_cancellation_equivalent_and_inequivalent() -> None:
    """k=3 structured depth-4 tests:
    1) Equivalent 3-term cancellation: (x0+1)g(x1)h(x2) + (x0+2)g(x1)h(x2) == (2x0+3)g(x1)h(x2)
    2) Inequivalent 3-term cancellation vanishing identically on ALL diagonal points (u, u, u):
       P = x0 * x1 * (x2 + 1) + (x0 + 1) * (x1 + 1) * x2
       Q = (2*x0 + 1) * x1 * (x2 + 1)
       Check: D(u, u, u) = u^2(u+1) + (u+1)^2 u - (2u+1)u(u+1) == 0 for ALL u in Q!
    """
    x0, x1, x2 = var(0), var(1), var(2)
    blocks = ((0,), (1,), (2,))

    # 1) Equivalent k = 3
    g = x1 + const(3)
    h = x2 - const(2)
    P_eq = BlockSumOfProducts(
        3,
        blocks,
        (
            (x0 + const(1), g, h),
            (x0 + const(2), g, h),
        ),
        name="P5_k3_eq_P",
    )
    Q_eq = BlockSumOfProducts(
        3,
        blocks,
        (
            (const(2) * x0 + const(3), g, h),
        ),
        name="P5_k3_eq_Q",
    )
    assert expand_poly(P_eq) == expand_poly(Q_eq)
    res_eq = verify_block_equivalence(P_eq, Q_eq, dedup=True)
    assert isinstance(res_eq, Equivalent)
    assert isinstance(res_eq.cert, BlockEqCertificate)
    assert res_eq.cert.k == 3
    assert check_block_eq_certificate(P_eq, Q_eq, res_eq.cert)

    # 2) Inequivalent k = 3 vanishing on ALL diagonal points (u, u, u)
    P_neq = BlockSumOfProducts(
        3,
        blocks,
        (
            (x0, x1, x2 + const(1)),
            (x0 + const(1), x1 + const(1), x2),
        ),
        name="P5_k3_neq_P",
    )
    Q_neq = BlockSumOfProducts(
        3,
        blocks,
        (
            (const(2) * x0 + const(1), x1, x2 + const(1)),
        ),
        name="P5_k3_neq_Q",
    )
    for u in range(-5, 25):
        assert eval_block_program(P_neq, (u, u, u)) == eval_block_program(Q_neq, (u, u, u))

    res_neq = verify_block_equivalence(P_neq, Q_neq, dedup=True)
    assert isinstance(res_neq, NotEquivalent)
    assert check_neq_certificate(P_neq, Q_neq, res_neq.cert)


def test_p5_empty_programs_and_incompatible_blocks() -> None:
    blocks_a = ((0,), (1,))
    blocks_b = ((0, 1),)
    empty_a1 = BlockSumOfProducts(2, blocks_a, ())
    empty_a2 = BlockSumOfProducts(2, blocks_a, ())
    empty_b = BlockSumOfProducts(2, blocks_b, ())

    res_eq = verify_block_equivalence(empty_a1, empty_a2)
    assert isinstance(res_eq, Equivalent)
    assert check_block_eq_certificate(empty_a1, empty_a2, res_eq.cert)

    res_incompat = verify_block_equivalence(empty_a1, empty_b)
    assert isinstance(res_incompat, Unknown)
    assert "incompatible" in res_incompat.reason.lower()


def test_high_degree_sparse_slp_beats_grid_end_to_end() -> None:
    """High-degree sparse 4-variable SLP (d=16, s=2): grid is 17^4 = 83,521, P0 is 484 points!"""
    def make_high_deg(exp_last: int) -> SLP:
        b = SLPBuilder(4, name=f"hd_{exp_last}")
        r0 = b.pow_repeated_squaring(b.var(0), 16)
        r3 = b.pow_repeated_squaring(b.var(3), exp_last)
        return b.build(b.add(r0, r3))

    P = make_high_deg(16)
    Q_eq = make_high_deg(16)
    Q_neq = make_high_deg(15)

    assert infer_bounds(P) == (16, 2)
    params = sparse_hitting_set_params(4, 16, 2)
    assert params.max_points == 484
    assert params.max_points < (16 + 1) ** 4

    res_eq = verify_equivalence(P, Q_eq, dedup=True)
    assert isinstance(res_eq, Equivalent)
    assert check_eq_certificate(P, Q_eq, res_eq.cert)

    res_neq = verify_equivalence(P, Q_neq, dedup=True)
    assert isinstance(res_neq, NotEquivalent)
    assert check_neq_certificate(P, Q_neq, res_neq.cert)


def test_p5_with_slp_factors_and_high_degree() -> None:
    """BlockSumOfProducts whose factors are compact repeated-squaring SLPs."""
    blocks = ((0, 1), (2, 3))

    def factor_slp(i: int, j: int, exp: int, scale: Fraction) -> SLP:
        b = SLPBuilder(4)
        pi = b.pow_repeated_squaring(b.var(i), exp)
        pj = b.pow_repeated_squaring(b.var(j), exp)
        s_reg = b.add(pi, pj)
        return b.build(b.mul(b.const(scale), s_reg))

    P = BlockSumOfProducts(
        4,
        blocks,
        ((factor_slp(0, 1, 8, Fraction(1)), factor_slp(2, 3, 8, Fraction(1))),),
    )
    Q = BlockSumOfProducts(
        4,
        blocks,
        ((factor_slp(0, 1, 8, Fraction(7, 3)), factor_slp(2, 3, 8, Fraction(3, 7))),),
    )
    assert infer_block_bounds(P) == (1, 2, 8, 2, 2)
    res = verify_block_equivalence(P, Q, dedup=True)
    assert isinstance(res, Equivalent)
    assert check_block_eq_certificate(P, Q, res.cert)


def test_unsupported_and_dimension_mismatch_return_unknown() -> None:
    P = ExprProgram(2, var(0) + var(1))
    Q = ExprProgram(3, var(0) + var(1) + var(2))
    res_dim = verify_equivalence(P, Q)
    assert isinstance(res_dim, Unknown)
    assert "mismatch" in res_dim.reason.lower()

    res_unsup = verify_equivalence("not_a_prog", Q)  # type: ignore[arg-type]
    assert isinstance(res_unsup, Unknown)
    assert "unsupported" in res_unsup.reason.lower()


def test_E07_hardening_rejects_float_bool_and_inflated_mbv() -> None:
    """Regression tests for audit findings: reject float/bool metadata and mismatched max_block_vars."""
    # EqCertificate with float prime / bool L, K / non-bool dedup
    P0 = ExprProgram(1, const(5))
    Q0 = ExprProgram(1, const(5))
    res0 = verify_equivalence(P0, Q0, dedup=False)
    assert isinstance(res0, Equivalent)
    cert0 = res0.cert
    assert isinstance(cert0, EqCertificate)
    assert check_eq_certificate(P0, Q0, cert0)

    bad_float_prime = replace(cert0, primes=(2.0,))  # type: ignore[arg-type]
    assert not check_eq_certificate(P0, Q0, bad_float_prime)

    bad_bool_LK = replace(cert0, L=False, K=True)  # type: ignore[arg-type]
    assert not check_eq_certificate(P0, Q0, bad_bool_LK)

    bad_dedup_flag = replace(cert0, dedup=0)  # type: ignore[arg-type]
    assert not check_eq_certificate(P0, Q0, bad_dedup_flag)

    # BlockEqCertificate with inflated max_block_vars or bool num_vars / float primes
    blocks = ((0,), (1,))
    BP = BlockSumOfProducts(2, blocks, ((var(0) + 1, var(1) + 1),))
    BQ = BlockSumOfProducts(2, blocks, ((const(2) * var(0) + 2, const(Fraction(1, 2)) * var(1) + Fraction(1, 2)),))
    res_b = verify_block_equivalence(BP, BQ, dedup=True)
    assert isinstance(res_b, Equivalent)
    bcert = res_b.cert
    assert isinstance(bcert, BlockEqCertificate)
    assert check_block_eq_certificate(BP, BQ, bcert)

    # Inflated max_block_vars = 2 (mismatch with blocks having max size 1)
    bad_mbv = replace(bcert, max_block_vars=2, L_max=2, K=25, primes=tuple(first_primes(25)))
    assert not check_block_eq_certificate(BP, BQ, bad_mbv)

    bad_block_float_prime = replace(bcert, primes=tuple(float(p) for p in bcert.primes))  # type: ignore[arg-type]
    assert not check_block_eq_certificate(BP, BQ, bad_block_float_prime)

    # Single-variable block program with bool num_vars=True
    BP1 = BlockSumOfProducts(1, ((0,),), ((var(0) + 1,),))
    res_b1 = verify_block_equivalence(BP1, BP1, dedup=True)
    assert isinstance(res_b1, Equivalent)
    bcert1 = res_b1.cert
    assert isinstance(bcert1, BlockEqCertificate)
    bad_bool_n = replace(bcert1, num_vars=True)  # type: ignore[arg-type]
    assert not check_block_eq_certificate(BP1, BP1, bad_bool_n)


