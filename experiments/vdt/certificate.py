"""Machine-checkable equivalence/inequivalence certificates and independent checkers (P4.3 & P5).

Trusted Computing Base (TCB) of the independent checkers:
- Program representation & exact rational evaluator (``eval_program``)
- Conservative static analysis (``infer_bounds`` / ``infer_block_bounds``)
- Deterministic hitting-set generator (``first_primes``, ``generate_sparse_hitting_set``,
  ``generate_structured_p5_hitting_set``)

The checker NEVER trusts bounds, primes, hitting-set completeness, or evaluation
results claimed in a certificate: it independently re-derives bounds, verifies prime
lists and complete hitting-set coverage, and re-evaluates both programs on every point.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Union

from .hitting_set import (
    ceil_log2_succ,
    first_primes,
    generate_sparse_hitting_set,
    generate_structured_p5_hitting_set,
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
class NeqCertificate:
    """Refutation witness proving ``P != Q`` via a concrete exact counterexample."""

    point: tuple[Fraction, ...]
    val_p: Fraction
    val_q: Fraction
    queries_used: int = 0


@dataclass(frozen=True)
class EqCertificate:
    """Equivalence certificate for P0-P4 sparse hitting-set verification."""

    num_vars: int
    degree_bound: int
    sparsity_bound: int
    L: int
    K: int
    primes: tuple[int, ...]
    dedup: bool
    records: tuple[tuple[tuple[int, ...], Fraction], ...]


@dataclass(frozen=True)
class BlockEqCertificate:
    """Equivalence certificate for P5 structured block-disjoint depth-4 verification."""

    num_vars: int
    blocks: tuple[tuple[int, ...], ...]
    k: int
    m: int
    degree_bound: int
    sparsity_bound: int
    max_block_vars: int
    L_max: int
    K: int
    primes: tuple[int, ...]
    dedup: bool
    records: tuple[tuple[tuple[int, ...], Fraction], ...]


Certificate = Union[EqCertificate, BlockEqCertificate, NeqCertificate]


def _is_exact_int(v: object) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _is_exact_fraction(v: object) -> bool:
    return isinstance(v, Fraction)


def _is_supported_general_program(prog: object) -> bool:
    return isinstance(prog, (ExprProgram, SLP, BlockSumOfProducts)) and prog.num_vars >= 1


def _serialize_int(n: int) -> str:
    """Lossless O(bits) canonical hex encoding avoiding Python's base-10 digit limit."""
    return hex(n)


def _serialize_fraction(f: Fraction) -> list[str]:
    return [hex(f.numerator), hex(f.denominator)]


def certificate_to_json(cert: Certificate) -> str:
    """Serialize any certificate to canonical compact JSON for exact size measurement."""
    if isinstance(cert, NeqCertificate):
        payload = {
            "type": "neq",
            "point": [_serialize_fraction(v) for v in cert.point],
            "val_p": _serialize_fraction(cert.val_p),
            "val_q": _serialize_fraction(cert.val_q),
            "queries_used": cert.queries_used,
        }
    elif isinstance(cert, EqCertificate):
        payload = {
            "type": "eq_sparse",
            "num_vars": cert.num_vars,
            "degree_bound": cert.degree_bound,
            "sparsity_bound": cert.sparsity_bound,
            "L": cert.L,
            "K": cert.K,
            "primes": list(cert.primes),
            "dedup": cert.dedup,
            "records": [
                [[_serialize_int(c) for c in pt], _serialize_fraction(val)]
                for pt, val in cert.records
            ],
        }
    elif isinstance(cert, BlockEqCertificate):
        payload = {
            "type": "eq_block_p5",
            "num_vars": cert.num_vars,
            "blocks": [list(b) for b in cert.blocks],
            "k": cert.k,
            "m": cert.m,
            "degree_bound": cert.degree_bound,
            "sparsity_bound": cert.sparsity_bound,
            "max_block_vars": cert.max_block_vars,
            "L_max": cert.L_max,
            "K": cert.K,
            "primes": list(cert.primes),
            "dedup": cert.dedup,
            "records": [
                [[_serialize_int(c) for c in pt], _serialize_fraction(val)]
                for pt, val in cert.records
            ],
        }
    else:
        raise TypeError(f"Unknown certificate type: {type(cert).__name__}")
    return json.dumps(payload, separators=(",", ":"))


def certificate_size_bytes(cert: Certificate) -> int:
    """Return exact serialized UTF-8 byte size of ``cert``."""
    return len(certificate_to_json(cert).encode("utf-8"))


# ---------------------------------------------------------------------------
# Independent Certificate Checkers
# ---------------------------------------------------------------------------


def check_neq_certificate_verbose(
    P: Program,
    Q: Program,
    cert: NeqCertificate,
) -> tuple[bool, str]:
    """Independently verify a ``NeqCertificate``. Returns ``(is_valid, reason)``."""
    if not isinstance(cert, NeqCertificate):
        return (False, f"Expected NeqCertificate, got {type(cert).__name__}.")
    if not (_is_supported_general_program(P) and _is_supported_general_program(Q)):
        return (False, "Unsupported program model.")
    if P.num_vars != Q.num_vars:
        return (False, f"Input dimension mismatch: P has {P.num_vars}, Q has {Q.num_vars}.")
    if len(cert.point) != P.num_vars:
        return (False, f"Counterexample length {len(cert.point)} != num_vars {P.num_vars}.")
    if not all(_is_exact_fraction(v) for v in cert.point):
        return (False, "Counterexample contains non-Fraction coordinate.")
    if not (_is_exact_fraction(cert.val_p) and _is_exact_fraction(cert.val_q)):
        return (False, "Claimed outputs must be exact Fractions.")

    try:
        actual_p = eval_program(P, cert.point)
        actual_q = eval_program(Q, cert.point)
    except Exception as exc:
        return (False, f"Evaluation failed on counterexample: {exc}")

    if actual_p != cert.val_p:
        return (False, f"Forged P(x): claimed {cert.val_p}, actual {actual_p}.")
    if actual_q != cert.val_q:
        return (False, f"Forged Q(x): claimed {cert.val_q}, actual {actual_q}.")
    if actual_p == actual_q:
        return (False, f"Invalid counterexample: P(x) == Q(x) == {actual_p}.")

    return (True, "ok")


def check_neq_certificate(P: Program, Q: Program, cert: NeqCertificate) -> bool:
    """Return ``True`` iff ``cert`` is a valid independent refutation proof of ``P != Q``."""
    valid, _ = check_neq_certificate_verbose(P, Q, cert)
    return valid


def check_eq_certificate_verbose(
    P: Program,
    Q: Program,
    cert: EqCertificate | BlockEqCertificate,
) -> tuple[bool, str]:
    """Independently verify an ``EqCertificate`` or ``BlockEqCertificate``."""
    if isinstance(cert, BlockEqCertificate):
        if not (isinstance(P, BlockSumOfProducts) and isinstance(Q, BlockSumOfProducts)):
            return (False, "BlockEqCertificate requires BlockSumOfProducts programs.")
        return check_block_eq_certificate_verbose(P, Q, cert)

    if not isinstance(cert, EqCertificate):
        return (False, f"Expected EqCertificate, got {type(cert).__name__}.")
    if not (_is_supported_general_program(P) and _is_supported_general_program(Q)):
        return (False, "Unsupported program model.")
    if P.num_vars != Q.num_vars:
        return (False, f"Input dimension mismatch: P has {P.num_vars}, Q has {Q.num_vars}.")
    n = P.num_vars
    if not _is_exact_int(cert.num_vars) or cert.num_vars != n:
        return (False, f"Certificate num_vars {cert.num_vars!r} != {n}.")
    if not _is_exact_int(cert.degree_bound) or cert.degree_bound < 0:
        return (False, f"Invalid degree_bound {cert.degree_bound!r}.")
    if not _is_exact_int(cert.sparsity_bound) or cert.sparsity_bound < 1:
        return (False, f"Invalid sparsity_bound {cert.sparsity_bound!r}.")

    # 1. Independently re-verify static bounds (rejects underestimated bounds).
    d1, s1 = infer_bounds(P)
    d2, s2 = infer_bounds(Q)
    req_d = max(d1, d2)
    req_s = max(s1, s2, 1)
    if cert.degree_bound < req_d:
        return (False, f"Underestimated degree_bound: cert has {cert.degree_bound}, static bound requires >= {req_d}.")
    if cert.sparsity_bound < req_s:
        return (False, f"Underestimated sparsity_bound: cert has {cert.sparsity_bound}, static bound requires >= {req_s}.")

    # 2. Independently verify derived hitting-set parameters and prime list.
    if not isinstance(cert.dedup, bool):
        return (False, f"Invalid dedup flag {cert.dedup!r}.")
    expected_L = n * ceil_log2_succ(cert.degree_bound)
    expected_K = cert.sparsity_bound * (2 * cert.sparsity_bound - 1) * expected_L + 1
    if not _is_exact_int(cert.L) or cert.L != expected_L:
        return (False, f"Incorrect L: cert has {cert.L!r}, expected {expected_L}.")
    if not _is_exact_int(cert.K) or cert.K != expected_K:
        return (False, f"Incorrect K: cert has {cert.K!r}, expected {expected_K}.")
    if not isinstance(cert.primes, (tuple, list)) or not all(_is_exact_int(p) for p in cert.primes):
        return (False, "Invalid prime list types.")
    expected_primes = tuple(first_primes(expected_K))
    if tuple(cert.primes) != expected_primes:
        return (False, "Tampered or incomplete prime list.")

    # 3. Validate record types and re-verify complete hitting-set coverage.
    if cert.dedup:
        rec_map: dict[tuple[int, ...], Fraction] = {}
        for idx, item in enumerate(cert.records):
            if not isinstance(item, tuple) or len(item) != 2:
                return (False, f"Malformed record at index {idx}.")
            pt, claimed_val = item
            if not isinstance(pt, tuple) or len(pt) != n or not all(_is_exact_int(c) for c in pt):
                return (False, f"Malformed point at record {idx}.")
            if not _is_exact_fraction(claimed_val):
                return (False, f"Non-Fraction value at record {idx}.")
            if pt in rec_map and rec_map[pt] != claimed_val:
                return (False, f"Inconsistent duplicate value for point {pt}.")
            rec_map[pt] = claimed_val

        for exp_pt in generate_sparse_hitting_set(n, cert.degree_bound, cert.sparsity_bound, dedup=True):
            if exp_pt not in rec_map:
                return (False, f"Incomplete hitting set: missing required test point {exp_pt}.")

        # 4. Re-evaluate P and Q on every recorded point (rejects forged outputs).
        for pt, claimed_val in rec_map.items():
            actual_p = eval_program(P, pt)
            actual_q = eval_program(Q, pt)
            if actual_p != claimed_val or actual_q != claimed_val or actual_p != actual_q:
                return (
                    False,
                    f"Evaluation mismatch at {pt}: claimed={claimed_val}, P={actual_p}, Q={actual_q}.",
                )
    else:
        expected_iter = generate_sparse_hitting_set(n, cert.degree_bound, cert.sparsity_bound, dedup=False)
        checked = 0
        for idx, exp_pt in enumerate(expected_iter):
            if idx >= len(cert.records):
                return (False, f"Incomplete hitting set: missing point at index {idx}.")
            item = cert.records[idx]
            if not isinstance(item, tuple) or len(item) != 2:
                return (False, f"Malformed record at index {idx}.")
            pt, claimed_val = item
            if not isinstance(pt, tuple) or len(pt) != n or not all(_is_exact_int(c) for c in pt):
                return (False, f"Malformed point at record {idx}.")
            if pt != exp_pt:
                return (False, f"Point mismatch at index {idx}: cert has {pt}, expected {exp_pt}.")
            if not _is_exact_fraction(claimed_val):
                return (False, f"Non-Fraction value at record {idx}.")
            actual_p = eval_program(P, pt)
            actual_q = eval_program(Q, pt)
            if actual_p != claimed_val or actual_q != claimed_val or actual_p != actual_q:
                return (
                    False,
                    f"Evaluation mismatch at {pt}: claimed={claimed_val}, P={actual_p}, Q={actual_q}.",
                )
            checked += 1
        if len(cert.records) != checked:
            return (False, f"Unexpected extra records: cert has {len(cert.records)}, expected {checked}.")

    return (True, "ok")


def check_eq_certificate(
    P: Program,
    Q: Program,
    cert: EqCertificate | BlockEqCertificate,
) -> bool:
    """Return ``True`` iff ``cert`` is a valid independent equivalence proof of ``P == Q``."""
    valid, _ = check_eq_certificate_verbose(P, Q, cert)
    return valid


def check_block_eq_certificate_verbose(
    P: BlockSumOfProducts,
    Q: BlockSumOfProducts,
    cert: BlockEqCertificate,
) -> tuple[bool, str]:
    """Independently verify a P5 ``BlockEqCertificate``."""
    if not isinstance(cert, BlockEqCertificate):
        return (False, f"Expected BlockEqCertificate, got {type(cert).__name__}.")
    if not (isinstance(P, BlockSumOfProducts) and isinstance(Q, BlockSumOfProducts)):
        return (False, "Programs must be BlockSumOfProducts instances.")
    if P.num_vars != Q.num_vars:
        return (False, f"Input dimension mismatch: P has {P.num_vars}, Q has {Q.num_vars}.")
    if P.blocks != Q.blocks:
        return (False, "Programs have incompatible variable block partitions.")
    n = P.num_vars
    if not _is_exact_int(cert.num_vars) or cert.num_vars != n:
        return (False, f"Certificate num_vars {cert.num_vars!r} != {n}.")
    if cert.blocks != P.blocks:
        return (False, "Certificate blocks do not match program blocks.")
    if not isinstance(cert.dedup, bool):
        return (False, f"Invalid dedup flag {cert.dedup!r}.")

    # 1. Independently re-verify P5 static structural bounds.
    bp = infer_block_bounds(P)
    bq = infer_block_bounds(Q)
    req_k = bp.k + bq.k
    req_m = len(P.blocks)
    req_d = max(bp.d, bq.d)
    req_s = max(bp.s, bq.s, 1)
    req_mbv = max(len(b) for b in P.blocks)

    if not _is_exact_int(cert.k) or cert.k < req_k:
        return (False, f"Underestimated k: cert has {cert.k}, required >= {req_k}.")
    if not _is_exact_int(cert.m) or cert.m != req_m:
        return (False, f"Mismatched m: cert has {cert.m}, expected {req_m}.")
    if not _is_exact_int(cert.degree_bound) or cert.degree_bound < req_d:
        return (False, f"Underestimated degree_bound: cert has {cert.degree_bound}, required >= {req_d}.")
    if not _is_exact_int(cert.sparsity_bound) or cert.sparsity_bound < req_s:
        return (False, f"Underestimated sparsity_bound: cert has {cert.sparsity_bound}, required >= {req_s}.")
    if not _is_exact_int(cert.max_block_vars) or cert.max_block_vars != req_mbv:
        return (False, f"Mismatched max_block_vars: cert has {cert.max_block_vars!r}, expected {req_mbv}.")

    # Trivial zero case: both P and Q have 0 terms.
    if cert.k == 0:
        if (
            not _is_exact_int(cert.L_max)
            or not _is_exact_int(cert.K)
            or cert.L_max != 0
            or cert.K != 0
            or not isinstance(cert.primes, (tuple, list))
            or len(cert.primes) != 0
            or len(cert.records) != 0
        ):
            return (False, "Malformed trivial k=0 certificate.")
        return (True, "ok")

    # 2. Independently verify derived P5 hitting-set parameters and primes.
    expected_L_max = cert.max_block_vars * ceil_log2_succ(cert.degree_bound)
    ks = cert.k * cert.sparsity_bound
    expected_K = cert.m * (ks * (ks - 1) // 2) * expected_L_max + 1
    if not _is_exact_int(cert.L_max) or cert.L_max != expected_L_max:
        return (False, f"Incorrect L_max: cert has {cert.L_max!r}, expected {expected_L_max}.")
    if not _is_exact_int(cert.K) or cert.K != expected_K:
        return (False, f"Incorrect K: cert has {cert.K!r}, expected {expected_K}.")
    if not isinstance(cert.primes, (tuple, list)) or not all(_is_exact_int(p) for p in cert.primes):
        return (False, "Invalid prime list types.")
    expected_primes = tuple(first_primes(expected_K))
    if tuple(cert.primes) != expected_primes:
        return (False, "Tampered or incomplete prime list.")

    # 3. Independently verify complete P5 hitting-set coverage and re-evaluate every point.
    if cert.dedup:
        rec_map: dict[tuple[int, ...], Fraction] = {}
        for idx, item in enumerate(cert.records):
            if not isinstance(item, tuple) or len(item) != 2:
                return (False, f"Malformed record at index {idx}.")
            pt, claimed_val = item
            if not isinstance(pt, tuple) or len(pt) != n or not all(_is_exact_int(c) for c in pt):
                return (False, f"Malformed point at record {idx}.")
            if not _is_exact_fraction(claimed_val):
                return (False, f"Non-Fraction value at record {idx}.")
            if pt in rec_map and rec_map[pt] != claimed_val:
                return (False, f"Inconsistent duplicate value for point {pt}.")
            rec_map[pt] = claimed_val

        for exp_pt in generate_structured_p5_hitting_set(
            cert.blocks,
            cert.degree_bound,
            cert.sparsity_bound,
            cert.k,
            num_vars=n,
            dedup=True,
        ):
            if exp_pt not in rec_map:
                return (False, f"Incomplete P5 hitting set: missing point {exp_pt}.")

        for pt, claimed_val in rec_map.items():
            actual_p = eval_block_program(P, pt)
            actual_q = eval_block_program(Q, pt)
            if actual_p != claimed_val or actual_q != claimed_val or actual_p != actual_q:
                return (
                    False,
                    f"Evaluation mismatch at {pt}: claimed={claimed_val}, P={actual_p}, Q={actual_q}.",
                )
    else:
        expected_iter = generate_structured_p5_hitting_set(
            cert.blocks,
            cert.degree_bound,
            cert.sparsity_bound,
            cert.k,
            num_vars=n,
            dedup=False,
        )
        checked = 0
        for idx, exp_pt in enumerate(expected_iter):
            if idx >= len(cert.records):
                return (False, f"Incomplete P5 hitting set: missing point at index {idx}.")
            item = cert.records[idx]
            if not isinstance(item, tuple) or len(item) != 2:
                return (False, f"Malformed record at index {idx}.")
            pt, claimed_val = item
            if not isinstance(pt, tuple) or len(pt) != n or not all(_is_exact_int(c) for c in pt):
                return (False, f"Malformed point at record {idx}.")
            if pt != exp_pt:
                return (False, f"Point mismatch at index {idx}: cert has {pt}, expected {exp_pt}.")
            if not _is_exact_fraction(claimed_val):
                return (False, f"Non-Fraction value at record {idx}.")
            actual_p = eval_block_program(P, pt)
            actual_q = eval_block_program(Q, pt)
            if actual_p != claimed_val or actual_q != claimed_val or actual_p != actual_q:
                return (
                    False,
                    f"Evaluation mismatch at {pt}: claimed={claimed_val}, P={actual_p}, Q={actual_q}.",
                )
            checked += 1
        if len(cert.records) != checked:
            return (False, f"Unexpected extra records: cert has {len(cert.records)}, expected {checked}.")

    return (True, "ok")


def check_block_eq_certificate(
    P: BlockSumOfProducts,
    Q: BlockSumOfProducts,
    cert: BlockEqCertificate,
) -> bool:
    """Return ``True`` iff ``cert`` is a valid independent P5 equivalence proof."""
    valid, _ = check_block_eq_certificate_verbose(P, Q, cert)
    return valid
