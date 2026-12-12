"""Deterministic hitting sets for sparse PIT (P2/P3) and block-disjoint depth-4 PIT (P5).

All arithmetic parameters, prime generation, weights, and test-point coordinates
are computed using exact arbitrary-precision integer arithmetic.
"""

from __future__ import annotations

import itertools
import math
from typing import Iterator, NamedTuple, Sequence


def ceil_log2_succ(d: int) -> int:
    """Exact ``ceil(log2(d + 1))`` for non-negative integer ``d``.

    For every integer ``d >= 0``, ``ceil(log2(d + 1)) == d.bit_length()``:
    - d = 0 -> ceil(log2(1)) = 0 == (0).bit_length()
    - d = 1 -> ceil(log2(2)) = 1 == (1).bit_length()
    - d = 2 -> ceil(log2(3)) = 2 == (2).bit_length()
    - d = 3 -> ceil(log2(4)) = 2 == (3).bit_length()
    - d = 4 -> ceil(log2(5)) = 3 == (4).bit_length()
    """
    if isinstance(d, bool) or not isinstance(d, int) or d < 0:
        raise ValueError(f"Degree bound d must be a non-negative int, got {d!r}.")
    return d.bit_length()


def nth_prime_upper_bound(K: int) -> int:
    """Rigorous pure-integer upper bound on the ``K``-th prime ``p_K``.

    Uses exact small values for ``K <= 6`` and a conservative integer bound
    above Rosser-Schoenfeld's ``K * (ln K + ln ln K)`` for ``K >= 6``.
    """
    if isinstance(K, bool) or not isinstance(K, int) or K < 0:
        raise ValueError(f"K must be a non-negative int, got {K!r}.")
    if K == 0:
        return 0
    small = (0, 2, 3, 5, 7, 11, 13)
    if K < len(small):
        return small[K]
    # Since K < 2^b where b = K.bit_length(), ln K < b * ln(2) < 0.694 * b
    # and ln(ln K) < ln(b) < 0.694 * b.bit_length().
    b = K.bit_length()
    scale_milli = 694 * (b + b.bit_length()) + 1000
    return (K * scale_milli + 999) // 1000


def _sieve_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    root = math.isqrt(limit)
    for p in range(2, root + 1):
        if sieve[p]:
            start = p * p
            step = p
            sieve[start : limit + 1 : step] = bytearray(((limit - start) // step) + 1)
    return [i for i, is_p in enumerate(sieve) if is_p]


def first_primes(K: int) -> list[int]:
    """Deterministically compute the exact list of the first ``K`` primes."""
    if isinstance(K, bool) or not isinstance(K, int) or K < 0:
        raise ValueError(f"K must be a non-negative int, got {K!r}.")
    if K == 0:
        return []
    limit = max(15, nth_prime_upper_bound(K))
    while True:
        primes = _sieve_up_to(limit)
        if len(primes) >= K:
            return primes[:K]
        limit *= 2


def iter_first_primes(K: int) -> Iterator[int]:
    """Stream the exact first ``K`` primes without allocating massive memory when ``K`` is huge.

    Uses a fast single sieve for ``K <= 200_000`` and a segmented sieve for larger ``K``,
    enabling budget-limited verification even when theoretical ``K`` is astronomical.
    """
    if isinstance(K, bool) or not isinstance(K, int) or K < 0:
        raise ValueError(f"K must be a non-negative int, got {K!r}.")
    if K == 0:
        return
    if K <= 200_000:
        yield from first_primes(K)
        return

    # Segmented sieve streaming primes indefinitely up to K primes.
    yielded = 0
    segment_size = 65_536
    base_primes = _sieve_up_to(segment_size)
    for p in base_primes:
        yield p
        yielded += 1
        if yielded >= K:
            return

    low = segment_size + 1
    while yielded < K:
        high = low + segment_size - 1
        need_root = math.isqrt(high)
        while base_primes[-1] < need_root:
            # Extend base primes if needed
            new_limit = max(base_primes[-1] * 2, need_root + 1024)
            base_primes = _sieve_up_to(new_limit)

        seg = bytearray(b"\x01") * (high - low + 1)
        for p in base_primes:
            if p * p > high:
                break
            start = max(p * p, ((low + p - 1) // p) * p)
            offset = start - low
            seg[offset :: p] = bytearray(((high - start) // p) + 1)
        for idx, is_p in enumerate(seg):
            if is_p:
                yield low + idx
                yielded += 1
                if yielded >= K:
                    return
        low = high + 1


# ---------------------------------------------------------------------------
# P2 / P3: Sparse Hitting Set H_{n, d, s}
# ---------------------------------------------------------------------------


class SparseHittingSetParams(NamedTuple):
    """Parameters and exact size/bit-length bounds for ``H_{n, d, s}``."""

    L: int
    K: int
    p_max: int
    max_points: int
    max_coord_bits: int


def sparse_hitting_set_params(n: int, d: int, s: int) -> SparseHittingSetParams:
    """Compute exact parameters ``(L, K, p_max, max_points, max_coord_bits)`` for ``H_{n, d, s}``.

    Matches P2.2, P3.1, and P3.2:
    - ``L = n * ceil_log2_succ(d)``
    - ``K = comb(2s, 2) * L + 1 = s * (2s - 1) * L + 1``
    - ``p_max = p_K`` (exact K-th prime)
    - ``max_points = 2 * s * K``
    - ``max_coord_bits = 1 + (2 * s - 1) * (p_max - 1)``
    """
    _validate_sparse_args(n, d, s)
    L = n * ceil_log2_succ(d)
    K = s * (2 * s - 1) * L + 1
    p_max = first_primes(K)[-1]
    max_points = 2 * s * K
    max_coord_bits = 1 + (2 * s - 1) * (p_max - 1)
    return SparseHittingSetParams(
        L=L,
        K=K,
        p_max=p_max,
        max_points=max_points,
        max_coord_bits=max_coord_bits,
    )


def sparse_hitting_set_analytical_params(
    n: int,
    d: int,
    s: int,
    exact_prime_threshold: int = 100_000,
) -> tuple[SparseHittingSetParams, bool]:
    """Compute analytical parameters for ``H_{n, d, s}`` even when ``K`` is astronomically large.

    Returns ``(params, is_exact_p_max)``. When ``K <= exact_prime_threshold``, ``p_max``
    is computed exactly via sieve; otherwise ``p_max`` uses ``nth_prime_upper_bound(K)``.
    ``L``, ``K``, and ``max_points`` are always exact.
    """
    _validate_sparse_args(n, d, s)
    L = n * ceil_log2_succ(d)
    K = s * (2 * s - 1) * L + 1
    max_points = 2 * s * K
    if K <= exact_prime_threshold:
        p_max = first_primes(K)[-1]
        is_exact = True
    else:
        p_max = nth_prime_upper_bound(K)
        is_exact = False
    max_coord_bits = 1 + (2 * s - 1) * (p_max - 1)
    return (
        SparseHittingSetParams(
            L=L,
            K=K,
            p_max=p_max,
            max_points=max_points,
            max_coord_bits=max_coord_bits,
        ),
        is_exact,
    )


def _validate_sparse_args(n: int, d: int, s: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError(f"num_vars n must be >= 1, got {n!r}.")
    if isinstance(d, bool) or not isinstance(d, int) or d < 0:
        raise ValueError(f"degree bound d must be >= 0, got {d!r}.")
    if isinstance(s, bool) or not isinstance(s, int) or s < 1:
        raise ValueError(f"sparsity bound s must be >= 1, got {s!r}.")


def kronecker_weights(n: int, d: int, p: int) -> tuple[int, ...]:
    """Compute ``w_r(p) = (d + 1)^r mod p`` for ``r = 0, ..., n - 1``."""
    base = (d + 1) % p
    weights: list[int] = []
    cur = 1 % p
    for _ in range(n):
        weights.append(cur)
        cur = (cur * base) % p
    return tuple(weights)


def generate_sparse_hitting_set(
    n: int,
    d: int,
    s: int,
    dedup: bool = False,
) -> Iterator[tuple[int, ...]]:
    """Deterministically generate exact integer test points of ``H_{n, d, s}`` (P2.5):

        (2^(j * w_0(p)), ..., 2^(j * w_{n-1}(p)))

    for ``p`` in the first ``K = comb(2s, 2) * n * ceil_log2_succ(d) + 1`` primes
    and ``j in 0 .. 2s - 1``, where ``w_r(p) = (d + 1)^r mod p``.
    """
    _validate_sparse_args(n, d, s)
    L = n * ceil_log2_succ(d)
    K = s * (2 * s - 1) * L + 1
    seen: set[tuple[int, ...]] | None = set() if dedup else None

    for p in iter_first_primes(K):
        weights = kronecker_weights(n, d, p)
        for j in range(2 * s):
            pt = tuple(1 << (j * w) for w in weights)
            if seen is not None:
                if pt in seen:
                    continue
                seen.add(pt)
            yield pt


# ---------------------------------------------------------------------------
# P5: Structured Block-Disjoint Depth-4 Hitting Set
# ---------------------------------------------------------------------------


class StructuredP5Params(NamedTuple):
    """Parameters and exact size/bit-length bounds for the P5 structured hitting set."""

    m: int
    k: int
    d: int
    s: int
    max_block_vars: int
    L_max: int
    ks: int
    K: int
    p_max: int
    num_base_points: int
    points_per_prime: int
    max_points: int
    max_coord_bits: int


def _validate_blocks(blocks: Sequence[Sequence[int]], num_vars: int | None = None) -> tuple[tuple[int, ...], ...]:
    norm = tuple(tuple(b) for b in blocks)
    if not norm:
        raise ValueError("blocks must contain at least one block.")
    seen: set[int] = set()
    for j, blk in enumerate(norm):
        if not blk:
            raise ValueError(f"Block {j} must be non-empty.")
        for v in blk:
            if isinstance(v, bool) or not isinstance(v, int) or v < 0:
                raise ValueError(f"Invalid variable index {v!r} in block {j}.")
            if num_vars is not None and v >= num_vars:
                raise ValueError(f"Variable index {v} >= num_vars={num_vars}.")
            if v in seen:
                raise ValueError(f"Variable {v} duplicated across blocks.")
            seen.add(v)
    return norm


def _p5_points_per_prime(m: int, k: int, s: int) -> tuple[int, int]:
    """Return ``(num_base_points, points_per_prime)`` for the P5 Hamming ball union."""
    if k == 0:
        return (0, 0)
    ks = k * s
    num_base_points = k * m * (s - 1) + 1
    in_v = min(num_base_points, ks)
    out_v = num_base_points - in_v
    max_r = min(k - 1, m)
    ball_in = sum(math.comb(m, r) * ((ks - 1) ** r) for r in range(max_r + 1))
    ball_out = sum(math.comb(m, r) * (ks ** r) for r in range(max_r + 1))
    return (num_base_points, in_v * ball_in + out_v * ball_out)


def structured_p5_analytical_params(
    m: int,
    d: int,
    s: int,
    k: int,
    max_block_vars: int,
    exact_prime_threshold: int = 100_000,
) -> tuple[StructuredP5Params, bool]:
    """Compute exact (or analytical prime-bounded) P5 hitting set parameters.

    Follows the P5 theorem:
    - ``L_max = max_block_vars * ceil_log2_succ(d)``
    - ``ks = k * s``
    - ``K = m * (ks * (ks - 1) // 2) * L_max + 1``
    - Base points ``u in 1 .. k*m*(s-1) + 1``
    - Variation values ``V = 1 .. ks``
    - Hamming ball of radius ``<= k - 1`` around ``(u, ..., u)`` over ``V``
    - Lifted via ``x_{j, r} = t_j^(w_r(p))`` where ``w_r(p) = (d + 1)^r mod p``.
    """
    if isinstance(m, bool) or not isinstance(m, int) or m < 1:
        raise ValueError(f"m must be >= 1, got {m!r}.")
    if isinstance(d, bool) or not isinstance(d, int) or d < 0:
        raise ValueError(f"d must be >= 0, got {d!r}.")
    if isinstance(s, bool) or not isinstance(s, int) or s < 1:
        raise ValueError(f"s must be >= 1, got {s!r}.")
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError(f"k must be >= 0, got {k!r}.")
    if isinstance(max_block_vars, bool) or not isinstance(max_block_vars, int) or max_block_vars < 1:
        raise ValueError(f"max_block_vars must be >= 1, got {max_block_vars!r}.")

    if k == 0:
        return (
            StructuredP5Params(
                m=m,
                k=0,
                d=d,
                s=s,
                max_block_vars=max_block_vars,
                L_max=0,
                ks=0,
                K=0,
                p_max=0,
                num_base_points=0,
                points_per_prime=0,
                max_points=0,
                max_coord_bits=0,
            ),
            True,
        )

    L_max = max_block_vars * ceil_log2_succ(d)
    ks = k * s
    K = m * (ks * (ks - 1) // 2) * L_max + 1
    if K <= exact_prime_threshold:
        p_max = first_primes(K)[-1]
        is_exact = True
    else:
        p_max = nth_prime_upper_bound(K)
        is_exact = False

    num_base_points, points_per_prime = _p5_points_per_prime(m, k, s)
    max_points = K * points_per_prime
    max_t = max(num_base_points, ks)
    max_weight = 1 if max_block_vars == 1 else (p_max - 1)
    # Exact upper bound on bit-length of max_t ** max_weight:
    # For a >= 1, e >= 1: a < 2^(a.bit_length()) => a^e < 2^(e * a.bit_length()).
    max_coord_bits = max(1, max_weight * max_t.bit_length())

    return (
        StructuredP5Params(
            m=m,
            k=k,
            d=d,
            s=s,
            max_block_vars=max_block_vars,
            L_max=L_max,
            ks=ks,
            K=K,
            p_max=p_max,
            num_base_points=num_base_points,
            points_per_prime=points_per_prime,
            max_points=max_points,
            max_coord_bits=max_coord_bits,
        ),
        is_exact,
    )


def structured_p5_hitting_set_params(
    blocks: Sequence[Sequence[int]],
    d: int,
    s: int,
    k: int,
) -> StructuredP5Params:
    """Compute exact P5 hitting-set parameters for given ``blocks, d, s, k``."""
    norm_blocks = _validate_blocks(blocks)
    m = len(norm_blocks)
    max_block_vars = max(len(b) for b in norm_blocks)
    params, is_exact = structured_p5_analytical_params(
        m=m,
        d=d,
        s=s,
        k=k,
        max_block_vars=max_block_vars,
        exact_prime_threshold=10**9,
    )
    assert is_exact
    return params


def generate_structured_p5_hitting_set(
    blocks: Sequence[Sequence[int]],
    d: int,
    s: int,
    k: int,
    num_vars: int | None = None,
    dedup: bool = False,
) -> Iterator[tuple[int, ...]]:
    """Deterministically generate exact integer test points for the P5 theorem.

    For each prime ``p`` among the first ``K = m * comb(k*s, 2) * L_max + 1`` primes,
    each base value ``u in 1 .. k*m*(s-1) + 1``, and each vector ``t`` in the Hamming
    ball of radius ``<= k - 1`` around ``(u, ..., u)`` with changed coordinates in
    ``V = 1 .. k*s``, yields the lifted vector ``x`` defined by:

        x[blocks[j][r]] = t_j ** w_r(p),   w_r(p) = (d + 1)^r mod p.
    """
    norm_blocks = _validate_blocks(blocks, num_vars=num_vars)
    if isinstance(d, bool) or not isinstance(d, int) or d < 0:
        raise ValueError(f"d must be >= 0, got {d!r}.")
    if isinstance(s, bool) or not isinstance(s, int) or s < 1:
        raise ValueError(f"s must be >= 1, got {s!r}.")
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError(f"k must be >= 0, got {k!r}.")

    if k == 0:
        return

    n = (max(v for blk in norm_blocks for v in blk) + 1) if num_vars is None else num_vars
    m = len(norm_blocks)
    max_block_vars = max(len(blk) for blk in norm_blocks)
    L_max = max_block_vars * ceil_log2_succ(d)
    ks = k * s
    K = m * (ks * (ks - 1) // 2) * L_max + 1
    u_max = k * m * (s - 1) + 1
    max_t = max(u_max, ks)
    variation_values = tuple(range(1, ks + 1))
    max_radius = min(k - 1, m)

    seen: set[tuple[int, ...]] | None = set() if dedup else None

    for p in iter_first_primes(K):
        # Compute Kronecker weights up to max_block_vars once per prime.
        shared_weights = kronecker_weights(max_block_vars, d, p)
        distinct_weights = sorted(set(shared_weights))
        # Precompute val ** w for all val in 1..max_t and all occurring weights w.
        pow_table: dict[int, dict[int, int]] = {
            val: {w: pow(val, w) for w in distinct_weights}
            for val in range(1, max_t + 1)
        }

        for u in range(1, u_max + 1):
            # Base lifted vector for (u, ..., u)
            base_x = [1] * n
            u_pows = pow_table[u]
            for blk in norm_blocks:
                for r, var_idx in enumerate(blk):
                    base_x[var_idx] = u_pows[shared_weights[r]]

            v_choices = tuple(v for v in variation_values if v != u)

            for radius in range(max_radius + 1):
                if radius == 0:
                    pt = tuple(base_x)
                    if seen is not None:
                        if pt in seen:
                            continue
                        seen.add(pt)
                    yield pt
                    continue

                if not v_choices:
                    continue

                for positions in itertools.combinations(range(m), radius):
                    for repls in itertools.product(v_choices, repeat=radius):
                        x_vec = list(base_x)
                        for pos, val in zip(positions, repls):
                            val_pows = pow_table[val]
                            blk = norm_blocks[pos]
                            for r, var_idx in enumerate(blk):
                                x_vec[var_idx] = val_pows[shared_weights[r]]
                        pt = tuple(x_vec)
                        if seen is not None:
                            if pt in seen:
                                continue
                            seen.add(pt)
                        yield pt
