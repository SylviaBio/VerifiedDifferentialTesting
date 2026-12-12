"""Exact arithmetic program representations (AST, SLP/DAG, BlockSumOfProducts),
exact rational evaluation, and symbolic polynomial expansion.

All semantics strictly use exact rational arithmetic (``fractions.Fraction``).
Floating-point values are explicitly rejected.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Union

Poly = dict[tuple[int, ...], Fraction]


def to_exact_fraction(value: Fraction | int | str) -> Fraction:
    """Convert an exact rational input to ``Fraction``, rejecting floats and bools."""
    if isinstance(value, bool):
        raise TypeError("Boolean values are not valid rational numbers.")
    if isinstance(value, float):
        raise TypeError("Floating-point values are forbidden in exact rational semantics.")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, str):
        if "." in value or "e" in value or "E" in value:
            raise TypeError(
                f"Decimal/scientific float string {value!r} is forbidden; use exact integer or 'p/q'."
            )
        return Fraction(value)
    raise TypeError(f"Unsupported rational value type: {type(value).__name__}")


def _coerce_point(x: Sequence[Fraction | int], num_vars: int | None = None) -> tuple[Fraction, ...]:
    if num_vars is not None and len(x) != num_vars:
        raise ValueError(f"Expected input vector of length {num_vars}, got {len(x)}.")
    return tuple(to_exact_fraction(v) for v in x)


# ---------------------------------------------------------------------------
# AST Expressions
# ---------------------------------------------------------------------------


class Expr:
    """Base class for exact arithmetic expression ASTs."""

    def __add__(self, other: Expr | Fraction | int) -> Expr:
        return Add(self, _as_expr(other))

    def __radd__(self, other: Expr | Fraction | int) -> Expr:
        return Add(_as_expr(other), self)

    def __sub__(self, other: Expr | Fraction | int) -> Expr:
        return Sub(self, _as_expr(other))

    def __rsub__(self, other: Expr | Fraction | int) -> Expr:
        return Sub(_as_expr(other), self)

    def __mul__(self, other: Expr | Fraction | int) -> Expr:
        return Mul(self, _as_expr(other))

    def __rmul__(self, other: Expr | Fraction | int) -> Expr:
        return Mul(_as_expr(other), self)

    def __neg__(self) -> Expr:
        return Mul(Const(Fraction(-1)), self)


def _as_expr(value: Expr | Fraction | int) -> Expr:
    if isinstance(value, Expr):
        return value
    return Const(to_exact_fraction(value))


@dataclass(frozen=True)
class Const(Expr):
    value: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", to_exact_fraction(self.value))


@dataclass(frozen=True)
class Var(Expr):
    index: int

    def __post_init__(self) -> None:
        if isinstance(self.index, bool) or not isinstance(self.index, int) or self.index < 0:
            raise ValueError(f"Variable index must be a non-negative int, got {self.index!r}.")


@dataclass(frozen=True)
class Add(Expr):
    left: Expr
    right: Expr


@dataclass(frozen=True)
class Sub(Expr):
    left: Expr
    right: Expr


@dataclass(frozen=True)
class Mul(Expr):
    left: Expr
    right: Expr


def const(value: Fraction | int | str) -> Const:
    return Const(to_exact_fraction(value))


def var(index: int) -> Var:
    return Var(index)


def pow_expr(base: Expr, exponent: int) -> Expr:
    """Build an AST representing ``base^exponent`` for non-negative integer ``exponent``."""
    if isinstance(exponent, bool) or not isinstance(exponent, int) or exponent < 0:
        raise ValueError(f"Exponent must be a non-negative integer, got {exponent!r}.")
    if exponent == 0:
        return Const(Fraction(1))
    if exponent == 1:
        return base
    # Binary tree multiplication (note: AST duplicates subtrees; use SLPBuilder for DAG sharing).
    half = pow_expr(base, exponent // 2)
    sq = Mul(half, half)
    if exponent % 2 == 1:
        return Mul(sq, base)
    return sq


def expr_vars(expr: Expr) -> set[int]:
    """Return the set of variable indices occurring in ``expr``."""
    found: set[int] = set()
    stack: list[Expr] = [expr]
    while stack:
        node = stack.pop()
        if isinstance(node, Var):
            found.add(node.index)
        elif isinstance(node, (Add, Sub, Mul)):
            stack.append(node.left)
            stack.append(node.right)
        elif isinstance(node, Const):
            pass
        else:
            raise TypeError(f"Unknown Expr node: {type(node).__name__}")
    return found


def expr_size(expr: Expr) -> int:
    """Return the number of AST nodes in ``expr``."""
    count = 0
    stack: list[Expr] = [expr]
    while stack:
        node = stack.pop()
        count += 1
        if isinstance(node, (Add, Sub, Mul)):
            stack.append(node.left)
            stack.append(node.right)
        elif not isinstance(node, (Const, Var)):
            raise TypeError(f"Unknown Expr node: {type(node).__name__}")
    return count


@dataclass(frozen=True)
class ExprProgram:
    """Arithmetic expression paired with explicit input dimension ``num_vars``."""

    num_vars: int
    expr: Expr
    name: str = ""

    def __post_init__(self) -> None:
        if isinstance(self.num_vars, bool) or not isinstance(self.num_vars, int) or self.num_vars < 1:
            raise ValueError(f"num_vars must be >= 1, got {self.num_vars!r}.")
        used = expr_vars(self.expr)
        if used and max(used) >= self.num_vars:
            raise ValueError(
                f"Expression uses variable index {max(used)}, which exceeds num_vars={self.num_vars}."
            )

    @property
    def input_count(self) -> int:
        return self.num_vars


# ---------------------------------------------------------------------------
# Straight-Line Program (SLP / DAG)
# ---------------------------------------------------------------------------


class SLPInst:
    """Base class for SLP instructions."""


@dataclass(frozen=True)
class SLPLoadConst(SLPInst):
    value: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", to_exact_fraction(self.value))


@dataclass(frozen=True)
class SLPLoadVar(SLPInst):
    var_index: int

    def __post_init__(self) -> None:
        if isinstance(self.var_index, bool) or not isinstance(self.var_index, int) or self.var_index < 0:
            raise ValueError(f"var_index must be a non-negative int, got {self.var_index!r}.")


@dataclass(frozen=True)
class SLPAdd(SLPInst):
    left: int
    right: int


@dataclass(frozen=True)
class SLPSub(SLPInst):
    left: int
    right: int


@dataclass(frozen=True)
class SLPMul(SLPInst):
    left: int
    right: int


@dataclass(frozen=True)
class SLP:
    """Acyclic Straight-Line Program (DAG) with shared subexpressions."""

    num_vars: int
    instructions: tuple[SLPInst, ...]
    output_index: int | None = None
    name: str = ""

    def __post_init__(self) -> None:
        if isinstance(self.num_vars, bool) or not isinstance(self.num_vars, int) or self.num_vars < 1:
            raise ValueError(f"num_vars must be >= 1, got {self.num_vars!r}.")
        insts = tuple(self.instructions)
        object.__setattr__(self, "instructions", insts)
        if not insts:
            raise ValueError("SLP must contain at least one instruction.")
        out_idx = len(insts) - 1 if self.output_index is None else self.output_index
        if isinstance(out_idx, bool) or not isinstance(out_idx, int) or not (0 <= out_idx < len(insts)):
            raise ValueError(f"Invalid output_index {out_idx!r} for SLP of length {len(insts)}.")
        object.__setattr__(self, "output_index", out_idx)

        for idx, inst in enumerate(insts):
            if isinstance(inst, SLPLoadConst):
                continue
            elif isinstance(inst, SLPLoadVar):
                if inst.var_index >= self.num_vars:
                    raise ValueError(
                        f"Instruction {idx} references variable {inst.var_index} >= num_vars={self.num_vars}."
                    )
            elif isinstance(inst, (SLPAdd, SLPSub, SLPMul)):
                if not (0 <= inst.left < idx and 0 <= inst.right < idx):
                    raise ValueError(
                        f"Instruction {idx} has non-acyclic/out-of-range operands ({inst.left}, {inst.right})."
                    )
            else:
                raise TypeError(f"Unknown SLP instruction type: {type(inst).__name__}")

    @property
    def input_count(self) -> int:
        return self.num_vars

    @property
    def size(self) -> int:
        return len(self.instructions)


def slp_vars(slp: SLP) -> set[int]:
    """Return the set of variable indices referenced by ``slp``."""
    return {inst.var_index for inst in slp.instructions if isinstance(inst, SLPLoadVar)}


class SLPBuilder:
    """Ergonomic builder for DAG/SLP programs with shared subexpressions."""

    def __init__(self, num_vars: int, name: str = "") -> None:
        if isinstance(num_vars, bool) or not isinstance(num_vars, int) or num_vars < 1:
            raise ValueError(f"num_vars must be >= 1, got {num_vars!r}.")
        self.num_vars = num_vars
        self.name = name
        self._insts: list[SLPInst] = []

    def _emit(self, inst: SLPInst) -> int:
        self._insts.append(inst)
        return len(self._insts) - 1

    def const(self, value: Fraction | int | str) -> int:
        return self._emit(SLPLoadConst(to_exact_fraction(value)))

    def var(self, index: int) -> int:
        return self._emit(SLPLoadVar(index))

    def add(self, left: int, right: int) -> int:
        return self._emit(SLPAdd(left, right))

    def sub(self, left: int, right: int) -> int:
        return self._emit(SLPSub(left, right))

    def mul(self, left: int, right: int) -> int:
        return self._emit(SLPMul(left, right))

    def neg(self, reg: int) -> int:
        neg_one = self.const(-1)
        return self.mul(neg_one, reg)

    def pow_repeated_squaring(self, base_reg: int, exponent: int) -> int:
        """Compute ``base_reg^exponent`` using O(log exponent) shared DAG multiplications."""
        if isinstance(exponent, bool) or not isinstance(exponent, int) or exponent < 0:
            raise ValueError(f"Exponent must be a non-negative integer, got {exponent!r}.")
        if exponent == 0:
            return self.const(1)
        if exponent == 1:
            return base_reg
        result: int | None = None
        power = base_reg
        e = exponent
        while e > 0:
            if e & 1:
                result = power if result is None else self.mul(result, power)
            e >>= 1
            if e > 0:
                power = self.mul(power, power)
        assert result is not None
        return result

    def emit_expr(self, expr: Expr) -> int:
        """Lower an ``Expr`` AST into this SLP (with structural hash-consing for common subexpressions)."""
        memo: dict[Expr, int] = {}

        def _rec(node: Expr) -> int:
            if node in memo:
                return memo[node]
            if isinstance(node, Const):
                reg = self.const(node.value)
            elif isinstance(node, Var):
                reg = self.var(node.index)
            elif isinstance(node, Add):
                reg = self.add(_rec(node.left), _rec(node.right))
            elif isinstance(node, Sub):
                reg = self.sub(_rec(node.left), _rec(node.right))
            elif isinstance(node, Mul):
                reg = self.mul(_rec(node.left), _rec(node.right))
            else:
                raise TypeError(f"Unknown Expr node: {type(node).__name__}")
            memo[node] = reg
            return reg

        return _rec(expr)

    def emit_slp(self, sub_slp: SLP) -> int:
        """Inline another SLP into this builder, returning its output register."""
        if sub_slp.num_vars > self.num_vars:
            raise ValueError("Sub-SLP has more variables than builder.")
        mapping: list[int] = []
        for inst in sub_slp.instructions:
            if isinstance(inst, SLPLoadConst):
                mapping.append(self.const(inst.value))
            elif isinstance(inst, SLPLoadVar):
                mapping.append(self.var(inst.var_index))
            elif isinstance(inst, SLPAdd):
                mapping.append(self.add(mapping[inst.left], mapping[inst.right]))
            elif isinstance(inst, SLPSub):
                mapping.append(self.sub(mapping[inst.left], mapping[inst.right]))
            elif isinstance(inst, SLPMul):
                mapping.append(self.mul(mapping[inst.left], mapping[inst.right]))
            else:
                raise TypeError(f"Unknown SLP instruction: {type(inst).__name__}")
        assert sub_slp.output_index is not None
        return mapping[sub_slp.output_index]

    def build(self, output_index: int | None = None) -> SLP:
        return SLP(
            num_vars=self.num_vars,
            instructions=tuple(self._insts),
            output_index=output_index,
            name=self.name,
        )


# ---------------------------------------------------------------------------
# P5 Structured Representation: Block-Disjoint Depth-4 Sum of Products
# ---------------------------------------------------------------------------


FactorProg = Union[Expr, SLP]


def _factor_vars(factor: FactorProg) -> set[int]:
    if isinstance(factor, Expr):
        return expr_vars(factor)
    if isinstance(factor, SLP):
        return slp_vars(factor)
    raise TypeError(f"Unsupported factor type: {type(factor).__name__}")


@dataclass(frozen=True)
class BlockSumOfProducts:
    """Structured depth-4 program:

        F(x^(1), ..., x^(m)) = sum_{i=1}^k prod_{j=1}^m f_{ij}(x^(j))

    where ``blocks[j]`` lists the disjoint global variable indices belonging to
    block ``j``, and each factor ``terms[i][j]`` uses only variables from ``blocks[j]``.
    """

    num_vars: int
    blocks: tuple[tuple[int, ...], ...]
    terms: tuple[tuple[FactorProg, ...], ...]
    name: str = ""

    def __post_init__(self) -> None:
        if isinstance(self.num_vars, bool) or not isinstance(self.num_vars, int) or self.num_vars < 1:
            raise ValueError(f"num_vars must be >= 1, got {self.num_vars!r}.")

        norm_blocks = tuple(tuple(b) for b in self.blocks)
        if not norm_blocks:
            raise ValueError("blocks must contain at least one variable block.")

        seen_vars: set[int] = set()
        for j, blk in enumerate(norm_blocks):
            if not blk:
                raise ValueError(f"Block {j} must be non-empty.")
            for v in blk:
                if isinstance(v, bool) or not isinstance(v, int) or not (0 <= v < self.num_vars):
                    raise ValueError(f"Invalid variable index {v!r} in block {j}.")
                if v in seen_vars:
                    raise ValueError(f"Variable {v} appears in multiple blocks (blocks must be disjoint).")
                seen_vars.add(v)
        object.__setattr__(self, "blocks", norm_blocks)

        m = len(norm_blocks)
        norm_terms = tuple(tuple(term) for term in self.terms)
        for i, term in enumerate(norm_terms):
            if len(term) != m:
                raise ValueError(f"Term {i} has {len(term)} factors, expected m={m}.")
            for j, factor in enumerate(term):
                if isinstance(factor, SLP) and factor.num_vars != self.num_vars:
                    raise ValueError(
                        f"SLP factor ({i}, {j}) has num_vars={factor.num_vars}, expected {self.num_vars}."
                    )
                used = _factor_vars(factor)
                allowed = set(norm_blocks[j])
                if not used.issubset(allowed):
                    raise ValueError(
                        f"Factor ({i}, {j}) uses variables {sorted(used - allowed)} outside block {j}={norm_blocks[j]}."
                    )
        object.__setattr__(self, "terms", norm_terms)

    @property
    def input_count(self) -> int:
        return self.num_vars

    @property
    def k(self) -> int:
        return len(self.terms)

    @property
    def m(self) -> int:
        return len(self.blocks)

    def to_slp(self) -> SLP:
        """Lower this structured program to an equivalent flat SLP."""
        b = SLPBuilder(self.num_vars, name=self.name)
        if not self.terms:
            b.const(0)
            return b.build()
        term_regs: list[int] = []
        for term in self.terms:
            prod_reg: int | None = None
            for factor in term:
                f_reg = b.emit_expr(factor) if isinstance(factor, Expr) else b.emit_slp(factor)
                prod_reg = f_reg if prod_reg is None else b.mul(prod_reg, f_reg)
            assert prod_reg is not None
            term_regs.append(prod_reg)
        acc = term_regs[0]
        for reg in term_regs[1:]:
            acc = b.add(acc, reg)
        return b.build(acc)

    def to_expr_program(self) -> ExprProgram:
        """Lower this structured program to an ``ExprProgram`` (requires Expr factors)."""
        if not self.terms:
            return ExprProgram(self.num_vars, Const(Fraction(0)), name=self.name)
        term_exprs: list[Expr] = []
        for term in self.terms:
            prod: Expr | None = None
            for factor in term:
                if not isinstance(factor, Expr):
                    raise TypeError("to_expr_program requires all factors to be Expr ASTs; use to_slp().")
                prod = factor if prod is None else Mul(prod, factor)
            assert prod is not None
            term_exprs.append(prod)
        acc = term_exprs[0]
        for te in term_exprs[1:]:
            acc = Add(acc, te)
        return ExprProgram(self.num_vars, acc, name=self.name)


# ---------------------------------------------------------------------------
# Exact Rational Evaluation
# ---------------------------------------------------------------------------


def eval_expr(expr: Expr, x: Sequence[Fraction | int]) -> Fraction:
    """Evaluate an ``Expr`` AST using exact rational arithmetic."""
    pts = _coerce_point(x)
    n = len(pts)

    def _rec(node: Expr) -> Fraction:
        if isinstance(node, Const):
            return node.value
        if isinstance(node, Var):
            if node.index >= n:
                raise IndexError(f"Variable index {node.index} out of range for input length {n}.")
            return pts[node.index]
        if isinstance(node, Add):
            return _rec(node.left) + _rec(node.right)
        if isinstance(node, Sub):
            return _rec(node.left) - _rec(node.right)
        if isinstance(node, Mul):
            return _rec(node.left) * _rec(node.right)
        raise TypeError(f"Unknown Expr node: {type(node).__name__}")

    return _rec(expr)


def eval_slp(slp: SLP, x: Sequence[Fraction | int]) -> Fraction:
    """Evaluate an ``SLP`` DAG in O(|SLP|) arithmetic operations using exact rational arithmetic."""
    pts = _coerce_point(x, slp.num_vars)
    vals: list[Fraction] = []
    for inst in slp.instructions:
        if isinstance(inst, SLPLoadConst):
            vals.append(inst.value)
        elif isinstance(inst, SLPLoadVar):
            vals.append(pts[inst.var_index])
        elif isinstance(inst, SLPAdd):
            vals.append(vals[inst.left] + vals[inst.right])
        elif isinstance(inst, SLPSub):
            vals.append(vals[inst.left] - vals[inst.right])
        elif isinstance(inst, SLPMul):
            vals.append(vals[inst.left] * vals[inst.right])
        else:
            raise TypeError(f"Unknown SLP instruction: {type(inst).__name__}")
    assert slp.output_index is not None
    return vals[slp.output_index]


def eval_block_program(prog: BlockSumOfProducts, x: Sequence[Fraction | int]) -> Fraction:
    """Evaluate a ``BlockSumOfProducts`` program using exact rational arithmetic."""
    pts = _coerce_point(x, prog.num_vars)
    total = Fraction(0)
    for term in prog.terms:
        prod = Fraction(1)
        for factor in term:
            val = eval_expr(factor, pts) if isinstance(factor, Expr) else eval_slp(factor, pts)
            prod *= val
            if prod == 0:
                break
        total += prod
    return total


Program = Union[ExprProgram, SLP, BlockSumOfProducts]


def eval_program(prog: Program, x: Sequence[Fraction | int]) -> Fraction:
    """Evaluate any supported program representation with exact rational semantics."""
    if isinstance(prog, ExprProgram):
        pts = _coerce_point(x, prog.num_vars)
        return eval_expr(prog.expr, pts)
    if isinstance(prog, SLP):
        return eval_slp(prog, x)
    if isinstance(prog, BlockSumOfProducts):
        return eval_block_program(prog, x)
    raise TypeError(f"Unsupported program type: {type(prog).__name__}")


# ---------------------------------------------------------------------------
# Exact Symbolic Polynomial Expansion (Small-Scale Baseline Oracle)
# ---------------------------------------------------------------------------


def _check_term_limit(poly: Poly, max_terms: int | None) -> None:
    if max_terms is not None and len(poly) > max_terms:
        raise OverflowError(f"Polynomial expansion exceeded max_terms={max_terms} (reached {len(poly)}).")


def poly_add(p: Poly, q: Poly, max_terms: int | None = None) -> Poly:
    res = dict(p)
    for exp, coeff in q.items():
        new_c = res.get(exp, Fraction(0)) + coeff
        if new_c == 0:
            res.pop(exp, None)
        else:
            res[exp] = new_c
    _check_term_limit(res, max_terms)
    return res


def poly_sub(p: Poly, q: Poly, max_terms: int | None = None) -> Poly:
    res = dict(p)
    for exp, coeff in q.items():
        new_c = res.get(exp, Fraction(0)) - coeff
        if new_c == 0:
            res.pop(exp, None)
        else:
            res[exp] = new_c
    _check_term_limit(res, max_terms)
    return res


def poly_mul(p: Poly, q: Poly, max_terms: int | None = None) -> Poly:
    if not p or not q:
        return {}
    res: Poly = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            exp = tuple(a + b for a, b in zip(e1, e2))
            new_c = res.get(exp, Fraction(0)) + c1 * c2
            if new_c == 0:
                res.pop(exp, None)
            else:
                res[exp] = new_c
            if max_terms is not None and len(res) > max_terms:
                raise OverflowError(
                    f"Polynomial multiplication exceeded max_terms={max_terms}."
                )
    return res


def poly_eval(poly: Poly, x: Sequence[Fraction | int]) -> Fraction:
    pts = _coerce_point(x)
    total = Fraction(0)
    for exp, coeff in poly.items():
        term = coeff
        for xi, ei in zip(pts, exp):
            if ei:
                term *= xi ** ei
        total += term
    return total


def poly_sparsity(poly: Poly) -> int:
    return len(poly)


def poly_max_var_degree(poly: Poly) -> int:
    if not poly:
        return 0
    return max(max(exp) for exp in poly)


def expand_poly(
    prog: Expr | ExprProgram | SLP | BlockSumOfProducts,
    num_vars: int | None = None,
    max_terms: int | None = None,
) -> Poly:
    """Symbolically expand a program into its canonical exact polynomial dictionary
    ``dict[tuple[int, ...], Fraction]`` (mapping exponent tuples to non-zero coefficients).
    """
    if isinstance(prog, ExprProgram):
        n = prog.num_vars if num_vars is None else num_vars
        if n < prog.num_vars:
            raise ValueError(f"num_vars={n} is smaller than program.num_vars={prog.num_vars}.")
        return expand_poly(prog.expr, num_vars=n, max_terms=max_terms)

    if isinstance(prog, Expr):
        used = expr_vars(prog)
        n = (max(used) + 1 if used else 1) if num_vars is None else num_vars
        if used and max(used) >= n:
            raise ValueError(f"Expression variable {max(used)} exceeds num_vars={n}.")
        zero_exp = (0,) * n

        def _rec(node: Expr) -> Poly:
            if isinstance(node, Const):
                return {} if node.value == 0 else {zero_exp: node.value}
            if isinstance(node, Var):
                exp = tuple(1 if i == node.index else 0 for i in range(n))
                return {exp: Fraction(1)}
            if isinstance(node, Add):
                return poly_add(_rec(node.left), _rec(node.right), max_terms=max_terms)
            if isinstance(node, Sub):
                return poly_sub(_rec(node.left), _rec(node.right), max_terms=max_terms)
            if isinstance(node, Mul):
                return poly_mul(_rec(node.left), _rec(node.right), max_terms=max_terms)
            raise TypeError(f"Unknown Expr node: {type(node).__name__}")

        return _rec(prog)

    if isinstance(prog, SLP):
        n = prog.num_vars if num_vars is None else num_vars
        if n < prog.num_vars:
            raise ValueError(f"num_vars={n} is smaller than slp.num_vars={prog.num_vars}.")
        zero_exp = (0,) * n
        polys: list[Poly] = []
        for inst in prog.instructions:
            if isinstance(inst, SLPLoadConst):
                polys.append({} if inst.value == 0 else {zero_exp: inst.value})
            elif isinstance(inst, SLPLoadVar):
                exp = tuple(1 if i == inst.var_index else 0 for i in range(n))
                polys.append({exp: Fraction(1)})
            elif isinstance(inst, SLPAdd):
                polys.append(poly_add(polys[inst.left], polys[inst.right], max_terms=max_terms))
            elif isinstance(inst, SLPSub):
                polys.append(poly_sub(polys[inst.left], polys[inst.right], max_terms=max_terms))
            elif isinstance(inst, SLPMul):
                polys.append(poly_mul(polys[inst.left], polys[inst.right], max_terms=max_terms))
            else:
                raise TypeError(f"Unknown SLP instruction: {type(inst).__name__}")
        assert prog.output_index is not None
        return polys[prog.output_index]

    if isinstance(prog, BlockSumOfProducts):
        n = prog.num_vars if num_vars is None else num_vars
        if n < prog.num_vars:
            raise ValueError(f"num_vars={n} is smaller than prog.num_vars={prog.num_vars}.")
        zero_exp = (0,) * n
        total: Poly = {}
        for term in prog.terms:
            prod: Poly = {zero_exp: Fraction(1)}
            for factor in term:
                fp = expand_poly(factor, num_vars=n, max_terms=max_terms)
                prod = poly_mul(prod, fp, max_terms=max_terms)
                if not prod:
                    break
            total = poly_add(total, prod, max_terms=max_terms)
        return total

    raise TypeError(f"Unsupported program type for expansion: {type(prog).__name__}")
