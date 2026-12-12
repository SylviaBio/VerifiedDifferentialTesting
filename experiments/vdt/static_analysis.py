"""Sound conservative static analysis for degree and sparsity bounds (P4.1 & P5)."""

from __future__ import annotations

from typing import NamedTuple

from .programs import (
    Add,
    BlockSumOfProducts,
    Const,
    Expr,
    ExprProgram,
    Mul,
    SLP,
    SLPAdd,
    SLPLoadConst,
    SLPLoadVar,
    SLPMul,
    SLPSub,
    Sub,
    Var,
)


class BlockBounds(NamedTuple):
    """Conservative structural bounds for a P5 ``BlockSumOfProducts`` program."""

    k: int
    m: int
    d: int
    s: int
    max_block_vars: int


def _infer_expr_bounds(expr: Expr) -> tuple[int, int]:
    """Exact P4.1 rules on an ``Expr`` AST:

    - Const c : (0, 1)
    - Var x_i : (1, 1)
    - A + B   : (max(d_A, d_B), s_A + s_B)
    - A - B   : (max(d_A, d_B), s_A + s_B)
    - A * B   : (d_A + d_B, s_A * s_B)
    """
    if isinstance(expr, Const):
        return (0, 1)
    if isinstance(expr, Var):
        return (1, 1)
    if isinstance(expr, (Add, Sub)):
        d1, s1 = _infer_expr_bounds(expr.left)
        d2, s2 = _infer_expr_bounds(expr.right)
        return (max(d1, d2), s1 + s2)
    if isinstance(expr, Mul):
        d1, s1 = _infer_expr_bounds(expr.left)
        d2, s2 = _infer_expr_bounds(expr.right)
        return (d1 + d2, s1 * s2)
    raise TypeError(f"Unsupported Expr node: {type(expr).__name__}")


def _infer_slp_bounds(slp: SLP) -> tuple[int, int]:
    """Exact P4.1 rules evaluated bottom-up over an acyclic DAG/SLP in O(|SLP|) steps."""
    bounds: list[tuple[int, int]] = []
    for inst in slp.instructions:
        if isinstance(inst, SLPLoadConst):
            bounds.append((0, 1))
        elif isinstance(inst, SLPLoadVar):
            bounds.append((1, 1))
        elif isinstance(inst, (SLPAdd, SLPSub)):
            d1, s1 = bounds[inst.left]
            d2, s2 = bounds[inst.right]
            bounds.append((max(d1, d2), s1 + s2))
        elif isinstance(inst, SLPMul):
            d1, s1 = bounds[inst.left]
            d2, s2 = bounds[inst.right]
            bounds.append((d1 + d2, s1 * s2))
        else:
            raise TypeError(f"Unsupported SLP instruction: {type(inst).__name__}")
    assert slp.output_index is not None
    return bounds[slp.output_index]


def infer_bounds(prog: Expr | ExprProgram | SLP | BlockSumOfProducts) -> tuple[int, int]:
    """Infer conservative ``(degree_bound, sparsity_bound)`` guaranteeing ``prog in C_{n, d, s}``.

    Never underestimates true per-variable degree or true polynomial sparsity.
    """
    if isinstance(prog, Expr):
        return _infer_expr_bounds(prog)
    if isinstance(prog, ExprProgram):
        return _infer_expr_bounds(prog.expr)
    if isinstance(prog, SLP):
        return _infer_slp_bounds(prog)
    if isinstance(prog, BlockSumOfProducts):
        if not prog.terms:
            return (0, 1)
        total_d = 0
        total_s = 0
        for term in prog.terms:
            prod_d = 0
            prod_s = 1
            for factor in term:
                fd, fs = infer_bounds(factor)
                prod_d += fd
                prod_s *= fs
            total_d = max(total_d, prod_d)
            total_s += prod_s
        return (total_d, max(total_s, 1))
    raise TypeError(f"Unsupported program type for infer_bounds: {type(prog).__name__}")


def infer_block_bounds(prog: BlockSumOfProducts) -> BlockBounds:
    """Infer conservative P5 structural bounds ``(k, m, d, s, max_block_vars)``."""
    if not isinstance(prog, BlockSumOfProducts):
        raise TypeError(f"Expected BlockSumOfProducts, got {type(prog).__name__}.")
    k = len(prog.terms)
    m = len(prog.blocks)
    max_block_vars = max(len(b) for b in prog.blocks)
    d = 0
    s = 1
    for term in prog.terms:
        for factor in term:
            fd, fs = infer_bounds(factor)
            if fd > d:
                d = fd
            if fs > s:
                s = fs
    return BlockBounds(k=k, m=m, d=d, s=s, max_block_vars=max_block_vars)
