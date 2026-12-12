import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Algebra.Kronecker
import VerifiedDifferentialTesting.Algebra.PrimeSeparation
import VerifiedDifferentialTesting.Algebra.Substitution
import VerifiedDifferentialTesting.Algebra.Vandermonde
import VerifiedDifferentialTesting.Algebra.LinearNullspace
import VerifiedDifferentialTesting.Semantics.Syntax
import VerifiedDifferentialTesting.Semantics.Evaluation
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics
import VerifiedDifferentialTesting.Semantics.Equivalence
import VerifiedDifferentialTesting.HittingSet.Univariate
import VerifiedDifferentialTesting.HittingSet.Multivariate
import VerifiedDifferentialTesting.HittingSet.Completeness
import VerifiedDifferentialTesting.HittingSet.UpperBound
import VerifiedDifferentialTesting.HittingSet.EncodingComplexity
import VerifiedDifferentialTesting.HittingSet.LowerBound
import VerifiedDifferentialTesting.Verification.StaticAnalysis
import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.Verification.Certificate
import VerifiedDifferentialTesting.Verification.Correctness
import VerifiedDifferentialTesting.OpenProblems.ProductStructure
import VerifiedDifferentialTesting.OpenProblems.Cancellation
import VerifiedDifferentialTesting.OpenProblems.StructuredHittingSet
import VerifiedDifferentialTesting.MainTheorem

/-!
# Verified Differential Testing via Polynomial Identity Testing (PIT)

Zero-dependency Lean 4.36.0 formalization covering the complete research roadmap
(P0–P5, Tasks T01–T20):
- M1 (`Semantics/*`, `Algebra/Sparsity.lean`): AST & SLP semantics, polynomial reduction, difference bounds (T01–T03)
- M2 (`Algebra/{Kronecker,PrimeSeparation,Substitution,Vandermonde}.lean`, `HittingSet/{Univariate,Multivariate,Completeness}.lean`): Kronecker encoding, prime separation, substitution, Vandermonde & Descartes PIT, Root Theorem P0 (T04–T10)
- M3 (`HittingSet/{UpperBound,EncodingComplexity,LowerBound}.lean`, `Algebra/LinearNullspace.lean`): cardinality, bit-length, cost model, and linear-algebraic lower bound (T11, T11B, T12)
- M4–M5 (`Verification/{StaticAnalysis,DifferentialTesting,Certificate,Correctness}.lean`): static analysis, computable hitting-set generator, unbounded & budgeted verifiers, independent certificate checkers (T13–T16)
- M6–M7 (`OpenProblems/{ProductStructure,Cancellation,StructuredHittingSet}.lean`): simultaneous product hitting sets, additive cancellation & inductive Hamming-ball elimination, structured hitting sets for variable-partitioned depth-4 circuits (T17–T20)
-/
