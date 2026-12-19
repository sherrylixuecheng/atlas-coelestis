import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Pulay DIIS for a finite residual history (MF-19)

A finite nonempty history of residuals lives in a real inner-product space. DIIS minimizes
the squared norm of their affine combination. The Gram matrix is positive on nonzero
zero-sum coefficient directions under affine independence. The bordered linear system
then has trivial kernel, and orthogonality gives the exact increase away from its solution.
The statements concern a single history and make no assertion about SCF convergence.
-/

open scoped BigOperators Matrix InnerProductSpace

namespace Coelestis.MeanField

set_option autoImplicit false

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual for a given set of mixing coefficients. -/
noncomputable def diisMix (residual : ι → E) (coeff : ι → ℝ) : E :=
  ∑ i, coeff i • residual i

/-- Gram matrix of the residual history. -/
noncomputable def diisGram (residual : ι → E) : Matrix ι ι ℝ :=
  fun i j => ⟪residual i, residual j⟫_ℝ

/-- The bordered system in the convention `Bc = λ 1`, `∑ c = 1`. -/
def IsDIISSolution (residual : ι → E) (solution : (ι → ℝ) × ℝ) : Prop :=
  (diisGram residual).mulVec solution.1 = (fun _ => solution.2) ∧ ∑ i, solution.1 i = 1

/-- The Gram quadratic form is strictly positive on nonzero feasible directions. -/
theorem diis_gram_pos (residual : ι → E) (hIndependent : AffineIndependent ℝ residual)
    (direction : ι → ℝ) (hSum : ∑ i, direction i = 0) (hDirection : direction ≠ 0) :
    0 < ∑ i, direction i * (diisGram residual).mulVec direction i := by
  sorry

/-- Affine independence gives a unique pair of mixing coefficients and multiplier. -/
theorem diis_existsUnique_solution [Nonempty ι] (residual : ι → E)
    (hIndependent : AffineIndependent ℝ residual) :
    ∃! solution, IsDIISSolution residual solution := by
  sorry

/-- Orthogonality gives the exact excess squared residual norm for any affine trial. -/
theorem diis_objective_difference (residual : ι → E) (solution : (ι → ℝ) × ℝ)
    (hSolution : IsDIISSolution residual solution) (trial : ι → ℝ)
    (hTrial : ∑ i, trial i = 1) :
    ‖diisMix residual trial‖ ^ 2 =
      ‖diisMix residual solution.1‖ ^ 2 + ‖diisMix residual (trial - solution.1)‖ ^ 2 := by
  sorry

/-- Every other affine coefficient vector has a strictly larger squared residual norm. -/
theorem diis_strict_minimum (residual : ι → E) (hIndependent : AffineIndependent ℝ residual)
    (solution : (ι → ℝ) × ℝ) (hSolution : IsDIISSolution residual solution)
    (trial : ι → ℝ) (hTrial : ∑ i, trial i = 1) (hDifferent : trial ≠ solution.1) :
    ‖diisMix residual solution.1‖ ^ 2 < ‖diisMix residual trial‖ ^ 2 := by
  sorry

end Coelestis.MeanField
