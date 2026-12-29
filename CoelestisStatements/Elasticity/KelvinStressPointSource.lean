import CoelestisStatements.Elasticity.KelvinAnnularTraction
import CoelestisStatements.Elasticity.KelvinPuncturedStressBalance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-21 · Point source of the actual Kelvin Lamé stress

The Fréchet-defined Kelvin stress in three-dimensional Euclidean space is
bounded by a constant times r⁻² off the pole. Against an arbitrary compactly
supported C¹ scalar test, its row paired with the test gradient is integrable
and has integral Fᵢ φ(0). Thus the weak divergence of the classical stress
is −Fᵢ δ₀, including tests supported through the origin.

The proof applies the punctured weak balance after multiplying the test
by an inner radial cutoff. Its derivative is a nonnegative shrinking shell
of unit mass. Annular polar integration and the weighted traction limit give
the shell contribution −Fᵢ φ(0), while the inverse-square bound permits
dominated convergence in the bulk. Identifying each first weak derivative
of the displacement separately with a classical derivative is outside this
statement.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

/-- Every component of the classical Kelvin stress has at most an inverse-square pole. -/
theorem kelvin_frechet_stress_inverse_square_bound (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E₃, x ≠ 0 →
      |kelvinFrechetStress μ lam ν F x i j| ≤ C * (‖x‖ ^ 2)⁻¹ := by
  sorry

/-- Pairing the actual Kelvin stress row against the gradient of a compactly
supported C¹ test gives the positive force applied to the test at the pole. -/
theorem kelvin_frechet_stress_point_source (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) (i : Fin 3) :
    Integrable (fun x : E₃ => ∑ j, kelvinFrechetStress μ lam ν F x i j *
      fderiv ℝ φ x (e₃ j)) ∧
      (∫ x : E₃, ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) =
        F i * φ 0 := by
  sorry

end Coelestis.Elasticity
