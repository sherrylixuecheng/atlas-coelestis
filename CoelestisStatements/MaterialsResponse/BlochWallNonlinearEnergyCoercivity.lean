import CoelestisStatements.MaterialsResponse.BlochWallCoercivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# MR-22 · Nonlinear excess energy of a small compact Bloch-wall perturbation

For the actual translated one-dimensional Bloch wall with positive exchange
and anisotropy roots, consider a compact C¹ angle perturbation orthogonal
to the translation tangent. If its absolute amplitude is bounded by
δ < 2, the original exchange–anisotropy energy excess controls its squared
L² mass with coefficient κ²(1 − δ/2)². The energy excess is the exact
nonlinear Bogomolny defect. The estimate compares that defect with the
proved compact linear gap using the sine Taylor remainder.
-/

set_option autoImplicit false
open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.MaterialsResponse

/-- Small compact perturbations orthogonal to translation have coercive actual energy excess. -/
theorem blochWall_nonlinear_energy_coercivity (η w : ℝ → ℝ) (α κ c δ : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hAmplitude : ∀ x, |η x| ≤ δ) :
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    let ψ := fun x => θ x + η x
    let E (φ φ' : ℝ → ℝ) := fun x => α ^ 2 * φ' x ^ 2 + κ ^ 2 * Real.sin (φ x) ^ 2
    let Δ := fun x => E ψ (fun y => deriv θ y + w y) x - E θ (deriv θ) x
    let N := fun x => α * w x - κ * (Real.sin (ψ x) - Real.sin (θ x))
    (∫ x, η x * deriv θ x = 0) →
      (∫ x, Δ x) = (∫ x, N x ^ 2) ∧
      Tendsto (fun R : ℝ => ∫ x in -R..R, E ψ (fun y => deriv θ y + w y) x)
        atTop (𝓝 (4 * α * κ + ∫ x, Δ x)) ∧
      κ ^ 2 * (1 - δ / 2) ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, Δ x := by
  sorry

end Coelestis.MaterialsResponse
