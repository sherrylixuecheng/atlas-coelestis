import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Spherical force balance of the Kelvin kernel (EA-39, partial result toward EA-21)

For the three-dimensional Kelvin point-force displacement, the radially
contracted gradient, the transposed gradient and the divergence are supplied
by differentiating the kernel away from the origin. The stress resultant is
then calculated from the Lamé law and the spherical second moment. Spherical
averages are given as a normalized linear functional so that the area
factor 4πr² is explicit. The off-origin Navier equation and distributional
interpretation of the point force are outside the scope of this result.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Flux of the Kelvin stress through a sphere enclosing the point force,
given the radial contractions of the displacement derivatives and the
normalized spherical second moment. -/
theorem kelvin_spherical_resultant
    {mu lam nu r : ℝ} (hmu : 0 < mu) (hnu : nu < 1 / 2) (hr : 0 < r)
    (hlam : (1 - 2 * nu) * lam = 2 * mu * nu)
    (F : Fin 3 → ℝ) (average : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    (hAverageOne : average (fun _ => 1) = 1)
    (hAverageMoment : ∀ i, average (fun n => (n ⬝ᵥ F) * n i) = F i / 3)
    (normalGrad transposeGrad : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (divU : (Fin 3 → ℝ) → ℝ)
    (hNormalGrad : ∀ n i, normalGrad n i =
      (-((3 - 4 * nu) * F i) - (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * mu * (1 - nu) * r ^ 2))
    (hTransposeGrad : ∀ n i, transposeGrad n i =
      (F i - (5 - 4 * nu) * (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * mu * (1 - nu) * r ^ 2))
    (hDivU : ∀ n, divU n =
      ((4 * nu - 2) * (n ⬝ᵥ F)) / (16 * Real.pi * mu * (1 - nu) * r ^ 2)) :
    ∀ i, (4 * Real.pi * r ^ 2) *
      average (fun n => lam * divU n * n i + mu * (normalGrad n i + transposeGrad n i)) =
      -F i := by
  intro i
  let den := 16 * Real.pi * mu * (1 - nu) * r ^ 2
  have hd : 0 < den := by
    dsimp [den]
    have : 0 < 1 - nu := by linarith
    positivity
  have hcontract : lam * (4 * nu - 2) = -4 * mu * nu := by
    linear_combination -2 * hlam
  have hform :
      (fun n => lam * divU n * n i + mu * (normalGrad n i + transposeGrad n i)) =
      ((mu * (4 * nu - 2) * F i / den) • (fun _ => 1)) +
      ((-6 * mu / den) • (fun n => (n ⬝ᵥ F) * n i)) := by
    ext n
    rw [hNormalGrad, hTransposeGrad, hDivU]
    change _ = (mu * (4 * nu - 2) * F i / den) * 1 +
      (-6 * mu / den) * ((n ⬝ᵥ F) * n i)
    change (lam * ((4 * nu - 2) * (n ⬝ᵥ F) / den) * n i + mu * ((-((3 - 4 * nu) * F i) - (n ⬝ᵥ F) * n i) / den + (F i - (5 - 4 * nu) * (n ⬝ᵥ F) * n i) / den)) = _
    field_simp
    linear_combination ((n ⬝ᵥ F) * n i) * hcontract
  rw [hform, map_add, LinearMap.map_smul, LinearMap.map_smul, hAverageOne, hAverageMoment]
  simp only [smul_eq_mul]
  simp only [den]
  have hν : 1 - nu ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hmu.ne', hr.ne', hν]; ring

end Coelestis.Elasticity
