import CoelestisStatements.Elasticity.KelvinExactTraction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# EA-21 · Euclidean surface moments and the Kelvin resultant

Use Mathlib's polar surface measure on the Euclidean unit sphere. Its
mass is 4π by the volume of the ball. Sign flips eliminate the cross
moments and coordinate permutations equate the diagonal moments.
This gives the Kelvin traction resultant for the actual angular
measure at every radius. Punctured-domain integration by parts
remains to be proved.
-/

set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

private noncomputable def kelvinSphereMap (e : E₃ ≃ₗᵢ[ℝ] E₃) : S₂ ≃ᵐ S₂ where
  toFun n := ⟨e n.val, by simpa [mem_sphere, dist_zero_right] using n.property⟩
  invFun n := ⟨e.symm n.val, by simpa [mem_sphere, dist_zero_right] using n.property⟩
  left_inv n := Subtype.ext (e.symm_apply_apply n.val)
  right_inv n := Subtype.ext (e.apply_symm_apply n.val)
  measurable_toFun := (e.continuous.measurable.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (e.symm.continuous.measurable.comp measurable_subtypeVal).subtype_mk

private theorem kelvin_sphere_preserving (e : E₃ ≃ₗᵢ[ℝ] E₃) :
    MeasurePreserving (kelvinSphereMap e) ω₂ ω₂ := by
  sorry

theorem kelvin_surface_area : (∫ _ : S₂, (1 : ℝ) ∂ω₂) = 4 * Real.pi := by
  sorry

theorem kelvin_surface_second_moment (i j : Fin 3) :
    (∫ n : S₂, n.val i * n.val j ∂ω₂) = if i = j then 4 * Real.pi / 3 else 0 := by
  sorry

theorem kelvin_surface_force_moment (F : Fin 3 → ℝ) (i : Fin 3) :
    (∫ n : S₂, ((fun j => n.val j) ⬝ᵥ F) * n.val i ∂ω₂) = (4 * Real.pi / 3) * F i := by
  sorry

theorem kelvin_surface_traction_resultant (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) :
    r^2 * (∫ n : S₂, kelvinSphereTraction μ lam ν r F (fun j => n.val j) i ∂ω₂) =
      -F i := by
  sorry

end Coelestis.Elasticity
