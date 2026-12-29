import Coelestis.Elasticity.KelvinPuncturedStressBalance

/-!
# EA-21 · A nonzero Fréchet stress component on the unit sphere

Take μ = 1, λ = ν = 0 and force components one. At the first positive
coordinate axis, the Fréchet stress contracted with the normal has first
component −1/(2π), as follows by identifying it with the Kelvin traction.
-/

set_option autoImplicit false
open Metric

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E₃)

example : (∑ j, kelvinFrechetStress 1 0 0 (fun _ => 1) e₀ 0 j * e₀ j) =
    -(1 / (2 * Real.pi)) := by
  let n : sphere (0 : E₃) 1 :=
    ⟨e₀, by simp [mem_sphere, dist_zero_right, EuclideanSpace.single, PiLp.norm_single]⟩
  have h := kelvin_frechet_stress_radial_trace 1 0 0 1 (fun _ => 1) one_pos n 0
  have hnorm : ∑ j, e₀ j ^ 2 = 1 := by
    norm_num [Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]
  have htraction := kelvin_sphere_traction_formula 1 0 0 1 (fun _ => 1) (fun j => e₀ j)
    one_pos (by norm_num) one_pos (by norm_num) hnorm 0
  simp only [one_smul] at h
  rw [h, htraction]
  norm_num [dotProduct, Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]
  field_simp [Real.pi_ne_zero]
  ring

end Coelestis.Elasticity
