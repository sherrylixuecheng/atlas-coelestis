import Coelestis.Elasticity.KelvinSharpAnnulus

/-!
# EA-21 · Boundary difference for Kelvin stress

For μ = 1, λ = ν = 0 and a unit first force component, the squared-radius
test gives annular stress work −3 between radii 1 and 2. A Cartesian
coordinate test also exercises the arbitrary-gradient interface.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

private lemma quadratic_flux (r : ℝ) (hr : 0 < r) :
    kelvinWeightedSurfaceFlux 1 0 0 r (fun _ => 1) (fun x : E₃ => ‖x‖ ^ 2) 0 = -(r ^ 2) := by
  have h := kelvin_surface_traction_resultant 1 0 0 r (fun _ => 1)
    one_pos (by norm_num) hr (by norm_num) 0
  rw [← integral_const_mul] at h
  unfold kelvinWeightedSurfaceFlux
  have hnorm (n : sphere (0 : E₃) 1) : ‖r • n.val‖ = r := by
    have hn : ‖n.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using n.property
    rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  simp_rw [hnorm, integral_mul_const, h]
  ring

example :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo (1 : ℝ) 2,
      ∑ j, kelvinFrechetStress 1 0 0 (fun _ => 1) x 0 j *
        fderiv ℝ (fun y : E₃ => ‖y‖ ^ 2) x (e₃ j)) = -3 := by
  rw [(kelvin_frechet_stress_sharp_annulus 1 0 0 1 2 (fun _ => 1)
    one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun y : E₃ => ‖y‖ ^ 2) (contDiff_norm_sq ℝ) 0).2]
  rw [quadratic_flux 2 (by norm_num), quadratic_flux 1 one_pos]
  norm_num

example :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo (1 : ℝ) 2,
      ∑ j, kelvinFrechetStress 1 0 0 (fun _ => 1) x 0 j *
        fderiv ℝ (fun y : E₃ => y 0) x (e₃ j)) =
      kelvinWeightedSurfaceFlux 1 0 0 2 (fun _ => 1) (fun y : E₃ => y 0) 0 -
        kelvinWeightedSurfaceFlux 1 0 0 1 (fun _ => 1) (fun y : E₃ => y 0) 0 :=
  (kelvin_frechet_stress_sharp_annulus 1 0 0 1 2 (fun _ => 1)
    one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun y : E₃ => y 0) (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 0).contDiff 0).2

end Coelestis.Elasticity
