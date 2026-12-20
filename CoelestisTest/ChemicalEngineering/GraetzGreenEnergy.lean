import Coelestis.ChemicalEngineering.GraetzGreenEnergy

set_option autoImplicit false

open Coelestis.ChemicalEngineering

-- Unit inlet data give a nonzero continuous source and positive Green pairing.
example : 0 < ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzRadialGreen (fun _ => 1) r := by
  simpa using graetz_radial_green_energy_pos (fun _ => 1) continuous_const
    ⟨1 / 2, by norm_num, one_ne_zero⟩

-- Independently evaluate the accumulated unit source at the wall.
example : graetzRadialAccumulation (fun _ => 1) 1 = 1 / 4 := by
  unfold graetzRadialAccumulation
  simp only [mul_one]
  have hDeriv (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 4)
      (graetzRadialWeight r) r := by
    apply ((((hasDerivAt_id r).pow 2).div_const 2).sub
      (((hasDerivAt_id r).pow 4).div_const 4)).congr_deriv
    unfold graetzRadialWeight
    simp only [id_eq]
    ring
  have hWeight : Continuous graetzRadialWeight := by
    unfold graetzRadialWeight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDeriv r)
    (hWeight.intervalIntegrable 0 1)]
  norm_num
