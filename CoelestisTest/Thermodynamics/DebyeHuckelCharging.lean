import Coelestis.Thermodynamics.DebyeHuckelCharging

open Coelestis.Thermodynamics

open Filter Topology Coelestis.Plasma

example : Tendsto (fun r => debyeYukawaPotential (4 * Real.pi) 1 2 r -
    (4 * Real.pi / 1) / (4 * Real.pi * r)) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have h := debye_regular_potential (4 * Real.pi) 1 2
  simpa [Real.pi_ne_zero] using h

open Stoodfast.Chemistry.Electrolyte MeasureTheory

example : ((∫ q in (0 : ℝ)..1, -(q / (1 * 1) / (4 * Real.pi)) /
    debyeLength 1 1 1 1 1 1 (1 / 2)) / (1 * 1)) = -1 / (8 * Real.pi) := by
  have h := debye_huckel_ln_activity_of_charging
    (eps0 := 1) (epsR := 1) (kB := 1) (T := 1) (NA := 1) (e := 1) (I := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1
    (fun q => -(q / (1 * 1) / (4 * Real.pi)) / debyeLength 1 1 1 1 1 1 (1 / 2))
    (fun q => debye_regular_potential q _ _)
  have hκ : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h]
  simp only [one_pow, mul_one, div_one, one_mul, mul_assoc, hκ, neg_div]
