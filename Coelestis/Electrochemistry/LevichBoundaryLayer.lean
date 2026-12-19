import Stoodfast.Chemistry.Levich
import Stoodfast.Physics.Kinetics.ForwardUniqueness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EC-26 · Levich concentration and wall gradient from convective diffusion

On the positive half-line the constant-diffusivity steady equation
`D C'' = −a z² C'` takes the prescribed near-wall quadratic velocity
`−a z²`. With `b = a/(3D)`, an integrating factor fixes `C'`, and a
primitive then fixes `C`. The bulk concentration fixes the wall gradient via
the half-line integral evaluated upstream. The von Kármán flow field and
higher-order boundary-layer corrections are outside this derivation.
-/
namespace Coelestis.Electrochemistry

open Real Filter MeasureTheory Set
open scoped Topology

/-- The concentration profile from the steady equation with `b=a/(3D)`. -/
theorem levich_profile_from_equation (b : ℝ) {C G : ℝ → ℝ}
    (hC : ∀ z, 0 ≤ z → HasDerivAt C (G z) z)
    (hG : ∀ z, 0 ≤ z → HasDerivAt G (-(3 * b) * z ^ 2 * G z) z) :
    ∀ z, 0 ≤ z →
      G z = G 0 * exp (-b * z ^ 3) ∧
      C z = C 0 + G 0 * ∫ t in (0 : ℝ)..z, exp (-b * t ^ 3) := by
  let primitive : ℝ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..z, exp (-b * t ^ 3)
  have hK : ∀ z, 0 ≤ z → HasDerivAt (fun t ↦ exp (b * t ^ 3) * G t) 0 z := by
    intro z hz
    have he : HasDerivAt (fun t : ℝ ↦ exp (b * t ^ 3))
        (exp (b * z ^ 3) * (b * (3 * z ^ 2))) z := by
      simpa using ((hasDerivAt_pow 3 z).const_mul b).exp
    convert he.mul (hG z hz) using 1
    · ring
  have hGradient (z : ℝ) (hz : 0 ≤ z) : G z = G 0 * exp (-b * z ^ 3) := by
    have hConst := Stoodfast.Physics.Kinetics.eq_of_hasDerivAt_zero_Ici hK z hz
    change exp (b * z ^ 3) * G z = exp (b * 0 ^ 3) * G 0 at hConst
    simp at hConst
    rw [neg_mul, exp_neg]
    exact (eq_mul_inv_iff_mul_eq₀ (exp_pos (b * z ^ 3)).ne').2
      (by simpa only [mul_comm] using hConst)
  have hPrimitive (z : ℝ) : HasDerivAt primitive (exp (-b * z ^ 3)) z := by
    have hc : Continuous (fun t : ℝ ↦ exp (-b * t ^ 3)) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have hZero : ∀ z, 0 ≤ z → HasDerivAt (fun t ↦ C t - G 0 * primitive t) 0 z := by
    intro z hz
    convert (hC z hz).sub ((hPrimitive z).const_mul (G 0)) using 1
    · rw [hGradient z hz, sub_self]
  intro z hz
  refine ⟨hGradient z hz, ?_⟩
  have hConst := Stoodfast.Physics.Kinetics.eq_of_hasDerivAt_zero_Ici hZero z hz
  simp only [primitive, intervalIntegral.integral_same, mul_zero, sub_zero] at hConst
  linarith only [hConst]

/-- The bulk-to-wall concentration difference normalizes the wall gradient. -/
theorem levich_wall_gradient {b Cbulk : ℝ} (hb : 0 < b) {C G : ℝ → ℝ}
    (hC : ∀ z, 0 ≤ z → HasDerivAt C (G z) z)
    (hG : ∀ z, 0 ≤ z → HasDerivAt G (-(3 * b) * z ^ 2 * G z) z)
    (hBulk : Tendsto C atTop (𝓝 Cbulk)) :
    G 0 = (Cbulk - C 0) / (∫ t in Ioi (0 : ℝ), exp (-b * t ^ 3)) := by
  have hInt : IntegrableOn (fun t : ℝ ↦ exp (-b * t ^ 3)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3)
      (by norm_num) (by norm_num) hb
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    simp
  have hNorm := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  have hLim := (hNorm.const_mul (G 0)).const_add (C 0)
  have hCLim : Tendsto C atTop
      (𝓝 (C 0 + G 0 * ∫ t in Ioi (0 : ℝ), exp (-b * t ^ 3))) := by
    apply hLim.congr'
    filter_upwards [eventually_ge_atTop 0] with z hz
    exact (levich_profile_from_equation b hC hG z hz).2.symm
  have hPos : 0 < ∫ t in Ioi (0 : ℝ), exp (-b * t ^ 3) := by
    rw [Stoodfast.Chemistry.Levich.levich_integral hb]
    exact mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos (by norm_num))
  apply (eq_div_iff hPos.ne').2
  linarith only [tendsto_nhds_unique hBulk hCLim]

end Coelestis.Electrochemistry
