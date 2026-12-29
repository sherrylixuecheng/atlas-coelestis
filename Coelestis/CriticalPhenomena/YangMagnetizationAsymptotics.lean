import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Coelestis.CriticalPhenomena.KramersWannier
import Coelestis.CriticalPhenomena.YangMagnetization

/-!
# CP-06 · Critical and low-temperature asymptotics of Yang's magnetization

Write K = β J and use the closed ordered-phase magnetization formula
(1 − sinh(2K)⁻⁴)^{1/8}. The base of the eighth root vanishes linearly
at K_c with derivative 8√2. At low temperature the inverse fourth power
is asymptotic to 16 exp(−8K), and the derivative of the eighth root at
one gives a deficit asymptotic to 2 exp(−8K).

The closed formula is the starting point of this module. Identification
with the magnetization of the physical infinite-volume plus phase
uses separate correlation, determinant and clustering results.
Source: Yang (1952), DOI 10.1103/PhysRev.85.808.
Catalogue id: CP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter
open scoped Topology

/-- Yang's ordered-phase closed magnetization as a function of K = β J. -/
noncomputable def yangOrderedMagnetization (K : ℝ) : ℝ :=
  (1 - (Real.sinh (2 * K))⁻¹ ^ 4) ^ (1 / 8 : ℝ)

/-- The ordered-side critical magnetization has exponent 1/8 and an exact amplitude. -/
theorem yang_magnetization_critical_amplitude :
    Tendsto (fun t : ℝ => yangOrderedMagnetization (criticalCoupling + t) / t ^ (1 / 8 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((8 * Real.sqrt 2) ^ (1 / 8 : ℝ))) := by
  let Kc := criticalCoupling
  let F : ℝ → ℝ := fun K => 1 - (Real.sinh (2 * K))⁻¹ ^ 4
  have hS0 : Real.sinh (2 * Kc) = 1 := sinh_two_mul_criticalCoupling
  have hCosh : Real.cosh (2 * Kc) = Real.sqrt 2 := by
    have hsquare := Real.cosh_sq (2 * Kc)
    rw [hS0] at hsquare
    symm
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (Real.cosh_pos _).le).2 (by linarith)
  have hS : HasDerivAt (fun K : ℝ => Real.sinh (2 * K)) (2 * Real.sqrt 2) Kc := by
    apply ((Real.hasDerivAt_sinh (2 * Kc)).comp Kc
      ((hasDerivAt_id' Kc).const_mul 2)).congr_deriv
    rw [hCosh]
    ring
  have hDeriv : HasDerivAt F (8 * Real.sqrt 2) Kc := by
    have hInv := hS.inv (by rw [hS0]; norm_num)
    apply ((hInv.pow 4).const_sub 1).congr_deriv
    change -(4 * ((Real.sinh (2 * Kc))⁻¹) ^ (4 - 1 : ℕ) *
      (-(2 * Real.sqrt 2) / Real.sinh (2 * Kc) ^ 2)) = 8 * Real.sqrt 2
    rw [hS0]
    norm_num <;> ring
  have hZero : F Kc = 0 := by simp [F, hS0]
  have hSlope : Tendsto (fun t : ℝ => F (Kc + t) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (8 * Real.sqrt 2)) := by
    simpa only [hZero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hDeriv.tendsto_slope_zero_right
  have hPos : 0 < 8 * Real.sqrt 2 := by positivity
  have hRoot := ((Real.continuousAt_rpow_const (8 * Real.sqrt 2) (1 / 8) (Or.inl hPos.ne')).tendsto).comp hSlope
  apply hRoot.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hs : 1 < Real.sinh (2 * (Kc + t)) := by
    rw [← hS0, Real.sinh_lt_sinh]
    linarith
  have hBase : 0 ≤ F (Kc + t) := by
    dsimp [F]
    have hi := inv_lt_one_of_one_lt₀ hs
    have hi0 := inv_nonneg.mpr (zero_lt_one.trans hs).le
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hi0 hi.le 4)
  change (F (Kc + t) / t) ^ (1 / 8 : ℝ) =
    (F (Kc + t)) ^ (1 / 8 : ℝ) / t ^ (1 / 8 : ℝ)
  exact Real.div_rpow hBase ht.le (1 / 8)

/-- The leading low-temperature magnetization deficit is 2 exp(−8K). -/
theorem yang_magnetization_low_temperature :
    Tendsto (fun K : ℝ => Real.exp (8 * K) * (1 - yangOrderedMagnetization K))
      atTop (𝓝 2) := by
  let a : ℝ → ℝ := fun K => (1 - Real.exp (-4 * K)) / 2
  let u : ℝ → ℝ := fun K => (Real.sinh (2 * K))⁻¹ ^ 4
  have hExpNeg (c : ℝ) (hc : 0 < c) :
      Tendsto (fun K : ℝ => Real.exp (-c * K)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).2 tendsto_id)
  have ha : Tendsto a atTop (𝓝 (1 / 2)) := by
    simpa only [a, sub_zero] using ((hExpNeg 4 (by norm_num)).const_sub 1).div_const 2
  have hScaled : Tendsto (fun K : ℝ => (a K)⁻¹ ^ 4) atTop (𝓝 16) := by
    have h := (ha.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).pow 4
    have hNorm : ((1 / 2 : ℝ)⁻¹) ^ 4 = 16 := by norm_num
    simpa only [hNorm] using h
  have hAeq (K : ℝ) : a K = Real.exp (-2 * K) * Real.sinh (2 * K) := by
    have hOne : Real.exp (-2 * K) * Real.exp (2 * K) = 1 := by
      rw [← Real.exp_add, show -2 * K + 2 * K = 0 by ring, Real.exp_zero]
    have hSq : Real.exp (-2 * K) * Real.exp (-(2 * K)) = Real.exp (-4 * K) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [a]
    rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, hOne, hSq]
  have hExp8 (K : ℝ) : (Real.exp (-2 * K))⁻¹ ^ 4 = Real.exp (8 * K) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hEq (K : ℝ) : (a K)⁻¹ ^ 4 = Real.exp (8 * K) * u K := by
    rw [hAeq, mul_inv, mul_pow, hExp8] <;> rfl
  have huEq (K : ℝ) : u K = Real.exp (-8 * K) * (a K)⁻¹ ^ 4 := by
    have hProd : Real.exp (-8 * K) * Real.exp (8 * K) = 1 := by
      rw [← Real.exp_add, show -8 * K + 8 * K = 0 by ring, Real.exp_zero]
    rw [hEq, ← mul_assoc, hProd, one_mul]
  have hu : Tendsto u atTop (𝓝 0) := by
    exact (by simpa only [zero_mul] using (hExpNeg 8 (by norm_num)).mul hScaled :
      Tendsto (fun K => Real.exp (-8 * K) * (a K)⁻¹ ^ 4) atTop (𝓝 0)).congr
        (fun K => (huEq K).symm)
  have hupos : ∀ᶠ K : ℝ in atTop, 0 < u K := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have hS : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.2 (by positivity)
    exact pow_pos (inv_pos.mpr hS) 4
  have huRight : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu hupos
  let G : ℝ → ℝ := fun t => 1 - (1 - t) ^ (1 / 8 : ℝ)
  have hLin : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id' 0).const_sub 1
  have hDeriv : HasDerivAt G (1 / 8) 0 := by
    have h := (hLin.rpow_const (p := (1 / 8 : ℝ)) (Or.inl (by norm_num))).const_sub 1
    exact h.congr_deriv (by norm_num)
  have hSlope : Tendsto (fun t : ℝ => G t / t) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 8)) := by
    have hZero : G 0 = 0 := by simp [G]
    simpa only [zero_add, hZero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hDeriv.tendsto_slope_zero_right
  have hResult := hScaled.mul (hSlope.comp huRight)
  have hLimit : (16 : ℝ) * (1 / 8) = 2 := by norm_num
  rw [hLimit] at hResult
  apply hResult.congr'
  filter_upwards [hupos] with K hK
  change (a K)⁻¹ ^ 4 * (G (u K) / u K) = Real.exp (8 * K) * G (u K)
  rw [hEq]
  field_simp [hK.ne'] <;> ring

end Coelestis.CriticalPhenomena
