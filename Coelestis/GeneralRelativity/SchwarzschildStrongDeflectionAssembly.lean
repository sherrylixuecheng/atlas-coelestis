import Coelestis.GeneralRelativity.SchwarzschildDeflectionBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strong-field divergence of the Schwarzschild deflection integral

The existing angular quadrature for a Schwarzschild null orbit is considered
on the scattering side of the photon sphere: the dimensionless closest-approach
parameter `ε = M/r₀` tends upward to `1/3`. The estimate is a logarithmic
lower bound for that exact integral, obtained by bounding the radicand near the
turning endpoint. It proves left divergence of the quadrature. Constructing
the corresponding global scattering geodesic or finding the sharp asymptotic
constant is outside the scope of these statements.

Catalogue: GR-03. Proof author: GPT-6.2 Sol medium.
-/

open Filter MeasureTheory Real Set
open scoped Interval Topology

noncomputable section

namespace Coelestis.GeneralRelativity

private lemma deflection_profile_endpoint_deficit {χ : ℝ} (hχ : χ ∈ Icc 0 (π / 2)) :
    0 ≤ 3 / 2 - deflectionProfile χ ∧
      3 / 2 - deflectionProfile χ ≤ (π / 2 - χ) ^ 2 / 2 := by
  let u := sin χ
  have hu₀ : 0 ≤ u := sin_nonneg_of_nonneg_of_le_pi hχ.1 (by linarith [hχ.2, pi_pos])
  have hu₁ : u ≤ 1 := sin_le_one _
  have hDen : 0 < 1 + u := by positivity
  have hFact : 3 / 2 - deflectionProfile χ = (1 - u) * ((u + 1 / 2) / (1 + u)) := by
    change 3 / 2 - (u + 1 / (1 + u)) = _
    field_simp [hDen.ne']
    <;> ring
  have hRatio : (u + 1 / 2) / (1 + u) ≤ 1 := (div_le_iff₀ hDen).2 (by linarith)
  have hComplement : u = cos (π / 2 - χ) :=
    (Real.cos_pi_div_two_sub χ).symm
  constructor
  · rw [hFact]
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by positivity)
  · calc
      _ = (1 - u) * ((u + 1 / 2) / (1 + u)) := hFact
      _ ≤ (1 - u) * 1 := mul_le_mul_of_nonneg_left hRatio (sub_nonneg.mpr hu₁)
      _ ≤ (π / 2 - χ) ^ 2 / 2 := by
        rw [mul_one, hComplement]
        linarith [Real.one_sub_sq_div_two_le_cos (x := π / 2 - χ)]

/-- An explicit logarithmic lower bound as the turning radius approaches the
photon sphere from above, with `δ = 1 - 3 ε`. -/
theorem schwarzschild_deflection_strong_lower {ε : ℝ}
    (hNear : 1 / 4 ≤ ε) (hOuter : ε < 1 / 3) :
    -(log (1 - 3 * ε)) / 2 - log 2 - π ≤ schwarzschildDeflection ε := by
  let δ : ℝ := 1 - 3 * ε
  let B : ℝ := π / 2
  let a : ℝ := B - 1 / 2
  let b : ℝ := B - √δ
  let Q (χ : ℝ) := 1 - 2 * (ε * deflectionProfile χ)
  let f (χ : ℝ) := 1 / √(Q χ)
  let g (χ : ℝ) := 1 / (2 * (B - χ))
  let P (χ : ℝ) := -(log (B - χ)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδSmall : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have hε : 0 ≤ ε := by linarith
  have hs : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hss : (√δ) ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsHalf : √δ ≤ 1 / 2 := (sq_le_sq₀ hs.le (by norm_num)).mp (by rw [hss]; linarith)
  have hA : 0 ≤ a := by dsimp [a, B]; linarith [Real.pi_gt_three]
  have hAB : a ≤ b := by dsimp [a, b]; linarith
  have hB : b ≤ B := by dsimp [b]; linarith
  have hBStrict : b < B := by dsimp [b]; linarith
  have hZeroB := hA.trans (hAB.trans hB)
  have hSub : Icc a b ⊆ Icc 0 B := Icc_subset_Icc hA hB
  have hQForm (χ : ℝ) : Q χ = δ + 2 * ε * (3 / 2 - deflectionProfile χ) := by
    dsimp only [Q, δ]
    ring
  have hQPos (χ : ℝ) (hχ : χ ∈ Icc 0 B) : 0 < Q χ := by
    rw [hQForm]
    exact add_pos_of_pos_of_nonneg hδ
      (mul_nonneg (by positivity) (deflection_profile_endpoint_deficit hχ).1)
  have hpContinuous : ContinuousOn deflectionProfile (Icc 0 B) := by
    unfold deflectionProfile
    apply continuous_sin.continuousOn.add
    apply continuousOn_const.div (continuous_const.add continuous_sin).continuousOn
    intro χ hχ
    have hu := sin_nonneg_of_nonneg_of_le_pi hχ.1 (by dsimp [B] at hχ; linarith [hχ.2, pi_pos])
    change 1 + sin χ ≠ 0
    exact (show 0 < 1 + sin χ by linarith).ne'
  have hQContinuous : ContinuousOn Q (Icc 0 B) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul hpContinuous))
  have hfCont : ContinuousOn f (Icc 0 B) :=
    continuousOn_const.div hQContinuous.sqrt fun χ hχ => (Real.sqrt_pos.mpr (hQPos χ hχ)).ne'
  have hfInt : IntervalIntegrable f volume 0 B := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hZeroB]
  have hfPart : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hAB]
    exact hfCont.mono hSub
  have hDen (χ : ℝ) (hχ : χ ∈ Icc a b) : 0 < B - χ := sub_pos.mpr (hχ.2.trans_lt hBStrict)
  have hgInt : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hAB]
    refine continuousOn_const.div
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      ?_
    intro χ hχ
    change 2 * (B - χ) ≠ 0
    exact (mul_pos (show (0 : ℝ) < 2 from two_pos) (hDen χ hχ)).ne'
  have hCompare (χ : ℝ) (hχ : χ ∈ Icc a b) : g χ ≤ f χ := by
    let t := B - χ
    have ht : 0 < t := hDen χ hχ
    have hst : √δ ≤ t := by dsimp [t]; dsimp [b] at hχ; linarith [hχ.2]
    have hδt : δ ≤ t ^ 2 := by
      rw [← hss]
      exact (sq_le_sq₀ hs.le ht.le).2 hst
    have hGap : 3 / 2 - deflectionProfile χ ≤ t ^ 2 / 2 :=
      (deflection_profile_endpoint_deficit (hSub hχ)).2
    have hQBound : Q χ ≤ δ + ε * t ^ 2 := by
      rw [hQForm]
      nlinarith [mul_nonneg hε (sub_nonneg.mpr hGap)]
    have hQs : Q χ ≤ (2 * t) ^ 2 := by
      have hεt : ε * t ^ 2 ≤ t ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg t) (by linarith)
      nlinarith [sq_nonneg t]
    have hSqrt : √(Q χ) ≤ 2 * t := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rwa [Real.sq_sqrt (hQPos χ (hSub hχ)).le]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hQPos χ (hSub hχ))) hSqrt
  have hRestrict : (∫ χ in a..b, f χ) ≤ ∫ χ in 0..B, f χ :=
    intervalIntegral.integral_mono_interval hA hAB hB
      (Eventually.of_forall fun χ => one_div_nonneg.mpr (Real.sqrt_nonneg _)) hfInt
  have hIntegral : (∫ χ in a..b, g χ) ≤ ∫ χ in 0..B, f χ :=
    (intervalIntegral.integral_mono_on hAB hgInt hfPart hCompare).trans hRestrict
  have hDeriv (χ : ℝ) (hχ : χ ∈ uIcc a b) : HasDerivAt P (g χ) χ := by
    rw [uIcc_of_le hAB] at hχ
    have hLine : HasDerivAt (fun z : ℝ => B - z) (-1) χ :=
      (hasDerivAt_id' χ).const_sub B
    have hLog : HasDerivAt (fun z : ℝ => log (B - z)) ((B - χ)⁻¹ * (-1)) χ :=
      HasDerivAt.comp (h₂ := log) (h := fun z : ℝ => B - z) χ
        (Real.hasDerivAt_log (hDen χ hχ).ne') hLine
    refine (hLog.neg.div_const 2).congr_deriv ?_
    dsimp only [g]
    field_simp [(hDen χ hχ).ne']
    <;> ring
  have hEval : (∫ χ in a..b, g χ) = P b - P a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hgInt
  have hEndA : B - a = 1 / 2 := by dsimp [a]; ring
  have hEndB : B - b = √δ := by dsimp [b]; ring
  have hLogHalf : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, Real.log_inv]
  have hEvalLog : 2 * (P b - P a) - π = -(log δ) / 2 - log 2 - π := by
    dsimp only [P]
    rw [hEndA, hEndB, hLogHalf, Real.log_sqrt hδ.le]
    ring
  have hDeflection : schwarzschildDeflection ε = 2 * (∫ χ in 0..B, f χ) - π := by
    unfold schwarzschildDeflection
    change 2 * (∫ χ in 0..B, f χ - 1) = _
    rw [intervalIntegral.integral_sub hfInt intervalIntegrable_const, intervalIntegral.integral_const]
    simp [B]
    <;> ring
  rw [hDeflection, ← hEvalLog, ← hEval]
  linarith

/-- The exact Schwarzschild angular quadrature diverges on approach to the
photon-sphere parameter from the scattering side. -/
theorem schwarzschild_deflection_tendsto_photon_sphere :
    Tendsto schwarzschildDeflection (𝓝[<] (1 / 3 : ℝ)) atTop := by
  let L := 𝓝[<] (1 / 3 : ℝ)
  have hδNear : Tendsto (fun ε : ℝ => 1 - 3 * ε) L (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun ε : ℝ => 1 - 3 * ε) (𝓝 (1 / 3 : ℝ)) (𝓝 (1 - 3 * (1 / 3 : ℝ))) := by
        exact (show ContinuousAt (fun ε : ℝ => 1 - 3 * ε) (1 / 3) from by fun_prop)
      rw [show (1 - 3 * (1 / 3 : ℝ)) = 0 by norm_num] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [show ∀ᶠ ε in L, ε ∈ Iio (1 / 3 : ℝ) from self_mem_nhdsWithin] with ε hε
      change 0 < 1 - 3 * ε
      exact sub_pos.mpr (by have := mem_Iio.mp hε; linarith)
  have hLog : Tendsto (fun ε : ℝ => log (1 - 3 * ε)) L atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hδNear
  have hScaled : Tendsto (fun ε : ℝ => (-1 / 2) * log (1 - 3 * ε)) L atTop :=
    hLog.const_mul_atBot_of_neg (by norm_num)
  have hLower : Tendsto (fun ε : ℝ => -(log (1 - 3 * ε)) / 2 - log 2 - π) L atTop := by
    have hShift := tendsto_atTop_add_const_right L (-(log 2 + π)) hScaled
    convert hShift using 1
    funext ε
    ring
  apply tendsto_atTop_mono' L ?_ hLower
  have hNear : ∀ᶠ ε in L, (1 / 4 : ℝ) < ε := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact Ioi_mem_nhds (by norm_num)
  filter_upwards [hNear, show ∀ᶠ ε in L, ε ∈ Iio (1 / 3 : ℝ) from self_mem_nhdsWithin] with ε hε hOuter
  exact schwarzschild_deflection_strong_lower hε.le (mem_Iio.mp hOuter)

end Coelestis.GeneralRelativity
