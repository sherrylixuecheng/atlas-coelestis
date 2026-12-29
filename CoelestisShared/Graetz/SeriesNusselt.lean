import CoelestisShared.Graetz.NusseltEnclosure

/-!
# CE-10 · Graetz SeriesNusselt

Shared definitions and their proofs for the radial Graetz problem on the unit interval.
These are extracted from the original Graetz modules so both sides use the same
proofs in the operator, Hilbert basis and inlet-vector constructions.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

noncomputable def graetzMode (q r : ℝ) : ℝ := graetzSeries q (r ^ 2)

noncomputable def graetzModeFlux (q r : ℝ) : ℝ := 2 * graetzSeriesFlux q (r ^ 2)

noncomputable def graetzModeSlope (q r : ℝ) : ℝ := 2 * r * graetzSeriesSlope q (r ^ 2)

theorem graetzMode_hasDerivAt (q r : ℝ) :
    HasDerivAt (graetzMode q) (graetzModeSlope q r) r := by
  have h := (graetzSeries_hasDerivAt_shared q (r ^ 2)).comp r (hasDerivAt_pow 2 r)
  have e : graetzSeriesSlope q (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1)) = graetzModeSlope q r := by
    unfold graetzModeSlope; push_cast; ring
  rw [e] at h
  exact h

theorem graetzModeFlux_eq (q r : ℝ) : graetzModeFlux q r = r * graetzModeSlope q r := by
  unfold graetzModeFlux graetzModeSlope
  rw [graetzSeriesFlux_eq_shared]; ring

theorem graetzModeFlux_hasDerivAt (q r : ℝ) :
    HasDerivAt (graetzModeFlux q) (-q * (r * (1 - r ^ 2)) * graetzMode q r) r := by
  have h := ((graetzSeriesFlux_hasDerivAt_shared q (r ^ 2)).comp r (hasDerivAt_pow 2 r)).const_mul
    (2 : ℝ)
  have e : 2 * (-(q / 4) * (1 - r ^ 2) * graetzSeries q (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1))) =
      -q * (r * (1 - r ^ 2)) * graetzMode q r := by
    unfold graetzMode; push_cast; ring
  rw [e] at h
  exact h

theorem graetzMode_continuous (q : ℝ) : Continuous (graetzMode q) :=
  continuous_iff_continuousAt.2 fun r => (graetzMode_hasDerivAt q r).continuousAt

theorem graetzModeFlux_continuous (q : ℝ) : Continuous (graetzModeFlux q) :=
  continuous_iff_continuousAt.2 fun r => (graetzModeFlux_hasDerivAt q r).continuousAt

theorem graetzSeriesSlope_continuous (q : ℝ) : Continuous (graetzSeriesSlope q) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set X : ℝ := |x| + 1 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [abs_nonneg x]
  have hOn : ContinuousOn (graetzSeriesSlope q) (Icc (-X) X) := by
    refine continuousOn_tsum (u := fun j : ℕ => (2 * (1 + |q|) * X) ^ j / (j.factorial : ℝ))
      (fun j => by fun_prop) (Real.summable_pow_div_factorial _) (fun j y hy => ?_)
    rw [Real.norm_eq_abs]
    exact graetz_powerSeries_deriv_term_bound_shared (graetzCoeff q) (1 + |q|) (by positivity)
      (graetzCoeff_bound'_shared q) j y X hX1 (abs_le.2 ⟨hy.1, hy.2⟩)
  exact hOn.continuousAt (Icc_mem_nhds (by rw [hX]; linarith [neg_abs_le x])
    (by rw [hX]; linarith [le_abs_self x]))

theorem graetzModeSlope_continuous (q : ℝ) : Continuous (graetzModeSlope q) := by
  unfold graetzModeSlope
  exact (continuous_const.mul continuous_id).mul
    ((graetzSeriesSlope_continuous q).comp (continuous_pow 2))

theorem graetzRadialWeight_continuous : Continuous graetzRadialWeight := by
  unfold graetzRadialWeight; fun_prop

theorem graetzMode_zero (q : ℝ) : graetzMode q 0 = 1 := by
  simp [graetzMode, graetzSeries_at_zero_shared]

theorem graetzModeFlux_zero (q : ℝ) : graetzModeFlux q 0 = 0 := by
  simp [graetzModeFlux, graetzSeriesFlux_at_zero_shared]

theorem graetzMode_one (q : ℝ) : graetzMode q 1 = graetzSeries q 1 := by
  simp [graetzMode]

theorem graetzMode_equations (q r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (graetzMode q) (graetzModeFlux q r / r) r ∧
      HasDerivAt (graetzModeFlux q) (-q * (r * (1 - r ^ 2)) * graetzMode q r) r := by
  refine ⟨?_, graetzModeFlux_hasDerivAt q r⟩
  have e : graetzModeFlux q r / r = graetzModeSlope q r := by
    rw [graetzModeFlux_eq]; field_simp
  rw [e]; exact graetzMode_hasDerivAt q r

theorem graetz_eigenvalue_ge_first (q₀ μ : ℝ) (R₀ J₀ S K : ℝ → ℝ)
    (hFirstMode : IsGraetzPositiveMode q₀ R₀ J₀)
    (hS : Continuous S) (hK : Continuous K) (hK₀ : K 0 = 0) (hS₁ : S 1 = 0)
    (hAxis : S 0 ≠ 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-μ * (r * (1 - r ^ 2)) * S r) r) :
    q₀ ≤ μ := by
  obtain ⟨hR, hJ, hJ0, hR1, hpos, heq⟩ := hFirstMode
  by_contra hlt
  push Not at hlt
  wlog hS0 : 0 < S 0 generalizing S K
  · have hneg : S 0 < 0 := lt_of_le_of_ne (not_lt.mp hS0) hAxis
    refine this (fun r => -S r) (fun r => -K r) hS.neg hK.neg (by simp [hK₀]) (by simp [hS₁])
      (by simpa using hAxis) ?_ (by simpa using hneg)
    intro r hr
    obtain ⟨h1, h2⟩ := hEq r hr
    refine ⟨?_, ?_⟩
    · convert h1.neg using 1; ring
    · convert h2.neg using 1; ring
  -- first zero of `S` in `[0,1]`
  have hZc : IsCompact (Icc (0 : ℝ) 1 ∩ {r | S r = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hS continuous_const)
  obtain ⟨r₁, ⟨hr₁I, hr₁Z⟩, hr₁low⟩ :=
    hZc.exists_isLeast ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hS₁⟩⟩
  have hSr₁ : S r₁ = 0 := hr₁Z
  have hr₁pos : 0 < r₁ := by
    rcases (hr₁I.1).lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hSr₁; linarith
  -- `S > 0` on `[0, r₁)`
  have hSpos : ∀ r ∈ Ico (0 : ℝ) r₁, 0 < S r := by
    intro r hr
    by_contra hle
    push Not at hle
    obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hr.1 hS.continuousOn ⟨hle, hS0.le⟩
    have hcZ : c ∈ Icc (0 : ℝ) 1 ∩ {r | S r = 0} :=
      ⟨⟨hc.1, by linarith [hc.2, hr.2, hr₁I.2]⟩, hSc⟩
    have := hr₁low hcZ
    linarith [hc.2, hr.2]
  -- Lagrange–Wronskian `W = S J₀ − R₀ K`
  set W : ℝ → ℝ := fun x => S x * J₀ x - R₀ x * K x with hW
  have hWc : Continuous W := (hS.mul hJ).sub (hR.mul hK)
  have hWd : ∀ x ∈ Ioo (0 : ℝ) r₁,
      HasDerivAt W ((μ - q₀) * (x * (1 - x ^ 2) * S x * R₀ x)) x := by
    intro x hx
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, hr₁I.2]⟩
    exact graetz_lagrange_identity_shared μ q₀ x S K R₀ J₀ (hEq x hx1).1 (hEq x hx1).2
      (heq x hx1).1 (heq x hx1).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W
    (fun x => (μ - q₀) * (x * (1 - x ^ 2) * S x * R₀ x)) hr₁pos hWc.continuousOn hWd
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2, hr₁I.2]⟩
  have hderiv_neg : (μ - q₀) * (c * (1 - c ^ 2) * S c * R₀ c) < 0 := by
    have hw : 0 < c * (1 - c ^ 2) := mul_pos hc1.1 (by nlinarith [hc1.1, hc1.2])
    have := mul_pos (mul_pos hw (hSpos c ⟨hc.1.le, hc.2⟩)) (hpos c hc1)
    exact mul_neg_of_neg_of_pos (by linarith) this
  have hW0 : W 0 = 0 := by simp [hW, hJ0, hK₀]
  have hWr₁ : W r₁ < 0 := by
    rw [hslope, hW0, sub_zero, sub_zero] at hderiv_neg
    have := (div_neg_iff.mp hderiv_neg)
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr hr₁pos.le)
    · exact h.1
  have hWr₁' : W r₁ = -(R₀ r₁ * K r₁) := by simp [hW, hSr₁]
  rcases (hr₁I.2).lt_or_eq with hlt1 | heq1
  · -- interior first zero: `S' (r₁) ≤ 0`
    have hd := (hEq r₁ ⟨hr₁pos, hlt1⟩).1
    have hT := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio r₁) (lt_irrefl r₁)).1
      hd.hasDerivWithinAt
    have hle : K r₁ / r₁ ≤ 0 := by
      refine le_of_tendsto hT ?_
      filter_upwards [Ioo_mem_nhdsLT hr₁pos] with x hx
      rw [slope_def_field, hSr₁, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hSpos x ⟨hx.1.le, hx.2⟩).le (by linarith [hx.2])
    have hK1 : K r₁ ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hle hr₁pos.le
      rwa [div_mul_cancel₀ _ hr₁pos.ne'] at this
    have hR1pos := hpos r₁ ⟨hr₁pos, hlt1⟩
    have : 0 ≤ W r₁ := by
      rw [hWr₁']; nlinarith
    linarith
  · have : W r₁ = 0 := by rw [hWr₁', heq1, hR1]; ring
    linarith

theorem graetz_regular_eigenvalue_gt (μ : ℝ) (S K : ℝ → ℝ)
    (hS : Continuous S) (hK : Continuous K) (hK₀ : K 0 = 0) (hS₁ : S 1 = 0)
    (hAxis : S 0 ≠ 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-μ * (r * (1 - r ^ 2)) * S r) r) :
    7313 / 1000 < μ := by
  obtain ⟨q₀, R, J, -, -, hR, hJ, hj, hr, hpos, he⟩ := graetz_positive_mode_exists_shared
  have hEnc := graetz_nusselt_enclosure_shared R J q₀ hR hJ hj hr hpos
    (fun r hr' => by simpa [graetzRadialWeight] using he r hr')
  have hge := graetz_eigenvalue_ge_first q₀ μ R J S K ⟨hR, hJ, hj, hr, hpos, he⟩
    hS hK hK₀ hS₁ hAxis hEq
  norm_num at hEnc
  linarith [hEnc.1]

theorem graetz_series_eigenvalue_gt (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    7313 / 1000 < q :=
  graetz_regular_eigenvalue_gt q (graetzMode q) (graetzModeFlux q) (graetzMode_continuous q)
    (graetzModeFlux_continuous q) (graetzModeFlux_zero q) (by rw [graetzMode_one]; exact hWall)
    (by rw [graetzMode_zero]; norm_num) (fun r hr => graetzMode_equations q r hr.1.ne')

theorem graetz_mode_orthogonal (q₁ q₂ : ℝ) (hWall₁ : graetzSeries q₁ 1 = 0)
    (hWall₂ : graetzSeries q₂ 1 = 0) (hne : q₁ ≠ q₂) :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q₁ r * graetzMode q₂ r) = 0 :=
  graetz_radial_orthogonality_shared (graetzMode q₁) (graetzMode q₂) (graetzModeSlope q₁)
    (graetzModeSlope q₂) (graetzModeFlux q₁) (graetzModeFlux q₂) q₁ q₂
    (graetzMode_continuous q₁) (graetzMode_continuous q₂)
    (fun r _ => graetzMode_hasDerivAt q₁ r) (fun r _ => graetzMode_hasDerivAt q₂ r)
    (fun r _ => graetzModeFlux_eq q₁ r) (fun r _ => graetzModeFlux_eq q₂ r)
    (fun r _ => by simpa [graetzRadialWeight, mul_assoc] using graetzModeFlux_hasDerivAt q₁ r)
    (fun r _ => by simpa [graetzRadialWeight, mul_assoc] using graetzModeFlux_hasDerivAt q₂ r)
    (graetzModeFlux_zero q₁) (graetzModeFlux_zero q₂)
    (by rw [graetzMode_one]; exact hWall₁) (by rw [graetzMode_one]; exact hWall₂) hne

theorem graetz_mode_norm_pos (q : ℝ) :
    0 < ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r ^ 2 := by
  have hc : Continuous fun r => graetzRadialWeight r * graetzMode q r ^ 2 :=
    graetzRadialWeight_continuous.mul ((graetzMode_continuous q).pow 2)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < graetzMode q x :=
    continuousAt_const.eventually_lt (graetzMode_continuous q).continuousAt
      (by rw [graetzMode_zero]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : 0 < ∫ r in (0 : ℝ)..δ, graetzRadialWeight r * graetzMode q r ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) (fun x hx => ?_) hδpos
    have hxR : 0 < graetzMode q x := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])
    unfold graetzRadialWeight
    have : 0 < x * (1 - x ^ 2) := mul_pos hx.1 (by nlinarith [hx.1, hx.2])
    positivity
  have h2 : 0 ≤ ∫ r in δ..1, graetzRadialWeight r * graetzMode q r ^ 2 := by
    refine intervalIntegral.integral_nonneg hδ1.le (fun x hx => ?_)
    unfold graetzRadialWeight
    have : 0 ≤ x * (1 - x ^ 2) := mul_nonneg (by linarith [hx.1]) (by nlinarith [hx.1, hx.2])
    positivity
  linarith

end Coelestis.ChemicalEngineering
