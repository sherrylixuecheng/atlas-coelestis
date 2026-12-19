import Coelestis.Nonequilibrium.CramerCompactTruncation

/-!
# NE-18 · Finding a nearly centered tilt without a steepness hypothesis

On a long compact interval the Legendre test controls the two secant
slopes from zero. A one-sided mean-value argument finds a tilt without
increasing the rate. Reflecting the cumulant generating function and the
target slope supplies the other side.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- The sign condition on t(a−x) avoids a large-tilt loss. -/
theorem cramer_secant_tilt (L : ℝ → ℝ) (hL : Differentiable ℝ L)
    (hd : Continuous (deriv L)) (x r R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hlarge : r < R * δ) (h0 : L 0 ≤ 0)
    (ht : ∀ t ∈ Icc (-R) R, t * x - L t < r) :
    ∃ t, |deriv L t - x| < δ ∧ t * deriv L t - L t < r := by
  -- Prove the nonnegative-tilt case once, then reflect the other case.
  have forward (F : ℝ → ℝ) (hF : Differentiable ℝ F)
      (hDeriv : Continuous (deriv F)) (y : ℝ) (hAtZero : deriv F 0 ≤ y)
      (hZeroValue : F 0 ≤ 0) (hTest : ∀ u ∈ Icc (-R) R, u * y - F u < r) :
      ∃ t, |deriv F t - y| < δ ∧ t * deriv F t - F t < r := by
    obtain ⟨u, hu, hSlope⟩ :=
      exists_deriv_eq_slope F hR hF.continuous.continuousOn hF.differentiableOn
    rw [sub_zero, eq_div_iff hR.ne'] at hSlope
    have hEnd : R * y - F R < r := hTest R ⟨by linarith, le_rfl⟩
    have hLower : y - δ < deriv F u := by
      apply lt_of_mul_lt_mul_right _ hR.le
      nlinarith only [hSlope, hEnd, hZeroValue, hlarge]
    by_cases hBelow : deriv F u ≤ y
    · have hIn : u ∈ Icc (-R) R := ⟨(neg_nonpos.mpr hR.le).trans hu.1.le, hu.2.le⟩
      refine ⟨u, abs_lt.2 ⟨by linarith only [hLower], by linarith only [hBelow, hδ]⟩, ?_⟩
      have hCorrection : u * (deriv F u - y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu.1.le (sub_nonpos.mpr hBelow)
      nlinarith only [hTest u hIn, hCorrection]
    · have hBetween : y ∈ Icc (deriv F 0) (deriv F u) := ⟨hAtZero, le_of_not_ge hBelow⟩
      obtain ⟨v, hv, hValue⟩ :=
        intermediate_value_Icc hu.1.le hDeriv.continuousOn hBetween
      have hIn : v ∈ Icc (-R) R :=
        ⟨(neg_nonpos.mpr hR.le).trans hv.1, hv.2.trans hu.2.le⟩
      exact ⟨v, by simpa [hValue] using hδ, by simpa [hValue] using hTest v hIn⟩
  by_cases hAtZero : deriv L 0 ≤ x
  · exact forward L hL hd x hAtZero h0 ht
  let Lrev (t : ℝ) := L (-t)
  have hReflected (t : ℝ) : deriv Lrev t = -deriv L (-t) := by
    simpa [Lrev, Function.comp_def] using
      ((hL (-t)).hasDerivAt.comp t ((hasDerivAt_id t).neg)).deriv
  have hLDiff : Differentiable ℝ Lrev := hL.comp differentiable_neg
  have hLCont : Continuous (deriv Lrev) := by
    rw [show deriv Lrev = (fun t => -deriv L (-t)) from funext hReflected]
    exact (hd.comp continuous_neg).neg
  have hRevZero : deriv Lrev 0 ≤ -x := by
    rw [hReflected, neg_zero]
    exact neg_le_neg (le_of_not_ge hAtZero)
  have hRevTest (t : ℝ) (hInterval : t ∈ Icc (-R) R) : t * (-x) - Lrev t < r := by
    have hOpposite : -t ∈ Icc (-R) R := ⟨neg_le_neg hInterval.2, by linarith only [hInterval.1]⟩
    simpa [Lrev, mul_neg, neg_mul] using ht (-t) hOpposite
  obtain ⟨t, hClose, hCost⟩ :=
    forward Lrev hLDiff hLCont (-x) hRevZero (by simpa [Lrev] using h0) hRevTest
  refine ⟨-t, ?_, ?_⟩
  · rw [hReflected, show -deriv L (-t) - -x = -(deriv L (-t) - x) by ring, abs_neg] at hClose
    exact hClose
  · simpa [Lrev, hReflected, mul_neg, neg_mul] using hCost

/-- A finite truncation whose tilt is inside the requested neighborhood. -/
theorem cramer_truncated_center {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hy : Measurable Y)
    (x r δ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∃ (N : ℕ) (t : ℝ),
      let ν := μ.restrict {ω | |Y ω| ≤ N}
      ν ≠ 0 ∧ |deriv (cgf Y ν) t - x| < δ ∧ t * deriv (cgf Y ν) t - cgf Y ν t < r := by
  let R := r / δ + 1
  have hR : 0 < R := by positivity
  have hMargin : r < R * δ := by
    rw [show R * δ = r + δ by
      dsimp [R]
      rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]]
    exact lt_add_of_pos_right r hδ
  obtain ⟨N, hN⟩ := cramer_compact_truncation μ Y hy x r R h
  let ν := μ.restrict {ω | |Y ω| ≤ N}
  have hZeroMem : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR.le, hR.le⟩
  have hMass : 0 < ν.real univ := by
    have hPositiveMoment := (Real.exp_pos _).trans (hN 0 hZeroMem)
    simpa only [mgf_zero'] using hPositiveMoment
  have hν : ν ≠ 0 := by
    intro hZero
    simp [hZero] at hMass
  have hDomain : integrableExpSet Y ν = univ :=
    eq_univ_of_forall (fun u => cramer_window_integrable μ Y hy N u)
  have : NeZero ν := ⟨hν⟩
  have hAnalytic (t : ℝ) : AnalyticAt ℝ (cgf Y ν) t :=
    analyticAt_cgf (by simp [hDomain])
  have hMassLe : ν.real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ, ← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hAtZero : cgf Y ν 0 ≤ 0 := by
    rw [cgf, mgf_zero']
    exact Real.log_nonpos hMass.le hMassLe
  have hLegendre (t : ℝ) (ht : t ∈ Icc (-R) R) : t * x - cgf Y ν t < r := by
    have hExp : Real.exp (t * x - r) < Real.exp (cgf Y ν t) := by
      rw [exp_cgf (cramer_window_integrable μ Y hy N t)]
      exact hN t ht
    exact sub_lt_comm.mp (Real.exp_lt_exp.mp hExp)
  have hDiff : Differentiable ℝ (cgf Y ν) := fun t => (hAnalytic t).differentiableAt
  have hCont : Continuous (deriv (cgf Y ν)) :=
    continuous_iff_continuousAt.2 (fun t => (hAnalytic t).deriv.continuousAt)
  obtain ⟨t, hCenter, hCost⟩ :=
    cramer_secant_tilt _ hDiff hCont x r R δ hR hδ hMargin hAtZero hLegendre
  exact ⟨N, t, hν, hCenter, hCost⟩

end Coelestis.Nonequilibrium
