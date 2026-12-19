import Mathlib

/-!
# NE-18 · Compact truncation for the lower Cramér bound

The restricted measures are not renormalized. A strict exponential lower
test holds eventually on every compact tilt interval, including tilts for
which the original exponential moment diverges. For each tilt, the
extended-real total moment exceeds the test. Exhaustion by bounded windows
then gives an open cover of the tilt interval. A finite subcover provides
one radius that works throughout the interval.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every exponential is integrable on a bounded sample window. -/
theorem cramer_window_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hy : Measurable Y) (N : ℕ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω)) (μ.restrict {ω | |Y ω| ≤ N}) := by
  refine Integrable.of_mem_Icc 0 (Real.exp (|t| * N))
    ((measurable_const.mul hy).exp.aemeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_le hy.abs measurable_const)] with ω hω
  have hProduct : t * Y ω ≤ |t| * (N : ℝ) := calc
    t * Y ω ≤ |t * Y ω| := le_abs_self _
    _ = |t| * |Y ω| := abs_mul _ _
    _ ≤ |t| * (N : ℝ) := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr hProduct⟩

/-- The strict Legendre upper test at x can be realized by a single
bounded restriction simultaneously for all tilts of size at most R. -/
theorem cramer_compact_truncation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hy : Measurable Y) (x r R : ℝ)
    (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∃ N : ℕ, ∀ t ∈ Icc (-R) R,
      Real.exp (t * x - r) < mgf Y (μ.restrict {ω | |Y ω| ≤ N}) t := by
  let B (N : ℕ) := {ω | |Y ω| ≤ N}
  let U (N : ℕ) := {t | Real.exp (t * x - r) < mgf Y (μ.restrict (B N)) t}
  have hMonotone : Monotone B := by
    intro i j hij ω hω
    exact (show |Y ω| ≤ (i : ℝ) from hω).trans (Nat.cast_le.mpr hij)
  have hExhaustion : ⋃ N, B N = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨N, hN⟩ := exists_nat_gt |Y ω|
    exact mem_iUnion.2 ⟨N, hN.le⟩
  have hOpen (N : ℕ) : IsOpen (U N) := by
    have hContinuous : Continuous (mgf Y (μ.restrict (B N))) := by
      apply continuous_iff_continuousAt.2
      intro t
      apply (analyticAt_mgf (X := Y) (μ := μ.restrict (B N)) (t := t) ?_).continuousAt
      have hDomain : integrableExpSet Y (μ.restrict (B N)) = univ :=
        eq_univ_of_forall (fun u => cramer_window_integrable μ Y hy N u)
      simp [hDomain]
    exact isOpen_lt (f := fun t => Real.exp (t * x - r)) (by fun_prop) hContinuous
  have hCover : Icc (-R) R ⊆ ⋃ N, U N := by
    intro t _
    let g (ω : Ω) := Real.exp (t * Y ω)
    have hg : 0 ≤ᵐ[μ] g := ae_of_all _ (fun _ => (Real.exp_pos _).le)
    have hStrict : ENNReal.ofReal (Real.exp (t * x - r)) <
        ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
      by_cases hIntegrable : Integrable g μ
      · rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hg]
        apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).2
        change Real.exp (t * x - r) < mgf Y μ t
        rw [← exp_cgf hIntegrable, Real.exp_lt_exp]
        linarith only [h t hIntegrable]
      · have hInfinite : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) = ⊤ := by
          by_contra hFinite
          exact hIntegrable ⟨((measurable_const.mul hy).exp.aestronglyMeasurable),
            (hasFiniteIntegral_iff_ofReal hg).2 (lt_top_iff_ne_top.2 hFinite)⟩
        rw [hInfinite]
        exact ENNReal.ofReal_lt_top
    have hSup := setLIntegral_iUnion_of_directed (μ := μ)
      (fun ω => ENNReal.ofReal (g ω)) hMonotone.directed_le
    rw [hExhaustion, Measure.restrict_univ] at hSup
    rw [hSup] at hStrict
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hStrict
    rw [← ofReal_integral_eq_lintegral_ofReal (cramer_window_integrable μ Y hy N t)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))] at hN
    exact mem_iUnion.2 ⟨N, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).1 hN⟩
  -- A finite subcover has a largest required truncation radius.
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U hOpen hCover
  refine ⟨s.sup id, fun t ht => ?_⟩
  obtain ⟨N, hN, hTest⟩ := mem_iUnion₂.1 (hs ht)
  have hRadius : N ≤ s.sup id := Finset.le_sup (f := id) hN
  apply hTest.trans_le
  exact integral_mono_measure (Measure.restrict_mono (hMonotone hRadius) le_rfl)
    (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (cramer_window_integrable μ Y hy (s.sup id) t)

end Coelestis.Nonequilibrium
