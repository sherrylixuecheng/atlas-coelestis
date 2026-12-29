import Coelestis.Plasma.VlasovIntegratedFieldMoment

/-!
# PL-15 · Actual velocity moments under an integrated force bound

For a nonnegative measurable density and squared speed, integrability of
the moment regularized at unit speed dominates every nearby regularization.
The moment is therefore continuous as the regularization tends to zero.
On the periodic phase space, continuity and the compact velocity support
of each slice supply the integrable bound. Passing to the limit in the
existing time-dependent field estimate gives a bound on the actual moment.
The classical Vlasov solution and the continuous field envelope are inputs.
This step supplies neither a self-consistent Poisson field estimate nor
global existence.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

/-- A single integrable positive regularization controls the limit at zero. -/
theorem vlasov_regularized_moment_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q f : X → ℝ) (m : ℕ)
    (hq : Measurable q) (hf : Measurable f) (hnonneg : ∀ x, 0 ≤ f x)
    (hdom : Integrable (fun x => (Real.sqrt (1 + q x)) ^ m * f x) μ) :
    Tendsto (fun ε : ℝ => ∫ x, (Real.sqrt (ε ^ 2 + q x)) ^ m * f x ∂μ)
      (𝓝 0) (𝓝 (∫ x, (Real.sqrt (q x)) ^ m * f x ∂μ)) := by
  let weight (ε : ℝ) (x : X) := (Real.sqrt (ε ^ 2 + q x)) ^ m * f x
  change Tendsto (fun ε : ℝ => ∫ x, weight ε x ∂μ) (𝓝 0) _
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
  · refine Eventually.of_forall fun ε => ?_
    exact ((((measurable_const.add hq).sqrt).pow_const m).mul hf).aestronglyMeasurable
  · have hnear : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hnear] with ε hε
    have hAbs : |ε| < 1 := abs_lt.2 hε
    have hsq : ε ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg ε) hAbs.le 2
    refine ae_of_all μ fun x => ?_
    unfold weight
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hnonneg x))]
    have hRadicand : ε ^ 2 + q x ≤ 1 + q x := add_le_add hsq le_rfl
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hRadicand) m)
      (hnonneg x)
  · refine ae_of_all μ fun x => ?_
    have hc : Continuous (fun ε => weight ε x) := by unfold weight; fun_prop
    have ht : ContinuousAt (fun ε => weight ε x) 0 := hc.continuousAt
    simpa [weight] using ht.tendsto

private theorem vlasov_periodic_speed_moment_limit {d : ℕ}
    (f : ℝ → VlasovPhaseSpace d → ℝ) (m : ℕ) (t : ℝ)
    (hf : Continuous (f t)) (hnonneg : ∀ z, 0 ≤ f t z)
    (R : ℝ) (hSupport : ∀ x v, R < ‖v‖ → f t (x, v) = 0) :
    Tendsto (fun ε => vlasovSpeedMoment f m ε t) (𝓝 0) (𝓝 (vlasovSpeedMoment f m 0 t)) := by
  let q (z : VlasovPhaseSpace d) : ℝ := ∑ i, z.2 i ^ 2
  have hq : Continuous q := by unfold q; fun_prop
  let w (z : VlasovPhaseSpace d) := (Real.sqrt (1 + q z)) ^ m * f t z
  have hw : Continuous w := by unfold w; fun_prop
  let K : Set (VlasovPhaseSpace d) := vlasovCell d ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 R)
  have hOn : IntegrableOn w K (vlasovTorusMeasure d) := hw.continuousOn.integrableOn_compact hK
  have hCellMeas : MeasurableSet (vlasovCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hOff : vlasovTorusMeasure d ((vlasovCell d)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply hCellMeas.compl, Set.compl_inter_self,
      measure_empty, zero_mul]
  have hCell : ∀ᵐ z ∂(vlasovTorusMeasure d), z.1 ∈ vlasovCell d := by
    rw [ae_iff]
    refine measure_mono_null ?_ hOff
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  have hdom : Integrable w (vlasovTorusMeasure d) := by
    refine (hOn.integrable_indicator hK.isClosed.measurableSet).congr ?_
    filter_upwards [hCell] with z hz
    by_cases hzK : z ∈ K
    · rw [Set.indicator_of_mem hzK]
    · have hFar : R < ‖z.2‖ := by
        by_contra! hle
        exact hzK ⟨hz, by simpa using hle⟩
      rw [Set.indicator_of_notMem hzK]
      simp [w, hSupport z.1 z.2 hFar]
  simpa [vlasovSpeedMoment, q] using
    vlasov_regularized_moment_tendsto_zero (vlasovTorusMeasure d) q (f t) m
      hq.measurable hf.measurable hnonneg hdom

/-- The actual velocity moment is bounded using the integral of the prescribed
continuous force envelope and the conserved initial mass. -/
theorem vlasov_periodic_speed_moment_le_integrated_field
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ → ℝ)
    (hm : m ≠ 0) (hA : Continuous A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (T : ℝ) (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m 0 t ≤
      ((vlasovSpeedMoment f m 0 0) ^ (m : ℝ)⁻¹ +
        (∫ s in (0 : ℝ)..t, A s) * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) ^ m := by
  have hlim (s : ℝ) :
      Tendsto (fun ε => vlasovSpeedMoment f m ε s) (𝓝[>] 0) (𝓝 (vlasovSpeedMoment f m 0 s)) := by
    obtain ⟨R, hR⟩ := hVel s
    have hft : Continuous (f s) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    exact (vlasov_periodic_speed_moment_limit f m s hft (hNonneg s) R
      (hR s (Metric.mem_ball_self one_pos))).mono_left nhdsWithin_le_nhds
  let C := (∫ s in (0 : ℝ)..t, A s) *
    (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹
  have hroot := (hlim 0).rpow_const (Or.inr (by positivity : 0 ≤ (m : ℝ)⁻¹))
  refine le_of_tendsto_of_tendsto (hlim t) ((hroot.add_const C).pow m) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact vlasov_periodic_regularized_moment_le_integrated_field f E m A hm hA hf hE hPer hVel
    hVlasov hNonneg hMass ε hε T hField t ht

end Coelestis.Plasma
