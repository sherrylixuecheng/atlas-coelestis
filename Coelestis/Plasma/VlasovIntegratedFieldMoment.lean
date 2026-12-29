import Coelestis.Plasma.VlasovPeriodicMomentGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PL-33 · Moment comparison with a time-dependent field envelope

A continuous upper bound for the force can vary with time. The positive moment root grows
by at most the integral of this bound after including the conserved mass factor. For the
periodic classical Vlasov model, the existing pointwise moment-rate theorem gives this
estimate for each positive speed regularization. The mass is positive and the velocity
support is locally uniformly compact.

This comparison supplies an integrated field bound, with no estimate of the self-consistent
Poisson force. The unregularized time-dependent estimate and existence are outside its scope.
The background moment method is due to Lions and Perthame (1991), DOI `10.1007/BF01232273`.
Catalogue id PL-33. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter

namespace Coelestis.Plasma

/-- Integrate a time-dependent derivative bound on the positive moment root. -/
theorem vlasov_moment_le_pow_of_integrated_rate
    (m : ℕ) (T : ℝ) (A U U' : ℝ → ℝ) (hm : m ≠ 0) (hA : Continuous A)
    (hU : ∀ s ∈ Icc 0 T, 0 < U s)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt U (U' s) s)
    (hRate : ∀ s ∈ Icc 0 T, deriv (fun r => U r ^ m) s ≤
      (m : ℝ) * A s * U s ^ (m - 1))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    U t ^ m ≤ (U 0 + ∫ s in (0 : ℝ)..t, A s) ^ m := by
  have hBound (s : ℝ) (hs : s ∈ Icc 0 T) : U' s ≤ A s := by
    have hFactor : 0 < (m : ℝ) * U s ^ (m - 1) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (pow_pos (hU s hs) _)
    have h := hRate s hs
    rw [((hd s hs).fun_pow m).deriv] at h
    apply (mul_le_mul_iff_of_pos_left hFactor).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  let g (s : ℝ) := U s - ∫ r in (0 : ℝ)..s, A r
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt g (U' s - A s) s := by
    have hPrimitive := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 s)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
    exact (hd s hs).fun_sub hPrimitive
  have hAnti : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg s (interior_subset hs)).deriv]
      exact sub_nonpos.mpr (hBound s (interior_subset hs))
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := hAnti h0 ht ht.1
  simp only [g, intervalIntegral.integral_same, sub_zero] at h
  exact pow_le_pow_left₀ (hU t ht).le (by linarith only [h]) m

private theorem regularized_moment_positive_of_mass {d : ℕ} (g : VlasovPhaseSpace d → ℝ)
    (hg : Continuous g) (hNonneg : ∀ z, 0 ≤ g z) (R : ℝ)
    (hSupport : ∀ z, R < ‖z.2‖ → g z = 0)
    (hMass : 0 < ∫ z, g z ∂(vlasovTorusMeasure d)) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    0 < ∫ z, (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m * g z ∂(vlasovTorusMeasure d) := by
  let w (z : VlasovPhaseSpace d) := (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m * g z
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
  have hWeightInt : Integrable w (vlasovTorusMeasure d) := by
    refine (hOn.integrable_indicator hK.isClosed.measurableSet).congr ?_
    filter_upwards [hCell] with z hz
    by_cases hzK : z ∈ K
    · rw [Set.indicator_of_mem hzK]
    · rw [Set.indicator_of_notMem hzK]
      have hFar : R < ‖z.2‖ := by
        by_contra! hle
        exact hzK ⟨hz, by simpa using hle⟩
      simp [w, hSupport z hFar]
  have hInt : Integrable g (vlasovTorusMeasure d) := by
    by_contra hNot
    exact hMass.ne' (integral_undef hNot)
  refine lt_of_lt_of_le (mul_pos (pow_pos hε m) hMass) ?_
  rw [← integral_const_mul]
  apply integral_mono (hInt.const_mul _) hWeightInt
  intro z
  apply mul_le_mul_of_nonneg_right _ (hNonneg z)
  exact pow_le_pow_left₀ hε.le (Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))) m

/-- The regularized periodic velocity moment grows with the integral of the force envelope. -/
theorem vlasov_periodic_regularized_moment_le_integrated_field
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ → ℝ)
    (hm : m ≠ 0) (hA : Continuous A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (ε : ℝ) (hε : 0 < ε) (T : ℝ)
    (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m ε t ≤
      ((vlasovSpeedMoment f m ε 0) ^ (m : ℝ)⁻¹ +
        (∫ s in (0 : ℝ)..t, A s) * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) ^ m := by
  let B := ∫ z, f 0 z ∂(vlasovTorusMeasure d)
  let U (s : ℝ) := (vlasovSpeedMoment f m ε s) ^ (m : ℝ)⁻¹
  have hM (s : ℝ) : 0 < vlasovSpeedMoment f m ε s := by
    obtain ⟨R, hR⟩ := hVel s
    have hft : Continuous (f s) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hMass' : 0 < ∫ z, f s z ∂(vlasovTorusMeasure d) := by
      rw [vlasov_torus_mass_conserved f E hf hE hPer hVel hVlasov s]
      exact hMass
    exact regularized_moment_positive_of_mass (f s) hft (hNonneg s) R
      (fun z => hR s (Metric.mem_ball_self one_pos) z.1 z.2) hMass' m ε hε
  have hPow : (fun s => U s ^ m) = vlasovSpeedMoment f m ε :=
    funext fun s => Real.rpow_inv_natCast_pow (hM s).le hm
  have hRate (s : ℝ) (hs : s ∈ Icc 0 T) :=
    vlasov_periodic_speed_moment_rate f E m (A s) hm
      ((Real.sqrt_nonneg _).trans (hField s hs 0)) hf hE hPer hVel hVlasov hNonneg
      hMass ε s hε (hField s hs)
  have hBound := vlasov_moment_le_pow_of_integrated_rate m T (fun s => A s * B ^ (m : ℝ)⁻¹)
    U (deriv U) hm (hA.mul continuous_const)
    (fun s _ => Real.rpow_pos_of_pos (hM s) _)
    (fun s hs => ((hRate s hs).1.hasDerivAt.rpow_const (Or.inl (hM s).ne')).differentiableAt.hasDerivAt)
    (fun s hs => by rw [hPow]; exact (hRate s hs).2) t ht
  rw [congrFun hPow t, intervalIntegral.integral_mul_const] at hBound
  exact hBound

end Coelestis.Plasma
