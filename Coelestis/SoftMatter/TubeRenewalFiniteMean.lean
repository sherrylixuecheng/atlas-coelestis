import Coelestis.SoftMatter.TubeNetDiffusivity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.HittingTime

/-!
# PS-86 · Mean renewal rate without a waiting-time floor

For independent identically distributed nonnegative waits with positive finite
mean, the expected completed count grows at the reciprocal mean rate. At each
fixed time, the accumulated clock determines whether the next wait is sampled.
Bounded Wald summation with capped waits controls the expected first overshoot
index. Uncapped waits give the opposite inequality, and the capped means tend
to the original mean. The resulting count limit also controls the net coordinate
mean-square displacement for an independent centered step process. Written by
GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Topology ProbabilityTheory

namespace Coelestis.SoftMatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Elapsed time after `n` completed renewals. -/
def tubeRenewalEpoch (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, D i ω

omit [MeasurableSpace Ω] in
private theorem renewalEpoch_mono {D : ℕ → Ω → ℝ} {ω : Ω} (hD : ∀ i, 0 ≤ D i ω) :
    Monotone (fun n => tubeRenewalEpoch D n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    (fun i _ _ => hD i)

private theorem renewalEpoch_measurable {D : ℕ → Ω → ℝ} (hDm : ∀ i, Measurable (D i))
    (n : ℕ) : Measurable (tubeRenewalEpoch D n) :=
  Finset.measurable_fun_sum _ fun i _ => hDm i

omit [MeasurableSpace Ω] in
private theorem renewal_before_overshoot {D : ℕ → Ω → ℝ} {ω : Ω} {p : ℕ} {t : ℝ}
    (hNonneg : ∀ i, 0 ≤ D i ω) (hBracket : tubeRenewalEpoch D p ω ≤ t ∧
      t < tubeRenewalEpoch D (p + 1) ω) (i : ℕ) :
    tubeRenewalEpoch D i ω ≤ t ↔ i < p + 1 := by
  have hMono := renewalEpoch_mono hNonneg
  constructor
  · intro hi
    by_contra! h
    exact (not_lt_of_ge ((hMono h).trans hi)) hBracket.2
  · intro hi
    exact (hMono (by omega : i ≤ p)).trans hBracket.1

private theorem renewal_sum_indicator {α : Type*} (g : ℕ → α → ℝ) (ω : α) (n k : ℕ) :
    (∑ i ∈ Finset.range n, if i < k then g i ω else 0) =
      ∑ i ∈ Finset.range (min k n), g i ω := by
  have hRange : (Finset.range n).filter (fun i => i < k) = Finset.range (min k n) := by
    ext i
    simp [lt_min_iff, and_comm]
  rw [← Finset.sum_filter, hRange]

private theorem renewal_bounded_wald (D : ℕ → Ω → ℝ) (P : Ω → ℕ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (g : ℝ → ℝ) (hg : Measurable g) (m t : ℝ) (n : ℕ)
    (hInt : ∀ i, Integrable (fun ω => g (D i ω)) μ)
    (hMean : ∀ i, (∫ ω, g (D i ω) ∂μ) = m)
    (hBracket : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ tubeRenewalEpoch D (P ω) ω ≤ t ∧
      t < tubeRenewalEpoch D (P ω + 1) ω) :
    Integrable (fun ω => ∑ i ∈ Finset.range (min (P ω + 1) n), g (D i ω)) μ ∧
      (∫ ω, ∑ i ∈ Finset.range (min (P ω + 1) n), g (D i ω) ∂μ) =
        m * ∫ ω, ((min (P ω + 1) n : ℕ) : ℝ) ∂μ := by
  let χ := (Iic t).indicator (fun _ : ℝ => (1 : ℝ))
  let I (i : ℕ) (ω : Ω) := χ (tubeRenewalEpoch D i ω)
  let F (i : ℕ) (ω : Ω) := g (D i ω)
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Iic
  have hI (i : ℕ) : Measurable (I i) := hχ.comp (renewalEpoch_measurable hDm i)
  have hIInt (i : ℕ) : Integrable (I i) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hI i).aestronglyMeasurable (.of_forall fun ω => ?_)
    by_cases h : tubeRenewalEpoch D i ω ≤ t <;> simp [I, χ, h]
  have hProd (i : ℕ) : Integrable (fun ω => I i ω * F i ω) μ := by
    refine (hInt i).norm.mono' ((hI i).mul (hg.comp (hDm i))).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    by_cases h : tubeRenewalEpoch D i ω ≤ t <;> simp [I, χ, F, h]
  have hFactor (i : ℕ) : (∫ ω, I i ω * F i ω ∂μ) = m * ∫ ω, I i ω ∂μ := by
    have hPast : IndepFun (tubeRenewalEpoch D i) (D i) μ := by
      have hEq : tubeRenewalEpoch D i = ∑ j ∈ Finset.range i, D j := by
        funext ω
        simp only [tubeRenewalEpoch, Finset.sum_apply]
      rw [hEq]
      exact hDi.indepFun_finsetSum_of_notMem hDm Finset.notMem_range_self
    have hMul := (hPast.comp hχ hg).integral_fun_mul_eq_mul_integral
      (hI i).aestronglyMeasurable (hInt i).aestronglyMeasurable
    change (∫ ω, I i ω * F i ω ∂μ) = (∫ ω, I i ω ∂μ) * (∫ ω, g (D i ω) ∂μ) at hMul
    rw [hMul, hMean i, mul_comm]
  have hSum : (fun ω => ∑ i ∈ Finset.range n, I i ω * F i ω) =ᵐ[μ]
      (fun ω => ∑ i ∈ Finset.range (min (P ω + 1) n), F i ω) := by
    filter_upwards [hBracket] with ω hω
    have hEach (i : ℕ) : I i ω * F i ω = if i < P ω + 1 then F i ω else 0 := by
      simp only [I, χ, indicator, mem_Iic, renewal_before_overshoot hω.1 hω.2]
      split <;> simp
    simp_rw [hEach]
    exact renewal_sum_indicator F ω n (P ω + 1)
  have hCount : (fun ω => ∑ i ∈ Finset.range n, I i ω) =ᵐ[μ]
      (fun ω => ((min (P ω + 1) n : ℕ) : ℝ)) := by
    filter_upwards [hBracket] with ω hω
    have hEach (i : ℕ) : I i ω = if i < P ω + 1 then 1 else 0 := by
      simp only [I, χ, indicator, mem_Iic, renewal_before_overshoot hω.1 hω.2]
    simp_rw [hEach]
    rw [renewal_sum_indicator (fun _ _ : ℕ => (1 : ℝ)) 0]
    simp
  refine ⟨(integrable_finsetSum _ (fun i _ => hProd i)).congr hSum, ?_⟩
  change (∫ ω, ∑ i ∈ Finset.range (min (P ω + 1) n), F i ω ∂μ) = _
  rw [← integral_congr_ae hSum, ← integral_congr_ae hCount,
    integral_finsetSum _ (fun i _ => hProd i), integral_finsetSum _ (fun i _ => hIInt i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hFactor i)

private theorem integrable_overshoot_of_bounded_mean (P : Ω → ℕ) (hP : Measurable P)
    (K : ℝ) (hK : ∀ n : ℕ, (∫ ω, ((min (P ω + 1) n : ℕ) : ℝ) ∂μ) ≤ K) :
    Integrable (fun ω => ((P ω : ℝ) + 1)) μ ∧ (∫ ω, ((P ω : ℝ) + 1) ∂μ) ≤ K := by
  let f (n : ℕ) (ω : Ω) := ((min (P ω + 1) n : ℕ) : ℝ)
  let F (ω : Ω) := ((P ω : ℝ) + 1)
  have hMeas (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable (fun k : ℕ => ((min (k + 1) n : ℕ) : ℝ))).comp hP
  have hFMeas : Measurable F := (measurable_of_countable (fun k : ℕ => (k : ℝ) + 1)).comp hP
  have hNonneg (ω : Ω) : 0 ≤ F ω := by dsimp [F]; positivity
  have hMono (ω : Ω) : Monotone fun n => f n ω := fun i j h => by
    change ((min (P ω + 1) i : ℕ) : ℝ) ≤ ((min (P ω + 1) j : ℕ) : ℝ)
    exact_mod_cast min_le_min_left (P ω + 1) h
  have hLim (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 (F ω)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (P ω + 1)] with n hn
    change (P ω : ℝ) + 1 = ((min (P ω + 1) n : ℕ) : ℝ)
    rw [min_eq_left hn, Nat.cast_add, Nat.cast_one]
  have hInt (n : ℕ) : Integrable (f n) μ := by
    refine (integrable_const (n : ℝ)).mono' (hMeas n).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ f n ω)]
    change ((min (P ω + 1) n : ℕ) : ℝ) ≤ n
    exact_mod_cast min_le_right (P ω + 1) n
  have hL : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hMeas n).aemeasurable.ennreal_ofReal)
      (.of_forall fun ω _ _ h => ENNReal.ofReal_le_ofReal (hMono ω h))
      (.of_forall fun ω => ENNReal.tendsto_ofReal (hLim ω))
  have hFinite : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal K := by
    apply le_of_tendsto' hL
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n) (.of_forall fun ω => by
      dsimp [f]; positivity)]
    exact ENNReal.ofReal_le_ofReal (hK n)
  have hFInt : Integrable F μ := ⟨hFMeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hNonneg)).mpr (hFinite.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hFInt, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hInt hFInt
    (.of_forall hMono) (.of_forall hLim)) hK⟩

private theorem renewal_cap_overshoot_bound (D : ℕ → Ω → ℝ) (P : Ω → ℕ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ) (hP : Measurable P)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (t L : ℝ) (hL : 0 ≤ L) (hCap : 0 < ∫ ω, min (D 0 ω) L ∂μ)
    (hBracket : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ tubeRenewalEpoch D (P ω) ω ≤ t ∧
      t < tubeRenewalEpoch D (P ω + 1) ω) :
    Integrable (fun ω => (P ω : ℝ) + 1) μ ∧
      (∫ ω, (P ω : ℝ) + 1 ∂μ) ≤ (t + L) / (∫ ω, min (D 0 ω) L ∂μ) := by
  have hCapInt (i : ℕ) : Integrable (fun ω => min (D i ω) L) μ := by
    refine ((hDid i).integrable_iff.mpr hD).mono' ((hDm i).min measurable_const).aestronglyMeasurable ?_
    filter_upwards [hBracket] with ω hω
    rw [Real.norm_of_nonneg (le_min (hω.1 i) hL)]
    exact min_le_left _ _
  have hMean (i : ℕ) : (∫ ω, min (D i ω) L ∂μ) = ∫ ω, min (D 0 ω) L ∂μ :=
    ((hDid i).comp (measurable_id.min measurable_const)).integral_eq
  apply integrable_overshoot_of_bounded_mean P hP
  intro n
  obtain ⟨hInt, hWald⟩ := renewal_bounded_wald D P hDm hDi (fun r => min r L)
    (measurable_id.min measurable_const) _ t n hCapInt hMean hBracket
  apply (le_div_iff₀ hCap).mpr
  rw [mul_comm, ← hWald]
  have hUpper : (fun ω => ∑ i ∈ Finset.range (min (P ω + 1) n), min (D i ω) L) ≤ᵐ[μ]
      fun _ => t + L := by
    filter_upwards [hBracket] with ω hω
    let G (i : ℕ) := ∑ j ∈ Finset.range i, min (D j ω) L
    have hMono : Monotone G := renewalEpoch_mono (D := fun j p => min (D j p) L)
      (fun i => le_min (hω.1 i) hL)
    have hSum : G (P ω) ≤ t :=
      (Finset.sum_le_sum (fun i _ => min_le_left (D i ω) L)).trans hω.2.1
    change G (min (P ω + 1) n) ≤ t + L
    calc
      _ ≤ G (P ω + 1) := hMono (min_le_left _ _)
      _ = G (P ω) + min (D (P ω) ω) L := Finset.sum_range_succ ..
      _ ≤ _ := add_le_add hSum (min_le_right _ _)
  simpa using integral_mono_ae hInt (integrable_const (t + L)) hUpper

private theorem renewal_lower_overshoot_bound (D : ℕ → Ω → ℝ) (P : Ω → ℕ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ) (hP : Measurable P)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (t : ℝ) (ht : 0 ≤ t)
    (hBracket : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ tubeRenewalEpoch D (P ω) ω ≤ t ∧
      t < tubeRenewalEpoch D (P ω + 1) ω)
    (hInt : Integrable (fun ω => (P ω : ℝ) + 1) μ) :
    t / (∫ ω, D 0 ω ∂μ) ≤ ∫ ω, (P ω : ℝ) + 1 ∂μ := by
  let f (n : ℕ) (ω : Ω) := if P ω + 1 ≤ n then t else 0
  have hMeas (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable (fun k : ℕ => if k + 1 ≤ n then t else 0)).comp hP
  have hBound (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ t := by
    by_cases h : P ω + 1 ≤ n
    · simp only [f, ite_eq_left h, Real.norm_of_nonneg ht, le_refl]
    · simp only [f, ite_eq_right h, norm_zero, ht]
  have hfInt (n : ℕ) : Integrable (f n) μ :=
    (integrable_const t).mono' (hMeas n).aestronglyMeasurable (.of_forall (hBound n))
  have hTendsto : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 t) := by
    have hPoint (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 t) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (P ω + 1)] with n hn
      simp only [f, ite_eq_left hn]
    simpa only [integral_const, probReal_univ, one_smul] using
      tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ : Ω => t) (fun _ => t)
      (fun n => (hMeas n).aestronglyMeasurable) (integrable_const t)
      (fun n => .of_forall (hBound n)) (.of_forall hPoint)
  apply (div_le_iff₀ hm).mpr
  apply le_of_tendsto' hTendsto
  intro n
  obtain ⟨hSumInt, hWald⟩ := renewal_bounded_wald D P hDm hDi id measurable_id _ t n
    (fun i => (hDid i).integrable_iff.mpr hD) (fun i => (hDid i).integral_eq) hBracket
  have hBelow : f n ≤ᵐ[μ] fun ω => tubeRenewalEpoch D (min (P ω + 1) n) ω := by
    filter_upwards [hBracket] with ω hω
    by_cases hn : P ω + 1 ≤ n
    · simpa only [f, ite_eq_left hn, min_eq_left hn] using hω.2.2.le
    · simpa only [f, ite_eq_right hn, tubeRenewalEpoch] using
        Finset.sum_nonneg (s := Finset.range (min (P ω + 1) n)) (fun i _ => hω.1 i)
  have hClipInt : Integrable (fun ω => ((min (P ω + 1) n : ℕ) : ℝ)) μ := by
    refine hInt.mono' ((measurable_of_countable (fun k : ℕ => ((min (k + 1) n : ℕ) : ℝ))).comp
      hP).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast min_le_left (P ω + 1) n
  have hClip : (∫ ω, ((min (P ω + 1) n : ℕ) : ℝ) ∂μ) ≤ ∫ ω, (P ω : ℝ) + 1 ∂μ :=
    integral_mono hClipInt hInt (fun ω => by exact_mod_cast min_le_left (P ω + 1) n)
  have hInequality := integral_mono_ae (hfInt n) hSumInt hBelow
  change (∫ ω, f n ω ∂μ) ≤ ∫ ω, ∑ i ∈ Finset.range (min (P ω + 1) n), id (D i ω) ∂μ at hInequality
  rw [hWald] at hInequality
  exact hInequality.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hClip hm.le)

omit [IsProbabilityMeasure μ] in
private theorem renewal_cap_mean_limit (D : Ω → ℝ) (hDm : Measurable D)
    (hD : Integrable D μ) (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ D ω) :
    Tendsto (fun n : ℕ => ∫ ω, min (D ω) n ∂μ) atTop (𝓝 (∫ ω, D ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence D
    (fun n => (hDm.min measurable_const).aestronglyMeasurable) hD ?_ ?_
  · intro n
    filter_upwards [hNonneg] with ω hω
    rw [Real.norm_of_nonneg (le_min hω (Nat.cast_nonneg n))]
    exact min_le_left _ _
  · exact .of_forall fun ω => by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D ω))] with n hn
      exact (min_eq_left hn).symm

omit [IsProbabilityMeasure μ] in
/-- The first strict crossing defines a measurable completed count. Almost surely the
renewal epochs diverge, so this count brackets every nonnegative time, including ties. -/
theorem exists_tube_renewal_count_finite_mean (D : ℕ → Ω → ℝ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hNonneg : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ D i ω) :
    ∃ P : ℝ → Ω → ℕ, (∀ t, Measurable (P t)) ∧
      (∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
        tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω) := by
  let Y (n : ℕ) := tubeRenewalEpoch D (n + 1)
  let H (t : ℝ) := hittingAfter Y (Ioi t) 0
  let P (t : ℝ) (ω : Ω) := (H t ω).untopA
  have hMeas (t : ℝ) : Measurable (P t) := by
    let F := Filtration.const ℕ (‹MeasurableSpace Ω›) le_rfl
    have hAdapted : Adapted F Y := fun n => renewalEpoch_measurable hDm (n + 1)
    have hStop : IsStoppingTime F (H t) := hAdapted.isStoppingTime_hittingAfter measurableSet_Ioi
    have hH : Measurable (H t) := measurable_to_countable' fun n => by
      cases n with
      | top =>
        have hTopSet : H t ⁻¹' {⊤} = (⋃ n : ℕ, {ω | H t ω = (n : WithTop ℕ)})ᶜ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
          constructor
          · rintro h ⟨n, hn⟩
            exact WithTop.coe_ne_top (hn.symm.trans h)
          · intro h
            by_contra hne
            obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
            exact h ⟨n, hn.symm⟩
        have hTopMeas : MeasurableSet (H t ⁻¹' {⊤}) := by
          rw [hTopSet]
          exact .compl (.iUnion fun n => hStop.measurableSet_eq_of_countable n)
        exact hTopMeas
      | coe n => exact hStop.measurableSet_eq_of_countable n
    exact (measurable_of_countable (fun k : WithTop ℕ => k.untopA)).comp hH
  refine ⟨P, hMeas, ?_⟩
  have hSLLN := strong_law_ae_real D hD (fun _ _ h => hDi.indepFun h) hDid
  filter_upwards [hSLLN, hNonneg] with ω hAvg hω
  refine ⟨hω, fun t ht => ?_⟩
  let b := (∫ ω, D 0 ω ∂μ) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbLt : b < ∫ ω, D 0 ω ∂μ := by dsimp [b]; linarith
  have hSlope : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ≤ tubeRenewalEpoch D n ω := by
    filter_upwards [hAvg.eventually (lt_mem_nhds hbLt), eventually_gt_atTop (0 : ℕ)] with n hn hnPos
    exact (le_div_iff₀ (by exact_mod_cast hnPos : (0 : ℝ) < n)).mp hn.le
  have hGrow : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).2 tendsto_natCast_atTop_atTop
  have hEpoch := tendsto_atTop_mono' atTop hSlope hGrow
  obtain ⟨k, hk, hkPos⟩ := ((hEpoch.eventually (eventually_gt_atTop t)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have hExists : ∃ n : ℕ, 0 ≤ n ∧ Y n ω ∈ Ioi t := by
    exact ⟨k - 1, Nat.zero_le _, by simpa only [Y, mem_Ioi, Nat.sub_add_cancel hkPos] using hk⟩
  have hHit : Y (P t ω) ω ∈ Ioi t := hittingAfter_mem_set hExists
  have hHtop : H t ω ≠ ⊤ := by
    obtain ⟨j, hj, hs⟩ := hExists
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem hj hs)
  refine ⟨?_, hHit⟩
  by_cases hZero : P t ω = 0
  · simpa [hZero, tubeRenewalEpoch] using ht
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hZero
    have hBefore : (j : WithTop ℕ) < H t ω := by
      apply (WithTop.lt_untopA_iff hHtop).mp
      change j < P t ω
      rw [hj]
      exact Nat.lt_succ_self j
    have hMiss : Y j ω ∉ Ioi t := notMem_of_lt_hittingAfter (n := 0) hBefore (Nat.zero_le j)
    simpa only [hj, Y, mem_Ioi, not_lt] using hMiss


/-- The expected completed count is finite at every nonnegative time and grows at reciprocal
mean rate. The supplied count is characterized by the last completed and first later epoch. -/
theorem tube_mean_renewal_count_finite_mean (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hP : ∀ t, Measurable (P t))
    (hClock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => (P t ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => (∫ ω, (P t ω : ℝ) ∂μ) / t) atTop
        (𝓝 (1 / (∫ ω, D 0 ω ∂μ))) := by
  let m := ∫ ω, D 0 ω ∂μ
  let cap (n : ℕ) := ∫ ω, min (D 0 ω) n ∂μ
  let avg (t : ℝ) := ∫ ω, (P t ω : ℝ) ∂μ
  have hCapLim : Tendsto cap atTop (𝓝 m) := renewal_cap_mean_limit (D 0) (hDm 0) hD
    (hClock.mono fun ω hω => hω.1 0)
  have hCapPos := hCapLim.eventually (lt_mem_nhds hm)
  have hBracket (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω :=
    hClock.mono fun _ hω => ⟨hω.1, hω.2 t ht⟩
  have hUpper (n : ℕ) (hn : 0 < cap n) (t : ℝ) (ht : 0 ≤ t) :=
    renewal_cap_overshoot_bound D (P t) hDm hDi (hP t) hDid hD t n
      (Nat.cast_nonneg n) hn (hBracket t ht)
  obtain ⟨n, hn⟩ := hCapPos.exists
  have hIntτ (t : ℝ) (ht : 0 ≤ t) := (hUpper n hn t ht).1
  have hInt (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω => (P t ω : ℝ)) μ := by
    refine ((hIntτ t ht).sub (integrable_const (1 : ℝ))).congr (.of_forall fun ω => ?_)
    change (P t ω : ℝ) + 1 - 1 = (P t ω : ℝ)
    exact add_sub_cancel_right _ _
  have hAvgτ (t : ℝ) (ht : 0 ≤ t) : (∫ ω, (P t ω : ℝ) + 1 ∂μ) = avg t + 1 := by
    rw [integral_add (hInt t ht) (integrable_const 1)]
    simp [avg]
  refine ⟨hInt, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    have hLim : Tendsto (fun t : ℝ => 1 / m - t⁻¹) atTop (𝓝 (1 / m)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / m)).sub tendsto_inv_atTop_zero
    filter_upwards [hLim.eventually (lt_mem_nhds ha), eventually_gt_atTop (0 : ℝ)] with t hA ht
    apply hA.trans_le
    have hLow := renewal_lower_overshoot_bound D (P t) hDm hDi (hP t) hDid hD hm t ht.le
      (hBracket t ht.le) (hIntτ t ht.le)
    rw [hAvgτ t ht.le] at hLow
    change t / m ≤ avg t + 1 at hLow
    have hIneq := div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hLow) ht.le
    convert hIneq using 1
    field_simp [ht.ne', show m ≠ 0 from hm.ne']
  · intro b hb
    have hRecip : Tendsto (fun n => 1 / cap n) atTop (𝓝 (1 / m)) :=
      tendsto_const_nhds.div hCapLim hm.ne'
    obtain ⟨k, hk, hkLt⟩ := (hCapPos.and (hRecip.eventually (gt_mem_nhds hb))).exists
    have hkTerm : Tendsto (fun t : ℝ => (1 + (k : ℝ) * t⁻¹) / cap k) atTop (𝓝 (1 / cap k)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (k : ℝ))).div_const (cap k)
    filter_upwards [hkTerm.eventually (gt_mem_nhds hkLt), eventually_gt_atTop (0 : ℝ)] with t hB ht
    apply lt_of_le_of_lt _ hB
    have hHi := (hUpper k hk t ht.le).2
    rw [hAvgτ t ht.le] at hHi
    calc
      avg t / t ≤ ((t + k) / cap k) / t := by
        apply div_le_div_of_nonneg_right _ ht.le
        linarith
      _ = _ := by field_simp [ht.ne', hk.ne']

/-- For independent centered steps on a separate probability space, the coordinate net
mean-square displacement has the renewal diffusivity without a positive lower bound on waits. -/
theorem tube_net_diffusivity_finite_mean {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (D : ℕ → Ω → ℝ) (P : ℝ → Ω → ℕ) (X : ℕ → Ξ → ℝ) (v : ℝ)
    (hDm : ∀ i, Measurable (D i)) (hDi : iIndepFun D μ)
    (hDid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hD : Integrable (D 0) μ)
    (hm : 0 < ∫ ω, D 0 ω ∂μ) (hP : ∀ t, Measurable (P t))
    (hClock : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ D i ω) ∧ ∀ t : ℝ, 0 ≤ t →
      tubeRenewalEpoch D (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch D (P t ω + 1) ω)
    (hX : ∀ i, MemLp (X i) 2 ν) (hXi : Pairwise ((· ⟂ᵢ[ν] ·) on X))
    (hMean : ∀ i, (∫ ξ, X i ξ ∂ν) = 0) (hVar : ∀ i, (∫ ξ, (X i ξ) ^ 2 ∂ν) = v) :
    Tendsto (fun t : ℝ => tubeNetMSD μ ν P X t / (2 * t)) atTop
      (𝓝 (v / (2 * ∫ ω, D 0 ω ∂μ))) := by
  have h := (tube_mean_renewal_count_finite_mean D P hDm hDi hDid hD hm hP hClock).2.const_mul (v / 2)
  have hValue : (v / 2) * (1 / (∫ ω, D 0 ω ∂μ)) = v / (2 * ∫ ω, D 0 ω ∂μ) := by
    field_simp [hm.ne']
  rw [hValue] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold tubeNetMSD
  simp_rw [tube_step_sum_sq X v hX hXi hMean hVar, integral_mul_const]
  field_simp [ht.ne']

end Coelestis.SoftMatter
