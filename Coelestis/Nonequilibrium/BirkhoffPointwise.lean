import Mathlib

/-!
# NE-17 · Pointwise Birkhoff theorem for a real integrable observable

On a finite measure space, subtract the conditional expectation on the invariant
σ-algebra. For any positive drift penalty, the set where the penalized partial
sums are unbounded above is invariant. Mathlib's maximal ergodic inequality
restricted to that set forces it to be null. Apply this to both signs and
a countable family of penalties. No invertibility or ergodicity is needed.
-/

open MeasureTheory MeasurableSpace Filter
open scoped Topology
set_option autoImplicit false

namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Ω → Ω} {g : Ω → ℝ}

private lemma drift_bounded (hT : MeasurePreserving T μ μ)
    (hg : Integrable g μ) (hm : Measurable g)
    (hz : ∀ s, MeasurableSet[invariants T] s → ∫ x in s, g x ∂μ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n, birkhoffSum T g n x - n * ε ≤ k := by
  let u := g - fun _ => ε
  let s := {x | ∀ k : ℕ, ∃ n, (k : ℝ) < birkhoffSum T u n x}
  have hu : Measurable u := hm.sub measurable_const
  have hs : MeasurableSet s := by
    have hsum (n : ℕ) : Measurable (birkhoffSum T u n) := by
      unfold birkhoffSum
      exact Finset.measurable_fun_sum _ fun i _ => hu.comp (hT.measurable.iterate i)
    simp only [s, Set.setOf_forall, Set.setOf_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (hsum n)
  have hi : T ⁻¹' s = s := by
    ext x
    change (∀ k : ℕ, ∃ n, (k : ℝ) < birkhoffSum T u n (T x)) ↔
      ∀ k : ℕ, ∃ n, (k : ℝ) < birkhoffSum T u n x
    constructor
    · intro h k
      obtain ⟨j,hj⟩ := exists_nat_gt ((k : ℝ) - u x)
      obtain ⟨n,hn⟩ := h j
      exact ⟨n+1, by rw [birkhoffSum_succ_apply']; linarith⟩
    · intro h k
      obtain ⟨j,hj⟩ := exists_nat_gt ((k : ℝ) + u x)
      obtain ⟨n,hn⟩ := h j
      cases n with
      | zero => rw [birkhoffSum_zero_apply] at hn; exact False.elim ((Nat.cast_nonneg j) |>.not_gt hn)
      | succ m => rw [birkhoffSum_succ_apply'] at hn; exact ⟨m, by linarith⟩
  have ht := hT.restrict_preimage hs
  rw [hi] at ht
  have hpos := setIntegral_birkhoffSumSup_nonneg (μ.restrict s) ht
    (show Integrable u (μ.restrict s) from (hg.sub (integrable_const ε)).integrableOn)
  have ha : ∀ᵐ x ∂μ.restrict s, x ∈ {x | 0 < birkhoffSumSup T u x} := by
    filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨n,hn⟩ := hx 0
    change 0 < birkhoffSumSup T u x
    rw [birkhoffSumSup, lt_iSup_iff]
    exact ⟨n, EReal.coe_pos.mpr (by simpa using hn)⟩
  have heq : (∫ x in {x | 0 < birkhoffSumSup T u x}, u x ∂(μ.restrict s)) =
      ∫ x, u x ∂(μ.restrict s) :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (ha.mono fun _ hx hn => (hn hx).elim)
  rw [heq] at hpos
  change 0 ≤ ∫ x in s, g x - ε ∂μ at hpos
  rw [integral_sub hg.integrableOn (integrable_const ε), hz s ⟨hs,hi⟩,
    setIntegral_const, smul_eq_mul] at hpos
  have hzero : μ s = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ s)).mp
    exact le_antisymm (le_of_not_gt fun h => by linarith [mul_pos h hε]) measureReal_nonneg
  have hnot : ∀ᵐ x ∂μ, x ∉ s := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hnot] with x hx
  change ¬ ∀ k : ℕ, ∃ n, (k : ℝ) < birkhoffSum T u n x at hx
  push Not at hx
  obtain ⟨k,hk⟩ := hx
  refine ⟨k, fun n => ?_⟩
  simpa only [u, birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul]
    using hk n

private lemma centered_upper (hT : MeasurePreserving T μ μ) (hg : Integrable g μ)
    (hz : ∀ s, MeasurableSet[invariants T] s → ∫ x in s, g x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, birkhoffAverage ℝ T g n x < δ := by
  let f := hg.aemeasurable.mk g
  have he : g =ᵐ[μ] f := hg.aemeasurable.ae_eq_mk
  have hf : Measurable f := hg.aemeasurable.measurable_mk
  have hfz (s) (hs : MeasurableSet[invariants T] s) : ∫ x in s, f x ∂μ = 0 :=
    (integral_congr_ae (ae_restrict_of_ae he.symm)).trans (hz s hs)
  have hb : ∀ᵐ x ∂μ, ∀ j : ℕ, ∃ k : ℕ, ∀ n : ℕ,
      birkhoffSum T f n x - n * (1 / ((j : ℝ) + 1)) ≤ k :=
    ae_all_iff.mpr (fun j : ℕ => drift_bounded hT (hg.congr he) hf hfz
      (1 / ((j : ℝ) + 1)) (by positivity))
  have heq : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffAverage ℝ T g n x = birkhoffAverage ℝ T f n x :=
    ae_all_iff.mpr (fun n : ℕ =>
      hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ he n)
  filter_upwards [hb, heq] with x hx hxf
  intro δ hδ
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k,hk⟩ := hx j
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr hj))
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn0
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [hxf n, birkhoffAverage, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hp]
  have hkn := (div_lt_iff₀ hp).mp hn
  linarith [hk n]

/-- Almost surely, the time averages equal the invariant conditional expectation
in the limit, for every finite measure and every real integrable observable. -/
theorem birkhoff_pointwise_condExp (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop
      (𝓝 ((μ[g | invariants T]) x)) := by
  let c := μ[g | invariants T]
  have hc : Integrable c μ := integrable_condExp
  have hi : c ∘ T = c := comp_eq_of_measurable_invariants
    (show Measurable[invariants T] c from stronglyMeasurable_condExp.measurable)
  have hz (s) (hs : MeasurableSet[invariants T] s) : ∫ x in s, (g - c) x ∂μ = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hg.integrableOn hc.integrableOn, show ∫ x in s, c x ∂μ = ∫ x in s, g x ∂μ
      from setIntegral_condExp (invariants_le T) hg hs, sub_self]
  have hneg (s) (hs : MeasurableSet[invariants T] s) : ∫ x in s, (-(g - c)) x ∂μ = 0 := by
    simp only [Pi.neg_apply, integral_neg, hz s hs, neg_zero]
  filter_upwards [centered_upper hT (hg.sub hc) hz,
    centered_upper hT (hg.sub hc).neg hneg] with x hu hl
  change Tendsto _ _ (𝓝 (c x))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hl _ (sub_pos.mpr ha), eventually_gt_atTop 0] with n hn hn0
    rw [birkhoffAverage_neg_apply, birkhoffAverage_sub_apply,
      birkhoffAverage_apply_of_comp_eq ℝ hi (n := n) (by exact_mod_cast hn0.ne')] at hn
    linarith
  · intro b hb
    filter_upwards [hu _ (sub_pos.mpr hb), eventually_gt_atTop 0] with n hn hn0
    rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hi (n := n)
      (by exact_mod_cast hn0.ne')] at hn
    linarith

end Coelestis.Nonequilibrium
