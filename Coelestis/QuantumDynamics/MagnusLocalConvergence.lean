import Coelestis.QuantumDynamics.DysonAbsoluteConvergence
import Mathlib.Analysis.Normed.Algebra.Logarithm

/-!
# Noncommuting local Magnus convergence (QD-11)

At fixed observation time, introduce a complex coupling multiplying the generator.
The coefficients of the logarithm of the Dyson series are defined by composing
the logarithm and Dyson power series. Absolute convergence follows when the
coupling magnitude times the integrated generator norm is below `log 2`.
The factorial Dyson majorant gives a geometric majorant after summing over
all compositions of the coefficient degrees. See Blanes, Casas, Oteo and Ros
(2009), §2.7.2 and §2.7.3, doi:10.1016/j.physrep.2008.11.001.
The larger operator-norm convergence bound π and the time-dependent
differential equation for the summed evolution are outside this module.
-/

namespace Coelestis.QuantumDynamics

set_option autoImplicit false

open scoped ENNReal NNReal Nat
open FormalMultilinearSeries MeasureTheory Filter Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [CompleteSpace B] [NormOneClass B]

/-- The integrated norm of the continuous generator from zero to the observation time. -/
noncomputable def magnusIntegratedNorm (A : ℝ → B) (t : ℝ) : ℝ :=
  ∫ s in 0..t, ‖A s‖

omit [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B] in
private theorem magnusIntegratedNorm_nonneg (A : ℝ → B) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ magnusIntegratedNorm A t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)

omit [CompleteSpace B] in
/-- The factorial majorant for an ordered Dyson coefficient uses the integral
of the instantaneous norm. -/
theorem dysonOrderedTerm_norm_le_integrated (A : ℝ → B) (hA : Continuous A) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖dysonOrderedTerm A n t‖ ≤ magnusIntegratedNorm A t ^ n / (n ! : ℝ) := by
  induction n generalizing t with
  | zero => simp [dysonOrderedTerm]
  | succ n ih =>
    let L := magnusIntegratedNorm A
    have hDL (s : ℝ) : HasDerivAt L ‖A s‖ s :=
      intervalIntegral.integral_hasDerivAt_right (hA.norm.intervalIntegrable _ _)
        hA.norm.aestronglyMeasurable.stronglyMeasurableAtFilter hA.norm.continuousAt
    have hL : Continuous L := continuous_iff_continuousAt.mpr fun s => (hDL s).continuousAt
    have hC : Continuous (fun s => ‖A s‖ * (L s ^ n / (n ! : ℝ))) :=
      hA.norm.mul ((hL.pow _).div_const _)
    rw [dysonOrderedTerm]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_
      (hC.intervalIntegrable 0 t)).trans_eq ?_
    · filter_upwards with s hs
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih s hs.1.le) (norm_nonneg _))
    · have hD (s : ℝ) :
          HasDerivAt (fun u => L u ^ (n + 1) / ((n + 1)! : ℝ))
            (‖A s‖ * (L s ^ n / (n ! : ℝ))) s := by
        apply (((hDL s).pow (n + 1)).div_const _).congr_deriv
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
        have hn : (n ! : ℝ) ≠ 0 := by positivity
        have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      simpa [L, magnusIntegratedNorm, zero_pow (Nat.succ_ne_zero n)] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
          (hC.intervalIntegrable 0 t)

/-- The power series of the ordered evolution in a scalar coupling, with its
constant term removed. -/
noncomputable def dysonCouplingIncrement (A : ℝ → B) (t : ℝ) :
    FormalMultilinearSeries ℂ ℂ B := fun n =>
  ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (if n = 0 then 0 else dysonOrderedTerm A n t)

/-- The Magnus expansion as the formal logarithm of the ordered series. -/
noncomputable def magnusCouplingSeries (A : ℝ → B) (t : ℝ) :
    FormalMultilinearSeries ℂ ℂ B :=
  (NormedSpace.logSeries ℂ B).comp (dysonCouplingIncrement A t)

private theorem tsum_prod_fin (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' v : Fin k → ℕ, ∏ j, f (v j)) = (∑' j, f j) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, pow_succ']

private def compositionWord : (Σ n, Composition n) → (Σ k : ℕ, Fin k → ℕ) :=
  fun ⟨_, c⟩ => ⟨c.length, fun i => c.blocksFun i - 1⟩

private theorem compositionWord_injective : Function.Injective compositionWord := by
  rintro ⟨n, c⟩ ⟨m, d⟩ h
  have hlist : c.blocks = d.blocks := by
    rw [← c.ofFn_blocksFun, ← d.ofFn_blocksFun]
    have hwords := congrArg (fun w : Σ k : ℕ, Fin k → ℕ =>
      List.ofFn fun i => w.2 i + 1) h
    simpa only [compositionWord, Nat.sub_add_cancel (c.one_le_blocksFun _),
      Nat.sub_add_cancel (d.one_le_blocksFun _)] using hwords
  have hm : n = m := by rw [← c.blocks_sum, ← d.blocks_sum, hlist]
  subst m
  exact congrArg (Sigma.mk n) (Composition.ext hlist)

private theorem majorant_tsum_eq (x : ℝ) (hx : 0 ≤ x) :
    ∑' j : ℕ, ENNReal.ofReal (x ^ (j + 1) / ((j + 1)! : ℝ)) =
      ENNReal.ofReal (Real.exp x - 1) := by
  have hExp : HasSum (fun j : ℕ => x ^ j / (j ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hTail : HasSum (fun j : ℕ => x ^ (j + 1) / ((j + 1)! : ℝ)) (Real.exp x - 1) := by
    apply (hasSum_nat_add_iff (f := fun j : ℕ => x ^ j / (j ! : ℝ)) 1).2
    simpa using hExp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hTail.summable, hTail.tsum_eq]

omit [CompleteSpace B] in
private theorem norm_logSeries_le_one (n : ℕ) :
    ‖NormedSpace.logSeries ℂ B n‖ ≤ 1 := by
  rw [NormedSpace.logSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)

private theorem compositionMajorant_ne_top (f : ℕ → ℝ≥0∞) (hf : (∑' j, f j) < 1) :
    (∑' i : Σ n, Composition n, ∏ j : Fin i.2.length, f (i.2.blocksFun j - 1)) ≠ ∞ := by
  have hBound : (∑' i : Σ n, Composition n, ∏ j : Fin i.2.length,
      f (i.2.blocksFun j - 1)) ≤ (1 - ∑' j, f j)⁻¹ := calc
    _ ≤ ∑' w : Σ k : ℕ, Fin k → ℕ, ∏ j : Fin w.1, f (w.2 j) :=
      tsum_comp_le_tsum_of_injective compositionWord_injective _
    _ = ∑' k : ℕ, ∑' v : Fin k → ℕ, ∏ j, f (v j) := tsum_sigma' _
    _ = ∑' k : ℕ, (∑' j, f j) ^ k := tsum_congr (tsum_prod_fin f)
    _ = _ := ENNReal.tsum_geometric _
  exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hf).ne') hBound

omit [CompleteSpace B] in
private theorem norm_weightedComposition_le (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (n : ℕ) (c : Composition n) :
    ‖(NormedSpace.logSeries ℂ B).compAlongComposition (dysonCouplingIncrement A t) c‖ *
        (r : ℝ) ^ n ≤
      ∏ j, ((r : ℝ) * magnusIntegratedNorm A t) ^ c.blocksFun j / ((c.blocksFun j)! : ℝ) := by
  let p := dysonCouplingIncrement A t
  let q := NormedSpace.logSeries ℂ B
  let x : ℝ := r * magnusIntegratedNorm A t
  have hq : ‖q c.length‖ ≤ 1 := norm_logSeries_le_one _
  have hp (k : ℕ) (hk : 0 < k) :
      ‖p k‖ ≤ magnusIntegratedNorm A t ^ k / (k ! : ℝ) := by
    simpa [p, dysonCouplingIncrement, hk.ne'] using
      dysonOrderedTerm_norm_le_integrated A hA k t ht
  change ‖q.compAlongComposition p c‖ * (r : ℝ) ^ n ≤ ∏ j, x ^ _ / _
  calc
    _ ≤ (∏ j, ‖p (c.blocksFun j)‖) * (r : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (q.compAlongComposition_norm p c).trans (by
        simpa using mul_le_mul_of_nonneg_right hq
          (by positivity : 0 ≤ ∏ j, ‖p (c.blocksFun j)‖))
    _ = ∏ j, (‖p (c.blocksFun j)‖ * (r : ℝ) ^ c.blocksFun j) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, c.sum_blocksFun]
    _ ≤ ∏ j, x ^ c.blocksFun j / ((c.blocksFun j)! : ℝ) := by
      gcongr with j
      rw [show x = (r : ℝ) * magnusIntegratedNorm A t from rfl, mul_pow]
      calc
        _ ≤ (magnusIntegratedNorm A t ^ c.blocksFun j / ((c.blocksFun j)! : ℝ)) *
            (r : ℝ) ^ c.blocksFun j :=
          mul_le_mul_of_nonneg_right (hp _ (c.one_le_blocksFun j)) (by positivity)
        _ = _ := by ring

omit [CompleteSpace B] in
/-- The absolute Magnus convergence radius contains every nonnegative coupling
radius whose product with the integrated generator norm is below `log 2`. -/
theorem magnusCouplingSeries_radius_ge (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius := by
  let p := dysonCouplingIncrement A t
  let q := NormedSpace.logSeries ℂ B
  let x : ℝ := r * magnusIntegratedNorm A t
  have hx : 0 ≤ x := mul_nonneg r.coe_nonneg (magnusIntegratedNorm_nonneg A ht)
  let f : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (x ^ (j + 1) / ((j + 1)! : ℝ))
  have hsmall : (∑' j, f j) < 1 := by
    rw [majorant_tsum_eq x hx]
    exact ENNReal.ofReal_lt_one.2 (by
      have := Real.exp_lt_exp.mpr hr
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
      linarith)
  change (r : ℝ≥0∞) ≤ (q.comp p).radius
  apply q.le_comp_radius_of_summable p
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  apply ne_top_of_le_ne_top (compositionMajorant_ne_top f hsmall)
  apply tsum_le_tsum
  rintro ⟨n, c⟩
  have hpart := norm_weightedComposition_le A hA t ht r n c
  simp only [f, Nat.sub_add_cancel (c.one_le_blocksFun _)]
  have hNonneg (j : Fin c.length) (_ : j ∈ Finset.univ) :
      0 ≤ x ^ c.blocksFun j / ((c.blocksFun j)! : ℝ) := by positivity
  rw [← ENNReal.ofReal_prod_of_nonneg hNonneg, ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal hpart

omit [CompleteSpace B] in
private theorem dysonCouplingIncrement_radius_eq_top (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) :
    (dysonCouplingIncrement A t).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((r : ℝ) * magnusIntegratedNorm A t))
  rw [dysonCouplingIncrement, ContinuousMultilinearMap.norm_mkPiRing]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, mul_pow]
    calc
      _ ≤ (magnusIntegratedNorm A t ^ n / (n ! : ℝ)) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (dysonOrderedTerm_norm_le_integrated A hA n t ht)
          (by positivity)
      _ = _ := by ring

omit [CompleteSpace B] in
private theorem logSeries_radius_ge_one :
    (1 : ℝ≥0∞) ≤ (NormedSpace.logSeries ℂ B).radius := by
  apply (NormedSpace.logSeries ℂ B).le_radius_of_bound 1 (r := 1)
  simpa using norm_logSeries_le_one (B := B)

omit [CompleteSpace B] [NormOneClass B] in
private theorem logSeries_sum_eq (x : B) :
    (NormedSpace.logSeries ℂ B).sum x = NormedSpace.log (1 + x) := by
  simp [NormedSpace.log_eq_logSeries_sum ℂ, add_comm (1 : B) x]

/-- The formal Magnus series is the Taylor expansion of the logarithm of the
ordered Dyson series in a neighborhood of zero coupling. -/
theorem hasFPowerSeriesAt_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) :
    HasFPowerSeriesAt (fun z => NormedSpace.log (1 + (dysonCouplingIncrement A t).sum z))
      (magnusCouplingSeries A t) 0 := by
  let p := dysonCouplingIncrement A t
  let q := NormedSpace.logSeries ℂ B
  have hp := (p.hasFPowerSeriesOnBall
    (by rw [show p.radius = ∞ from dysonCouplingIncrement_radius_eq_top A hA t ht]; exact ENNReal.zero_lt_top)).hasFPowerSeriesAt
  have hp0 : p.sum 0 = 0 := by
    rw [FormalMultilinearSeries.sum]
    refine (tsum_congr (g := fun _ => (0 : B)) fun n => ?_).trans tsum_zero
    by_cases hn : n = 0 <;>
      simp [p, dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply, hn]
  have hq := (q.hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (logSeries_radius_ge_one (B := B)))).hasFPowerSeriesAt
  rw [← hp0] at hq
  simpa only [Function.comp_def, logSeries_sum_eq, p, q, magnusCouplingSeries] using hq.comp hp

omit [CompleteSpace B] in
/-- Inside the `log 2` bound, the Magnus coefficients are absolutely summable. -/
theorem summable_norm_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ)
    (hz : ‖z‖ * magnusIntegratedNorm A t < Real.log 2) :
    Summable fun n => ‖magnusCouplingSeries A t n (fun _ => z)‖ := by
  have hC : Continuous (fun a : ℝ => a * magnusIntegratedNorm A t) :=
    continuous_id.mul continuous_const
  have hOpen := (isOpen_Iio (a := Real.log 2)).preimage hC
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen ‖z‖ hz
  let r := ‖z‖ + ε / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hMem : r ∈ Metric.ball ‖z‖ ε := by
    change |r - ‖z‖| < ε
    rw [abs_of_pos (sub_pos.mpr hzr)]
    dsimp only [r]
    linarith
  have hr : r * magnusIntegratedNorm A t < Real.log 2 := hBall hMem
  let R : ℝ≥0 := ⟨r, (norm_nonneg z).trans hzr.le⟩
  have hR := magnusCouplingSeries_radius_ge A hA t ht R hr
  apply (magnusCouplingSeries A t).summable_norm_apply
  rw [mem_eball_zero_iff]
  exact (ENNReal.coe_lt_coe.mpr hzr).trans_le hR

omit [CompleteSpace B] in
private theorem norm_dysonCouplingIncrement_sum_le (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    ‖(dysonCouplingIncrement A t).sum z‖ ≤
      Real.exp (‖z‖ * magnusIntegratedNorm A t) - 1 := by
  let x := ‖z‖ * magnusIntegratedNorm A t
  let p := dysonCouplingIncrement A t
  let majorant : ℕ → ℝ := fun n => if n = 0 then 0 else x ^ n / (n ! : ℝ)
  have hExp : HasSum (fun j : ℕ => x ^ j / (j ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hTail : HasSum majorant (Real.exp x - 1) := by
    have hShift : HasSum (fun n => majorant (n + 1)) (Real.exp x - 1) := by
      have h := (hasSum_nat_add_iff (f := fun j : ℕ => x ^ j / (j ! : ℝ))
        (g := Real.exp x - 1) 1).2 (by simpa using hExp)
      simpa only [majorant, Nat.succ_ne_zero, ↓reduceIte] using h
    simpa only [Finset.sum_range_one, majorant, ↓reduceIte, add_zero] using
      (hasSum_nat_add_iff (f := majorant) 1).1 hShift
  have hpoint (n : ℕ) : ‖p n (fun _ => z)‖ ≤ majorant n := by
    by_cases hn : n = 0
    · simp [p, dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply, majorant, hn]
    · simp only [p, dysonCouplingIncrement, ContinuousMultilinearMap.mkPiRing_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn, ↓reduceIte, norm_smul, norm_pow,
        majorant]
      refine (mul_le_mul_of_nonneg_left (dysonOrderedTerm_norm_le_integrated A hA n t ht)
        (by positivity)).trans_eq ?_
      dsimp [x]
      rw [mul_pow]
      ring
  have hSummable := p.summable_norm_apply (x := z) (by
    rw [show p.radius = ∞ from dysonCouplingIncrement_radius_eq_top A hA t ht]
    exact Metric.mem_eball.mpr (edist_lt_top _ _))
  exact (norm_tsum_le_tsum_norm hSummable).trans
    ((hSummable.tsum_le_tsum hpoint hTail.summable).trans_eq hTail.tsum_eq)

/-- The convergent Magnus series sums to the logarithm of the ordered Dyson
series throughout every positive disk satisfying the `log 2` bound. -/
theorem hasFPowerSeriesOnBall_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (hrPos : 0 < r)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2) :
    HasFPowerSeriesOnBall (fun z => NormedSpace.log (1 + (dysonCouplingIncrement A t).sum z))
      (magnusCouplingSeries A t) 0 r := by
  let p := dysonCouplingIncrement A t
  let q := NormedSpace.logSeries ℂ B
  let m := magnusCouplingSeries A t
  have hrM := magnusCouplingSeries_radius_ge A hA t ht r hr
  have hrPos' : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr hrPos
  have hm := (m.hasFPowerSeriesOnBall (hrPos'.trans_le hrM)).mono hrPos' hrM
  have hpR : p.radius = ∞ := dysonCouplingIncrement_radius_eq_top A hA t ht
  have hp := (p.hasFPowerSeriesOnBall (hpR ▸ ENNReal.zero_lt_top)).analyticOnNhd
  have hqR : (1 : ℝ≥0∞) ≤ q.radius := logSeries_radius_ge_one
  have hq := (q.hasFPowerSeriesOnBall (zero_lt_one.trans_le hqR)).analyticOnNhd
  have hMaps : Set.MapsTo p.sum (Metric.eball (0 : ℂ) r) (Metric.eball (0 : B) q.radius) := by
    intro z hz
    have hzR : ‖z‖ ≤ (r : ℝ) := by
      rw [Metric.eball_coe, mem_ball_zero_iff] at hz
      exact hz.le
    have hLt : ‖z‖ * magnusIntegratedNorm A t < Real.log 2 :=
      (mul_le_mul_of_nonneg_right hzR (magnusIntegratedNorm_nonneg A ht)).trans_lt hr
    have hLtExp := Real.exp_lt_exp.mpr hLt
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hLtExp
    apply Metric.eball_subset_eball hqR
    rw [← ENNReal.coe_one, Metric.eball_coe, mem_ball_zero_iff, NNReal.coe_one]
    exact (norm_dysonCouplingIncrement_sum_le A hA t ht z).trans_lt (by linarith)
  have hpGe : (r : ℝ≥0∞) ≤ p.radius := by rw [hpR]; exact le_top
  have hComp := hq.comp (hp.mono (Metric.eball_subset_eball hpGe)) hMaps
  have hLocal : HasFPowerSeriesAt (q.sum ∘ p.sum) m 0 := by
    simpa only [Function.comp_def, logSeries_sum_eq, p, q, m] using
      hasFPowerSeriesAt_magnusCouplingSeries A hA t ht
  have hEq : (q.sum ∘ p.sum) =ᶠ[nhds 0] m.sum := by
    rcases hLocal with ⟨s, hs⟩
    exact Filter.eventually_of_mem (Metric.eball_mem_nhds _ hs.r_pos) fun z hz => by
      simpa only [zero_add] using hs.sum hz
  have hOn := hComp.eqOn_of_preconnected_of_eventuallyEq hm.analyticOnNhd
    (convex_eball (0 : ℂ) (r : ℝ≥0∞)).isPreconnected (Metric.mem_eball_self hrPos') hEq
  refine ⟨hrM, hrPos', fun {z} hz => ?_⟩
  have hEqz := hOn hz
  change (NormedSpace.logSeries ℂ B).sum (p.sum z) = m.sum z at hEqz
  rw [logSeries_sum_eq] at hEqz
  simpa only [zero_add, ← hEqz, p, m] using hm.hasSum hz

omit [CompleteSpace B] [NormOneClass B] in
/-- The linear coefficient of the logarithm retains the first ordered integral. -/
theorem magnusCouplingSeries_first (A : ℝ → B) (t : ℝ) (z : ℂ) :
    magnusCouplingSeries A t 1 (fun _ => z) = z • (∫ s in 0..t, A s) := by
  rw [magnusCouplingSeries, FormalMultilinearSeries.comp_coeff_one,
    NormedSpace.logSeries_apply_eq]
  simp [dysonCouplingIncrement, dysonOrderedTerm, ContinuousMultilinearMap.mkPiRing_apply]

end Coelestis.QuantumDynamics
