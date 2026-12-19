import LandauDamping.Limit.SourceApproximation.CutoffConvergence
import LandauDamping.Limit.SourceApproximation.CutoffBound
import LandauDamping.Limit.SourceApproximation.WeightedConvergence

/-! # Polynomial weighted strong convergence of the cutoff -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Eventual hypotheses suffice for the interpolation argument; no regularity at inactive
regularization scales is needed. -/
theorem tendsto_weightedCoeffSq_sobolev_of_eventual_uniform_gevrey
    {E : Type*} {l : Filter E} {a : E → CoeffIndex d d → ℂ} {q mu s B : ℝ}
    (hq : 0 ≤ q) (hmu : 0 < mu) (hs : 0 < s)
    (hdata : ∀ᶠ i in l, AEStronglyMeasurable (a i) (coeffMeasure d d) ∧
      weightedCoeffSq (sobolevWeight 0) (a i) ≠ ⊤ ∧
      weightedCoeffSq (sobolevGevreyWeight 0 mu s) (a i) ≠ ⊤ ∧
      (weightedCoeffSq (sobolevGevreyWeight 0 mu s) (a i)).toReal ≤ B)
    (hzero : Filter.Tendsto (fun i => (weightedCoeffSq (sobolevWeight 0) (a i)).toReal)
      l (𝓝 0)) :
    Filter.Tendsto (fun i => (weightedCoeffSq (sobolevWeight q) (a i)).toReal) l (𝓝 0) := by
  have hmajor : Filter.Tendsto (fun i =>
      polyGevAbsorbConst q (mu / 2) s ^ 2 *
        ((weightedCoeffSq (sobolevWeight 0) (a i)).toReal ^ (1 / 2 : ℝ) *
          B ^ (1 / 2 : ℝ))) l (𝓝 0) := by
    convert ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto.comp hzero).const_mul
        (polyGevAbsorbConst q (mu / 2) s ^ 2 * B ^ (1 / 2 : ℝ)) using 1 <;>
      simp [mul_assoc, mul_left_comm, mul_comm]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hmajor
  filter_upwards [hdata] with i hi
  refine (weightedCoeffSq_sobolev_le_geometricMean hq hmu hs hi.1 hi.2.1 hi.2.2.1).trans ?_
  gcongr
  exact hi.2.2.2

theorem aestronglyMeasurable_Jeps_of_memLp {eps : ℝ} (heps : 0 < eps)
    (a : MixedCoeffField d d) (ha : ∀ k, MemLp (a k) 2 volume)
    (hfin : weightedCoeffSq (fun _ _ => 1) (mixedCoeffUncurry a) ≠ ⊤) :
    AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps a)) (coeffMeasure d d) := by
  have hL2 : MixedCoeffL2 a := lt_top_iff_ne_top.mpr hfin
  apply Measurable.aestronglyMeasurable
  apply measurable_from_prod_countable_right
  intro k
  change Measurable (fun eta => (Pieps eps k : ℂ) *
    ∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a k xi)
  exact (continuous_const.mul
    (continuous_convHeat heps a (fun k => (ha k).aestronglyMeasurable) hL2 k)).measurable

/-- The physical Gaussian/spatial cutoff converges at every fixed polynomial coefficient weight
from a positive-radius source Gevrey bound. -/
theorem tendsto_weightedCoeffSq_sobolev_Jeps_sub (P : LDParameters d)
    {q mu : ℝ} (hq : 0 ≤ q) (hmu : 0 < mu) (hmu1 : mu ≤ P.lam1)
    (a : MixedCoeffField d d)
    (hameas : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (ha : ∀ k, MemLp (a k) 2 volume)
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 mu P.s) (mixedCoeffUncurry a) ≠ ⊤) :
    Filter.Tendsto (fun eps => (weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (Jeps eps a - a))).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let W := sobolevGevreyWeight (d := d) (n := d) 0 mu P.s
  let A := weightedCoeffSq W (mixedCoeffUncurry a)
  let R : ℝ≥0∞ := 4 * (ENNReal.ofReal (sourceCutoffConst d P) ^ 2 * A + A)
  have hR : R ≠ ⊤ := by
    dsimp [R, A, W]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin, hfin⟩)
  have hweight : ∀ k eta, sobolevWeight (d := d) (n := d) 0 k eta ≤ W k eta := by
    intro k eta
    simp only [sobolevWeight_apply, Real.rpow_zero, W, sobolevGevreyWeight, one_mul]
    exact Real.one_le_exp (mul_nonneg hmu.le (Real.rpow_nonneg (mixedBracket_pos k eta).le _))
  have hfin0 : weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry a) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (weightedCoeffSq_mono_weight hweight _)
  have hw0 : (sobolevWeight 0 : MixedWeight d d) = fun _ _ => 1 := by
    funext k eta
    simp [sobolevWeight_apply]
  have hfinone : weightedCoeffSq (fun _ _ => 1) (mixedCoeffUncurry a) ≠ ⊤ := by
    simpa only [hw0] using hfin0
  have hzero : Filter.Tendsto (fun eps => (weightedCoeffSq (sobolevWeight 0)
      (mixedCoeffUncurry (Jeps eps a - a))).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
      (tendsto_weightedCoeffSq_Jeps_sub_one a ha hfinone)
    rw [hw0]
    exact h
  apply tendsto_weightedCoeffSq_sobolev_of_eventual_uniform_gevrey hq hmu (s_pos P)
    (B := R.toReal) ?_ hzero
  have hnear1 : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear1] with eps heps heps1
  have heps0 : 0 < eps := heps
  have hJmeas := aestronglyMeasurable_Jeps_of_memLp heps0 a ha hfinone
  have hdiff : AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps a - a))
      (coeffMeasure d d) := hJmeas.sub hameas
  have hbound : weightedCoeffSq W (mixedCoeffUncurry (Jeps eps a - a)) ≤ R := by
    have hadd := weightedCoeffSq_add_le (measurable_sobolevGevreyWeight 0 mu P.s)
      hJmeas hameas.neg
    rw [weightedCoeffSq_neg] at hadd
    change weightedCoeffSq W (mixedCoeffUncurry (Jeps eps a - a)) ≤
      4 * (weightedCoeffSq W (mixedCoeffUncurry (Jeps eps a)) + A) at hadd
    exact hadd.trans (mul_le_mul' le_rfl (add_le_add
      (weightedCoeffSq_source_Jeps_le P hmu.le hmu1 heps0 heps1.le a
        (fun k => (ha k).aestronglyMeasurable)) le_rfl))
  have hdiffG : weightedCoeffSq W (mixedCoeffUncurry (Jeps eps a - a)) ≠ ⊤ :=
    ne_top_of_le_ne_top hR hbound
  exact ⟨hdiff, ne_top_of_le_ne_top hdiffG (weightedCoeffSq_mono_weight hweight _),
    hdiffG, ENNReal.toReal_mono hR hbound⟩

/-- Summation over precisely the retained moment range gives the initial-data convergence used
by the varying-datum epsilon-limit constructor. -/
theorem tendsto_xlowNorm_Jeps_sub (P : LDParameters d)
    {q mu : ℝ} (hq : 0 ≤ q) (hmu : 0 < mu) (hmu1 : mu ≤ P.lam1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hmem : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      ∀ k, MemLp (b alpha k) 2 volume)
    (hfin : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s) (mixedCoeffUncurry (b alpha)) ≠ ⊤) :
    Filter.Tendsto (fun eps => xlowNorm P q
      (fun alpha => mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hterm : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      Filter.Tendsto (fun eps => Real.sqrt ((weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha))).toReal))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro alpha halpha
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_weightedCoeffSq_sobolev_Jeps_sub P hq hmu hmu1 (b alpha)
        (hmeas alpha halpha) (hmem alpha halpha) (hfin alpha halpha))
  simpa only [xlowNorm, sobolevNormQ, Finset.sum_const_zero] using
    tendsto_finsetSum (MultiIndex.multiIndexLeDeg d (Nat.floor P.m)) hterm

end
end LandauDamping.Limit
