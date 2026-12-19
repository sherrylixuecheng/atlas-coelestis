import LandauDamping.Limit.EpsilonLimit.Family
import LandauDamping.Limit.RegCauchy.Lin

/-!
# P15 Layer E — the pointwise zeroth-moment trace and limiting field

The complete `XlowLp` carrier identifies coefficients only almost everywhere, whereas the field
samples the zeroth velocity moment at the moving point `eta = t k`.  The finite velocity-moment
hierarchy supplies the missing Sobolev trace: the regularized zeroth moments are pointwise Cauchy,
with modulus controlled by their `X_low` distance.  This module chooses that pointwise limit.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- One lattice fibre contributes no more than the full mixed Sobolev norm. -/
theorem sqrt_fibreSq_le_sobolevNormQ (q : ℝ) (b : MixedCoeffField d d)
    (k : LatticeVec d)
    (hint : ∀ k' : LatticeVec d, Integrable
      (fun eta : EuclideanSpace ℝ (Fin d) => (sobolevWeight q k' eta * ‖b k' eta‖) ^ 2))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry b) ≠ ⊤) :
    Real.sqrt (fibreSq q b k) ≤ sobolevNormQ q (mixedCoeffUncurry b) := by
  obtain ⟨hsum, htotal⟩ := summable_fibreSq_and_tsum q b hint hfin
  have hk : fibreSq q b k ≤ ∑' k', fibreSq q b k' :=
    hsum.le_tsum k (fun k' _ => fibreSq_nonneg q b k')
  calc
    Real.sqrt (fibreSq q b k) ≤ Real.sqrt (∑' k', fibreSq q b k') :=
      Real.sqrt_le_sqrt hk
    _ = Real.sqrt (sobolevNormQ q (mixedCoeffUncurry b) ^ 2) := by
      rw [htotal, sobolevNormQ_def, Real.sq_sqrt ENNReal.toReal_nonneg]
    _ = sobolevNormQ q (mixedCoeffUncurry b) :=
      Real.sqrt_sq (sobolevNormQ_nonneg q _)

/-- Pointwise control of the zeroth-moment difference by the full retained `X_low` distance. -/
theorem EpsilonLimitSetup.norm_regZeroMoment_sub_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    (t : Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t 0 k eta - (D.S eps').a t 0 k eta‖ ≤
      Csup d (Nat.floor P.m) 0 0 D.q0 *
        xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
          ((D.S eps).a t alpha - (D.S eps').a t alpha)) := by
  have htI : (t : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr t.2.1
  let A := (D.S eps).a t
  let B := (D.S eps').a t
  let H := A - B
  have hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) H :=
    isVelocityMomentFamilyOn_sub _
      (fun alpha halpha => (D.S eps).hvel t alpha halpha)
      (fun alpha halpha => (D.S eps').hvel t alpha halpha)
      ((D.C eps heps).hareg t htI) ((D.C eps' heps').hareg t htI)
  have hreg : ∀ k' : LatticeVec d, S3RegX (Nat.floor P.m) (fun zeta : X d =>
      ((sobolevGevreyWeight D.q0 0 0 k' (xToEuclidean zeta) : ℝ) : ℂ) *
        H 0 k' (xToEuclidean zeta)) := by
    intro k'
    simpa only [H, A, B, Pi.sub_apply, mul_sub] using
      S3RegX_sub (Nat.floor P.m) ((D.C eps heps).hS3 t htI k')
        ((D.C eps' heps').hS3 t htI k')
  have hL2 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k' : LatticeVec d,
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight D.q0 k' xi * ‖H alpha k' xi‖) ^ 2) := by
    intro alpha halpha k'
    simpa only [H, Pi.sub_apply, sobolevGevreyWeight_zero_zero] using
      integrable_weight_norm_sq_sub (sobolevGevreyWeight D.q0 0 0)
        (fun l => measurable_sobolevGevreyWeight D.q0 0 0 l)
        (A alpha) (B alpha) k'
        ((D.C eps heps).hmeasfib t htI alpha k')
        ((D.C eps' heps').hmeasfib t htI alpha k')
        ((D.C eps heps).hL2_zero_lin htI k' halpha)
        ((D.C eps' heps').hL2_zero_lin htI k' halpha)
  have hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight D.q0) (mixedCoeffUncurry (H alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight D.q0)
      ((D.S eps).hmeas t alpha) ((D.S eps').hmeas t alpha)
      ((D.C eps heps).hfin_zero_lin htI halpha)
      ((D.C eps' heps').hfin_zero_lin htI halpha)
  have htrace := fiber_sup_le_moment_sum_on (Nat.floor P.m) (D.C eps heps).hq
    (le_refl (0 : ℝ)) zero_le_one H hvel hreg k
    (fun alpha halpha => by
      simpa only [sobolevGevreyWeight_zero_zero] using hL2 alpha halpha k) eta
  have hsum : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        Real.sqrt (fibreSq D.q0 (H alpha) k)
      ≤ xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry (H alpha)) := by
    rw [xlowNorm_def]
    exact Finset.sum_le_sum fun alpha halpha =>
      sqrt_fibreSq_le_sobolevNormQ D.q0 (H alpha) k
        (fun k' => hL2 alpha halpha k') (hfin alpha halpha)
  have hone : 1 ≤ sobolevWeight D.q0 k eta :=
    one_le_sobolevWeight (D.C eps heps).hq0.pos.le k eta
  calc
    ‖(D.S eps).a t 0 k eta - (D.S eps').a t 0 k eta‖ = ‖H 0 k eta‖ := rfl
    _ ≤ sobolevWeight D.q0 k eta * ‖H 0 k eta‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hone
    _ ≤ Csup d (Nat.floor P.m) 0 0 D.q0 *
        ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (fibreSq D.q0 (H alpha) k) := by
      simpa only [fibreSq, sobolevGevreyWeight_zero_zero] using htrace
    _ ≤ Csup d (Nat.floor P.m) 0 0 D.q0 *
        xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry (H alpha)) :=
      mul_le_mul_of_nonneg_left hsum
        (Csup_pos d (Nat.floor P.m) (D.C eps heps).hq 0 0 D.q0).le
    _ = _ := rfl

/-- At each frequency, the regularized zeroth moments are Cauchy along the full positive-scale
filter. -/
theorem EpsilonLimitSetup.regZeroMoment_pair_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun p : ℝ × ℝ =>
      dist ((D.S p.1).a t 0 k eta) ((D.S p.2).a t 0 k eta))
      ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hx := reg_cauchy_tendsto P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata
    t.property
  have hx' : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
        ((D.S p.1).a t alpha - (D.S p.2).a t alpha))) (l ×ˢ l) (𝓝 0) := by
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hx
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hupp : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      dist ((D.S p.1).a t 0 k eta) ((D.S p.2).a t 0 k eta) ≤
        Csup d (Nat.floor P.m) 0 0 D.q0 *
          xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
            ((D.S p.1).a t alpha - (D.S p.2).a t alpha)) := by
    filter_upwards [hpos] with p hp
    simpa only [dist_eq_norm] using D.norm_regZeroMoment_sub_le hp.1 hp.2 t k eta
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hupp ?_
  simpa [l] using hx'.const_mul (Csup d (Nat.floor P.m) 0 0 D.q0)

/-- The canonical pointwise representative of the limiting zeroth velocity moment. -/
noncomputable def EpsilonLimitSetup.limitZeroMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) : MixedCoeffField d d :=
  fun k eta => Classical.choose (exists_tendsto_of_pairwise_dist_tendsto_zero
    (fun eps => (D.S eps).a t 0 k eta) (D.regZeroMoment_pair_tendsto t k eta))

/-- The smooth regularized zeroth moments converge pointwise to `limitZeroMoment`. -/
theorem EpsilonLimitSetup.regZeroMoment_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => (D.S eps).a t 0 k eta) (𝓝[Set.Ioi 0] 0)
      (𝓝 (D.limitZeroMoment t k eta)) :=
  Classical.choose_spec (exists_tendsto_of_pairwise_dist_tendsto_zero
    (fun eps => (D.S eps).a t 0 k eta) (D.regZeroMoment_pair_tendsto t k eta))

/-- The pointwise zeroth-moment representative used by the field trace represents the same
`L²` class as the canonical complete-carrier zeroth moment. -/
theorem EpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) :
    mixedCoeffUncurry (D.limitZeroMoment t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (D.limitMoment t 0) := by
  let alpha : RetainedIndex P :=
    ⟨0, zero_mem_multiIndexLeDeg d (Nat.floor P.m)⟩
  have hLp := D.regMomentLp_tendsto t alpha.property
  have hm := tendstoInMeasure_of_tendsto_Lp hLp
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae'
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < ns n := hns.eventually self_mem_nhdsWithin
  have hcoe : ∀ n : ℕ, 0 < ns n →
      ((regXlowPoint P D.S D.C t t.property (ns n)) alpha : CoeffIndex d d → ℂ)
        =ᵐ[coeffMeasure d d]
          mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t 0)) := by
    intro n hn
    rw [regXlowPoint_of_pos P D.S D.C t t.property hn]
    exact (memLp_two_sobolevMulCoeff D.q0 ((D.S (ns n)).hmeas t 0)
      ((D.C (ns n) hn).hfinXlow t.property alpha.property)).coeFn_toLp
  have hcoe' : ∀ᵐ p ∂coeffMeasure d d, ∀ n, 0 < ns n →
      ((regXlowPoint P D.S D.C t t.property (ns n)) alpha : CoeffIndex d d → ℂ) p =
        mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t 0)) p :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun hn => hcoe n hn
  filter_upwards [hae, hcoe'] with p hp hcp
  have hraw := (D.regZeroMoment_tendsto t p.1 p.2).comp hns
  have hweighted : Tendsto
      (fun n => mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t 0)) p)
      atTop
      (𝓝 (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitZeroMoment t)) p)) := by
    simpa [sobolevMulCoeff, mixedCoeffUncurry] using
      (tendsto_const_nhds.mul hraw)
  have hseq : Tendsto
      (fun n => ((regXlowPoint P D.S D.C t t.property (ns n)) alpha :
        CoeffIndex d d → ℂ) p) atTop
      (𝓝 (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitZeroMoment t)) p)) := by
    exact hweighted.congr' (hnpos.mono fun n hn => (hcp n hn).symm)
  have htarget :
      ((D.limitCurve t) alpha : CoeffIndex d d → ℂ) p =
        mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t 0)) p := by
    rw [D.limitMoment_of_mem t alpha.property]
    exact congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0 (D.limitCurve t) alpha) p |>.symm
  have heq := tendsto_nhds_unique hseq hp
  rw [htarget] at heq
  change ((sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) * D.limitZeroMoment t p.1 p.2 =
    ((sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) * D.limitMoment t 0 p.1 p.2 at heq
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (sobolevWeight_pos D.q0 p.1 p.2))) heq

/-! ## Convergence of the regularized field coefficients -/

/-- The explicit cross-scale field amplitude vanishes with the two positive scales. -/
theorem regFieldDiffAmp_tendsto_zero (P : LDParameters d) {q0 C_W gamma : ℝ} :
    Tendsto (fun p : ℝ × ℝ => regFieldDiffAmp d P q0 C_W gamma p.1 p.2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  have hfst : Tendsto (fun p : ℝ × ℝ => p.1)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) :=
    continuousAt_fst.tendsto.mono_left inf_le_left
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) :=
    continuousAt_snd.tendsto.mono_left inf_le_left
  have hgap : 0 < pmidOf q0 d - q0 := sub_pos.mpr (q0_lt_pmidOf q0 d)
  have hpow1 : Tendsto (fun p : ℝ × ℝ => p.1 ^ (pmidOf q0 d - q0))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hfst
  have hpow2 : Tendsto (fun p : ℝ × ℝ => p.2 ^ (pmidOf q0 d - q0))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hsnd
  have hlin : Tendsto (fun p : ℝ × ℝ => p.1 + p.2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by simpa using hfst.add hsnd
  let A : ℝ := FunctionSpaces.heatMomentConst d 0 *
    Csup d (d / 2 + 1) 0 0 0 *
    ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) * d *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ)
  let B : ℝ := Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ)
  have hinside : Tendsto (fun p : ℝ × ℝ =>
      FunctionSpaces.heatMomentConst d 0 * (p.1 + p.2) *
          Csup d (d / 2 + 1) 0 0 0 *
          ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) * d *
          Real.sqrt ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ) +
        (p.1 ^ (pmidOf q0 d - q0) + p.2 ^ (pmidOf q0 d - q0)) *
          Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) *
          Real.sqrt ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    have hA := hlin.const_mul A
    have hB := (hpow1.add hpow2).const_mul B
    convert hA.add hB using 1
    · funext p
      simp only [A, B]
      ring
    · simp
  simpa [regFieldDiffAmp] using hinside.const_mul (C_W * 2 ^ (gamma / 2))

/-- The full regularized fields are pairwise Cauchy at every mode and component. -/
theorem EpsilonLimitSetup.regFieldCoeff_pair_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun p : ℝ × ℝ =>
      dist (fieldCoeff p.1 D.W ((D.S p.1).a t 0) t k j)
        (fieldCoeff p.2 D.W ((D.S p.2).a t 0) t k j))
      ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hx0 := reg_cauchy_tendsto P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata
    t.property
  have hx : Tendsto (fun p : ℝ × ℝ => xlowNorm P D.q0
      (fun alpha => mixedCoeffUncurry
        ((D.S p.1).a t alpha - (D.S p.2).a t alpha))) (l ×ˢ l) (𝓝 0) := by
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hx0
  have hamp0 := regFieldDiffAmp_tendsto_zero P
    (q0 := D.q0) (C_W := D.C_W) (gamma := D.gamma)
  have hamp : Tendsto (fun p : ℝ × ℝ =>
      regFieldDiffAmp d P D.q0 D.C_W D.gamma p.1 p.2) (l ×ˢ l) (𝓝 0) := by
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hamp0
  have hrhs : Tendsto (fun p : ℝ × ℝ =>
      fieldSumConst d (Nat.floor P.m) 0 D.q0 D.C_W D.gamma *
          xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
            ((D.S p.1).a t alpha - (D.S p.2).a t alpha)) +
        latticeBracketConst d D.q0 *
          (regFieldDiffAmp d P D.q0 D.C_W D.gamma p.1 p.2 * D.M))
      (l ×ˢ l) (𝓝 0) := by
    simpa using
      (hx.const_mul (fieldSumConst d (Nat.floor P.m) 0 D.q0 D.C_W D.gamma)).add
        ((hamp.mul_const D.M).const_mul (latticeBracketConst d D.q0))
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hmax : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (l ×ˢ l) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0, 0) :=
      continuousAt_fst.max continuousAt_snd
    have hfull : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using hc.tendsto
    rw [show l ×ˢ l = 𝓝[positiveScalePairs] (0, 0) by
      simp only [l, positiveScalePairs, nhdsWithin_prod_eq]]
    exact hfull.mono_left nhdsWithin_le_nhds
  have hmaxLe : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, max p.1 p.2 ≤ 1 :=
    ((tendsto_order.1 hmax).2 1 zero_lt_one).mono fun _ hp => hp.le
  have hupp : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      dist (fieldCoeff p.1 D.W ((D.S p.1).a t 0) t k j)
          (fieldCoeff p.2 D.W ((D.S p.2).a t 0) t k j) ≤
        fieldSumConst d (Nat.floor P.m) 0 D.q0 D.C_W D.gamma *
            xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
              ((D.S p.1).a t alpha - (D.S p.2).a t alpha)) +
          latticeBracketConst d D.q0 *
            (regFieldDiffAmp d P D.q0 D.C_W D.gamma p.1 p.2 * D.M) := by
    filter_upwards [hpos, hmaxLe] with p hp hpmax
    have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg]
      simp
    have htI : (t : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr t.2.1
    have hL : MixedCoeffL2 ((D.S p.1).a t 0) :=
      mixedCoeffL2_of_gevrey_ne_top P t ((D.S p.1).a t 0)
        ((D.C p.1 hp.1).hfin t htI 0 hz).2
    have hL' : MixedCoeffL2 ((D.S p.2).a t 0) :=
      mixedCoeffL2_of_gevrey_ne_top P t ((D.S p.2).a t 0)
        ((D.C p.2 hp.2).hfin t htI 0 hz).2
    have hsameRaw := regDiff_fieldModeBounds P (D.C p.1 hp.1) (D.C p.2 hp.2) htI j
    have hsame : ‖fieldCoeff p.1 D.W ((D.S p.1).a t 0) t k j -
          fieldCoeff p.1 D.W ((D.S p.2).a t 0) t k j‖ ≤
        fieldSumConst d (Nat.floor P.m) 0 D.q0 D.C_W D.gamma *
          xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
            ((D.S p.1).a t alpha - (D.S p.2).a t alpha)) := by
      rw [fieldCoeff_zero_sub hp.1 D.W ((D.S p.1).a t) ((D.S p.2).a t)
        ((D.C p.1 hp.1).hmeasfib t htI 0) hL
        ((D.C p.2 hp.2).hmeasfib t htI 0) hL' t k j]
      exact (hsameRaw.1.le_tsum k (fun _ _ => norm_nonneg _)).trans hsameRaw.2.1
    have hscaleRaw := regFieldDiff_modeBounds_M P (D.C p.2 hp.2) hp.1 hpmax t.property j
    have hscale : ‖fieldCoeff p.1 D.W ((D.S p.2).a t 0) t k j -
          fieldCoeff p.2 D.W ((D.S p.2).a t 0) t k j‖ ≤
        latticeBracketConst d D.q0 *
          (regFieldDiffAmp d P D.q0 D.C_W D.gamma p.1 p.2 * D.M) :=
      (hscaleRaw.1.le_tsum k (fun _ _ => norm_nonneg _)).trans hscaleRaw.2.1
    calc
      dist (fieldCoeff p.1 D.W ((D.S p.1).a t 0) t k j)
          (fieldCoeff p.2 D.W ((D.S p.2).a t 0) t k j) ≤
          dist (fieldCoeff p.1 D.W ((D.S p.1).a t 0) t k j)
              (fieldCoeff p.1 D.W ((D.S p.2).a t 0) t k j) +
            dist (fieldCoeff p.1 D.W ((D.S p.2).a t 0) t k j)
              (fieldCoeff p.2 D.W ((D.S p.2).a t 0) t k j) := dist_triangle _ _ _
      _ ≤ _ := by simpa only [dist_eq_norm] using add_le_add hsame hscale
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hupp hrhs

/-- The canonical pointwise limit of the regularized field coefficients. -/
noncomputable def EpsilonLimitSetup.limitFieldCoeff {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) :
    LatticeVec d → Fin d → ℂ := fun k j =>
  Classical.choose (exists_tendsto_of_pairwise_dist_tendsto_zero
    (fun eps => fieldCoeff eps D.W ((D.S eps).a t 0) t k j)
    (D.regFieldCoeff_pair_tendsto t k j))

/-- Every regularized field mode converges along the full positive-scale filter. -/
theorem EpsilonLimitSetup.regFieldCoeff_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun eps => fieldCoeff eps D.W ((D.S eps).a t 0) t k j)
      (𝓝[Set.Ioi 0] 0) (𝓝 (D.limitFieldCoeff t k j)) :=
  Classical.choose_spec (exists_tendsto_of_pairwise_dist_tendsto_zero
    (fun eps => fieldCoeff eps D.W ((D.S eps).a t 0) t k j)
    (D.regFieldCoeff_pair_tendsto t k j))

/-- For any fixed licensed profile, the direct regularizer converges pointwise to the identity. -/
theorem EpsilonLimitSetup.Jeps_fixedProfile_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) {delta : ℝ} (hdelta : 0 < delta)
    (t : Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => Jeps eps ((D.S delta).a t 0) k eta)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((D.S delta).a t 0 k eta)) := by
  let C := D.C delta hdelta
  have htI : (t : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr t.2.1
  let q := d / 2 + 1
  have hq : d < 2 * q := by dsimp [q]; omega
  have hqm : q ≤ Nat.floor P.m := by have := C.hq; dsimp [q]; omega
  have htop : ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    intro alpha ha
    rw [mem_multiIndexLeDeg] at ha ⊢
    dsimp [q] at ha
    omega
  have hreg : ∀ k : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight (pmidOf D.q0 d) 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        (D.S delta).a t 0 k (xToEuclidean zeta)) := by
    intro k
    have H := C.hS3mid t htI k
    refine ⟨CoordSobolev.contDiff_of_natLe H.1 (Nat.add_le_add_right hqm 2), ?_, ?_⟩
    · intro beta hb
      exact H.2.1 beta (by omega)
    · intro beta hb
      exact H.2.2 beta (by omega)
  let r := pmidOf D.q0 d
  let A : ℝ := FunctionSpaces.heatMomentConst d 0 * Csup d q 0 0 0 *
    ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
      Real.sqrt (fibreSq D.q0 ((D.S delta).a t (Pi.single j 1 + beta)) k)
  let B : ℝ := Csup d q 0 0 r *
    ∑ alpha ∈ multiIndexLeDeg d q,
      Real.sqrt (fibreSq r ((D.S delta).a t alpha) k)
  have hid : Tendsto (fun eps : ℝ => eps) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hgap : 0 < r - D.q0 := by
    dsimp [r]
    exact sub_pos.mpr (q0_lt_pmidOf D.q0 d)
  have hpow : Tendsto (fun eps : ℝ => eps ^ (r - D.q0))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hid
  have hrhs : Tendsto (fun eps : ℝ => A * eps + B * eps ^ (r - D.q0))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa using (hid.const_mul A).add (hpow.const_mul B)
  have hpos : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, 0 < eps := self_mem_nhdsWithin
  have hle : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, eps ≤ 1 :=
    ((tendsto_order.1 hid).2 1 zero_lt_one).mono fun _ he => he.le
  have hupp : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0,
      dist (Jeps eps ((D.S delta).a t 0) k eta) ((D.S delta).a t 0 k eta) ≤
        A * eps + B * eps ^ (r - D.q0) := by
    filter_upwards [hpos, hle] with eps heps heps1
    have hraw := latticeBracket_rpow_mul_norm_Jeps_sub_self_le q hq C.hq0.pos.le
      (lt_trans C.hq0.lt_of_dim (q0_lt_pmidOf D.q0 d))
      (q0_lt_pmidOf D.q0 d).le heps heps1 ((D.S delta).a t)
      (fun alpha ha => C.hvelTop t htI alpha (htop alpha ha))
      (C.hareg t htI) hreg (C.hmeasfib t htI)
      (fun k' alpha halpha => by
        simpa only [r, sobolevGevreyWeight_zero_zero] using
          C.hL2Top t htI k' alpha (htop alpha halpha))
      (fun k' alpha halpha => C.hL2Top_descend t htI
        (q0_lt_pmidOf D.q0 d).le k' (htop alpha halpha))
      (C.hint_zero_at heps t htI) k eta
    have hone : 1 ≤ latticeBracket k ^ D.q0 :=
      Real.one_le_rpow (one_le_latticeBracket k) C.hq0.pos.le
    have hdrop : ‖Jeps eps ((D.S delta).a t 0) k eta -
          (D.S delta).a t 0 k eta‖ ≤
        latticeBracket k ^ D.q0 *
          ‖Jeps eps ((D.S delta).a t 0) k eta - (D.S delta).a t 0 k eta‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hone
    rw [dist_eq_norm]
    refine hdrop.trans (hraw.trans_eq ?_)
    simp only [A, B, q, r]
    ring
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hupp hrhs)

/-- For a fixed licensed profile, the regularized field coefficient converges to its bare field
coefficient. -/
theorem EpsilonLimitSetup.fieldCoeff_fixedProfile_tendsto_bare {P : LDParameters d}
    (D : EpsilonLimitSetup P) {delta : ℝ} (hdelta : 0 < delta)
    (t : Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun eps => fieldCoeff eps D.W ((D.S delta).a t 0) t k j)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (bareFieldCoeff D.W ((D.S delta).a t 0) t k j)) := by
  have htrace := D.Jeps_fixedProfile_tendsto hdelta t k
    ((t : ℝ) • latticeToEuclidean k)
  simpa only [fieldCoeff_apply, densityTrace_def, bareFieldCoeff, bareTrace, mul_assoc] using
    htrace.const_mul (-Complex.I * (k j : ℂ) * D.W k)

/-- With the second scale fixed, the cross-scale amplitude has the expected boundary value at a
zero first scale. -/
theorem regFieldDiffAmp_tendsto_left_zero (P : LDParameters d) {q0 C_W gamma eps : ℝ} :
    Tendsto (fun delta => regFieldDiffAmp d P q0 C_W gamma delta eps)
      (𝓝[Set.Ioi 0] 0) (𝓝 (regFieldDiffAmp d P q0 C_W gamma 0 eps)) := by
  have hid : Tendsto (fun delta : ℝ => delta) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hgap : 0 < pmidOf q0 d - q0 := sub_pos.mpr (q0_lt_pmidOf q0 d)
  have hpow : Tendsto (fun delta : ℝ => delta ^ (pmidOf q0 d - q0))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hid
  have hlin := hid.add_const eps
  have hpows := hpow.add_const (eps ^ (pmidOf q0 d - q0))
  let A : ℝ := C_W * 2 ^ (gamma / 2) * FunctionSpaces.heatMomentConst d 0 *
    Csup d (d / 2 + 1) 0 0 0 *
    ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) * d *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ)
  let B : ℝ := C_W * 2 ^ (gamma / 2) *
    Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ)
  have h := (hlin.const_mul A).add (hpows.const_mul B)
  convert h using 1
  · funext x
    simp [A, B, regFieldDiffAmp, Real.zero_rpow hgap.ne']
    ring
  · simp [A, B, regFieldDiffAmp, Real.zero_rpow hgap.ne']
    ring

/-- At a positive scale at most one, the regularized field differs from the bare field of the same
profile by the boundary value of the cross-scale amplitude. -/
theorem EpsilonLimitSetup.norm_fieldCoeff_sub_bare_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (t : Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (j : Fin d) :
    ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
        bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖ ≤
      latticeBracketConst d D.q0 *
        (regFieldDiffAmp d P D.q0 D.C_W D.gamma 0 eps * D.M) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hfield := D.fieldCoeff_fixedProfile_tendsto_bare heps t k j
  have hleft : Tendsto (fun delta =>
      ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
        fieldCoeff delta D.W ((D.S eps).a t 0) t k j‖) l
      (𝓝 ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
        bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖) := by
    exact (tendsto_const_nhds.sub hfield).norm
  have hamp := regFieldDiffAmp_tendsto_left_zero P
    (q0 := D.q0) (C_W := D.C_W) (gamma := D.gamma) (eps := eps)
  have hright : Tendsto (fun delta => latticeBracketConst d D.q0 *
      (regFieldDiffAmp d P D.q0 D.C_W D.gamma delta eps * D.M)) l
      (𝓝 (latticeBracketConst d D.q0 *
        (regFieldDiffAmp d P D.q0 D.C_W D.gamma 0 eps * D.M))) :=
    (hamp.mul_const D.M).const_mul (latticeBracketConst d D.q0)
  have hpos : ∀ᶠ delta : ℝ in l, 0 < delta := self_mem_nhdsWithin
  have hle : ∀ᶠ delta : ℝ in l, delta ≤ 1 := by
    have hid : Tendsto (fun delta : ℝ => delta) l (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    exact ((tendsto_order.1 hid).2 1 zero_lt_one).mono fun _ h => h.le
  have hbound : ∀ᶠ delta : ℝ in l,
      ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
        fieldCoeff delta D.W ((D.S eps).a t 0) t k j‖ ≤
      latticeBracketConst d D.q0 *
        (regFieldDiffAmp d P D.q0 D.C_W D.gamma delta eps * D.M) := by
    filter_upwards [hpos, hle] with delta hdelta hdelta1
    have hraw := regFieldDiff_modeBounds_M P (D.C eps heps) hdelta
      (max_le hdelta1 heps1) t.property j
    have hone := hraw.1.le_tsum k (fun _ _ => norm_nonneg _)
    rw [norm_sub_rev]
    change ‖(fieldCoeff delta D.W ((D.S eps).a t 0) t -
      fieldCoeff eps D.W ((D.S eps).a t 0) t) k j‖ ≤ _
    exact hone.trans hraw.2.1
  exact le_of_tendsto_of_tendsto hleft hright hbound

/-- The boundary amplitude with first scale zero vanishes with the remaining positive scale. -/
theorem regFieldDiffAmp_zero_left_tendsto (P : LDParameters d) {q0 C_W gamma : ℝ} :
    Tendsto (fun eps => regFieldDiffAmp d P q0 C_W gamma 0 eps)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hid : Tendsto (fun eps : ℝ => eps) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hgap : 0 < pmidOf q0 d - q0 := sub_pos.mpr (q0_lt_pmidOf q0 d)
  have hpow : Tendsto (fun eps : ℝ => eps ^ (pmidOf q0 d - q0))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hgap.le)).tendsto.comp hid
  let A : ℝ := C_W * 2 ^ (gamma / 2) * FunctionSpaces.heatMomentConst d 0 *
    Csup d (d / 2 + 1) 0 0 0 *
    ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) * d *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ)
  let B : ℝ := C_W * 2 ^ (gamma / 2) *
    Csup d (d / 2 + 1) 0 0 (pmidOf q0 d) *
    Real.sqrt ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ)
  have h := (hid.const_mul A).add (hpow.const_mul B)
  convert h using 1
  · funext x
    simp [A, B, regFieldDiffAmp, Real.zero_rpow hgap.ne']
    ring
  · simp [A, B, regFieldDiffAmp, Real.zero_rpow hgap.ne']

/-- The regularized field of the scale-indexed profile and the bare field of that same profile
coalesce as the scale vanishes. -/
theorem EpsilonLimitSetup.fieldCoeff_sub_bare_tendsto_zero {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun eps => ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
      bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hamp := regFieldDiffAmp_zero_left_tendsto P
    (q0 := D.q0) (C_W := D.C_W) (gamma := D.gamma)
  have hrhs : Tendsto (fun eps => latticeBracketConst d D.q0 *
      (regFieldDiffAmp d P D.q0 D.C_W D.gamma 0 eps * D.M))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa using (hamp.mul_const D.M).const_mul (latticeBracketConst d D.q0)
  have hid : Tendsto (fun eps : ℝ => eps) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hpos : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, 0 < eps := self_mem_nhdsWithin
  have hle : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, eps ≤ 1 :=
    ((tendsto_order.1 hid).2 1 zero_lt_one).mono fun _ h => h.le
  have hupp : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0,
      ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j -
        bareFieldCoeff D.W ((D.S eps).a t 0) t k j‖ ≤
      latticeBracketConst d D.q0 *
        (regFieldDiffAmp d P D.q0 D.C_W D.gamma 0 eps * D.M) := by
    filter_upwards [hpos, hle] with eps heps heps1
    exact D.norm_fieldCoeff_sub_bare_le heps heps1 t k j
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hupp hrhs

/-- The bare fields of the scale-indexed profiles converge to the canonical field limit. -/
theorem EpsilonLimitSetup.bareFieldCoeff_tendsto_limitFieldCoeff {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun eps => bareFieldCoeff D.W ((D.S eps).a t 0) t k j)
      (𝓝[Set.Ioi 0] 0) (𝓝 (D.limitFieldCoeff t k j)) := by
  refine (D.regFieldCoeff_tendsto t k j).congr_dist ?_
  simpa only [dist_eq_norm] using D.fieldCoeff_sub_bare_tendsto_zero t k j

/-- The bare fields of the regularized profiles also converge directly to the bare field of the
canonical pointwise zeroth-moment representative. -/
theorem EpsilonLimitSetup.bareFieldCoeff_tendsto_limitZeroMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    Tendsto (fun eps => bareFieldCoeff D.W ((D.S eps).a t 0) t k j)
      (𝓝[Set.Ioi 0] 0) (𝓝 (bareFieldCoeff D.W (D.limitZeroMoment t) t k j)) := by
  have htrace := D.regZeroMoment_tendsto t k ((t : ℝ) • latticeToEuclidean k)
  simpa only [bareFieldCoeff, bareTrace, mul_assoc] using
    htrace.const_mul (-Complex.I * (k j : ℂ) * D.W k)

/-- **Item 31, constitutive identification.** The independently constructed field limit is exactly
the bare electric field of the canonical pointwise zeroth-moment representative. -/
theorem EpsilonLimitSetup.limitFieldCoeff_eq_bare {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    D.limitFieldCoeff t k j = bareFieldCoeff D.W (D.limitZeroMoment t) t k j :=
  tendsto_nhds_unique (D.bareFieldCoeff_tendsto_limitFieldCoeff t k j)
    (D.bareFieldCoeff_tendsto_limitZeroMoment t k j)

end

end Limit

end LandauDamping
