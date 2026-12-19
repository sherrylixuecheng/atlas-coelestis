import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTrace
import LandauDamping.Limit.EpsilonLimit.PointwiseRep
import LandauDamping.Limit.EquilibriumBridge.Embedding

/-!
# R9 Stage 1c — a pointwise representative of **every** retained limiting moment

`Limit/EpsilonLimit/PointwiseRep.lean` chooses a pointwise limit of the regularized **zeroth**
moments and records, as a locked scope decision, that "no retained `α ≠ 0` admits this route".
`HkmClass/MomentTrace.lean` removes the obstruction: the Sobolev sup trace holds at every retained
`β` with `|β| + q ≤ ⌊m⌋`, `d < 2q`, at the same `X_low` right-hand side.  Since
`Limit.reg_cauchy_uniform` drives that right-hand side to zero along the positive-scale filter with
a majorant depending on the **two scales alone**, the regularized `β`-th moments are uniformly
Cauchy — in the time, in the lattice mode and in the velocity frequency simultaneously — and their
pointwise limit exists.

## The representative is chosen by `limUnder`, not by `Classical.choose`

`EpsilonLimitSetup.limitZeroMoment` is a `Classical.choose` over an existence statement whose proof
carries the class data, so its *type* is tied to the horizon subtype.  Here the definition
`Limit.EpsilonLimitSetup.limitMomentRep` is `Filter.limUnder` — total, proof-free, and defined at
every real time and every multi-index — and the degree budget `|β| + q ≤ ⌊m⌋` appears only on the
*theorems* that identify the value.  That matters downstream: `HkmClass/Naming.lean` differentiates
`β ↦ limitMomentRep β` in the velocity frequency and must not have the multi-index buried inside a
proof term.

`Limit.EpsilonLimitSetup.limitMomentRep_zero` identifies the `β = 0` member with the landed
`limitCoeffRep` on the horizon, so nothing here forks the existing development.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode, every velocity frequency, at every retained
multi-index `β` with `|β| + q ≤ ⌊m⌋` and `d < 2q`.  Outside the horizon the representative is the
junk value of `limUnder` and no statement below mentions it.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox Set

open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## The trace bound at a retained moment, at the `ε`-limit data -/

/-- Pointwise control of the `β`-th moment difference of two regularized profiles by their full
retained `X_low` distance.  `Limit.EpsilonLimitSetup.norm_regZeroMoment_sub_le` is the case
`β = 0`, `q = ⌊m⌋`. -/
theorem EpsilonLimitSetup.norm_regMoment_sub_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    {q : ℕ} (hq : d < 2 * q) (t : Set.Icc (0 : ℝ) D.T)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t β k eta - (D.S eps').a t β k eta‖ ≤
      Csup d q 0 0 D.q0 *
        xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
          ((D.S eps).a t alpha - (D.S eps').a t alpha)) := by
  have htI : (t : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr t.2.1
  set A := (D.S eps).a t with hA
  set B := (D.S eps').a t with hB
  have hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (A - B) :=
    isVelocityMomentFamilyOn_sub _
      (fun alpha halpha => (D.S eps).hvel t alpha halpha)
      (fun alpha halpha => (D.S eps').hvel t alpha halpha)
      ((D.C eps heps).hareg t htI) ((D.C eps' heps').hareg t htI)
  have hareg : ∀ m : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => (A - B) 0 m (xToEuclidean ζ)) := by
    intro m
    simpa only [Pi.sub_apply] using
      ((D.C eps heps).hareg t htI m).sub ((D.C eps' heps').hareg t htI m)
  have hmeasfib : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d),
      AEStronglyMeasurable ((A - B) alpha m)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro alpha m
    simpa only [Pi.sub_apply] using
      ((D.C eps heps).hmeasfib t htI alpha m).sub ((D.C eps' heps').hmeasfib t htI alpha m)
  have hL2mid : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ m : LatticeVec d,
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf D.q0 d) 0 0 m xi * ‖(A - B) alpha m xi‖) ^ 2) := by
    intro alpha halpha m
    simpa only [Pi.sub_apply] using
      integrable_weight_norm_sq_sub (sobolevGevreyWeight (pmidOf D.q0 d) 0 0)
        (fun l => measurable_sobolevGevreyWeight (pmidOf D.q0 d) 0 0 l)
        (A alpha) (B alpha) m
        ((D.C eps heps).hmeasfib t htI alpha m)
        ((D.C eps' heps').hmeasfib t htI alpha m)
        ((D.C eps heps).hL2 t htI m alpha halpha)
        ((D.C eps' heps').hL2 t htI m alpha halpha)
  have hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight D.q0) (mixedCoeffUncurry ((A - B) alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight D.q0)
      ((D.S eps).hmeas t alpha) ((D.S eps').hmeas t alpha)
      ((D.C eps heps).hfin_zero_lin htI halpha)
      ((D.C eps' heps').hfin_zero_lin htI halpha)
  have hmain := norm_moment_le_xlowNorm P (D.C eps heps).hq0.pos.le hq (A - B)
    hvel hareg hmeasfib hL2mid hfin hβ k eta
  simpa only [Pi.sub_apply] using hmain

/-- The same bound with a scalar majorant valid at every horizon time, every lattice mode and every
velocity frequency: the right-hand side depends on the **two scales alone**. -/
theorem EpsilonLimitSetup.norm_regMoment_sub_le_uniform {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    (hmax : max eps eps' ≤ 1) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t β k eta - (D.S eps').a t β k eta‖ ≤
      Csup d q 0 0 D.q0 *
        regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S eps) (D.S eps') := by
  have hbase := D.norm_regMoment_sub_le heps heps' hq ⟨t, ht⟩ hβ k eta
  have hunif := reg_cauchy_uniform P (D.S eps) (D.S eps') (D.C eps heps) (D.C eps' heps')
    (D.L eps eps' heps heps') (D.hf0 eps eps') D.hT0 hmax D.hconst
    (D.henergy eps eps' heps heps') t ht
  have hxlow : xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
        ((D.S eps).a t alpha - (D.S eps').a t alpha))
      ≤ regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S eps) (D.S eps') := by
    simpa only [Pi.sub_apply] using hunif
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Csup_pos d q hq 0 0 D.q0).le)
  simpa using hxlow

/-! ## The pointwise limit at a retained moment -/

/-- At each horizon point the regularized `β`-th moments are Cauchy along the positive-scale
filter. -/
theorem EpsilonLimitSetup.regMoment_pair_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun p : ℝ × ℝ =>
      dist ((D.S p.1).a t β k eta) ((D.S p.2).a t β k eta))
      ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hx := reg_cauchy_tendsto P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata ht
  have hx' : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
        ((D.S p.1).a t alpha - (D.S p.2).a t alpha))) (l ×ˢ l) (𝓝 0) := by
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hx
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hupp : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      dist ((D.S p.1).a t β k eta) ((D.S p.2).a t β k eta) ≤
        Csup d q 0 0 D.q0 *
          xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
            ((D.S p.1).a t alpha - (D.S p.2).a t alpha)) := by
    filter_upwards [hpos] with p hp
    simpa only [dist_eq_norm] using
      D.norm_regMoment_sub_le hp.1 hp.2 hq ⟨t, ht⟩ hβ k eta
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hupp ?_
  simpa [l] using hx'.const_mul (Csup d q 0 0 D.q0)

/-- **The pointwise representative of the limiting `β`-th velocity moment.**

`Filter.limUnder` rather than a `Classical.choose`: the definition is total and proof-free, so the
multi-index is a plain argument and `HkmClass/Naming.lean` can differentiate in it. -/
noncomputable def EpsilonLimitSetup.limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) (β : Fin d → ℕ) (t : ℝ) : MixedCoeffField d d :=
  fun k eta => limUnder (𝓝[Set.Ioi 0] 0) (fun eps => (D.S eps).a t β k eta)

/-- The regularized `β`-th moments converge pointwise to the representative. -/
theorem EpsilonLimitSetup.regMoment_tendsto_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => (D.S eps).a t β k eta) (𝓝[Set.Ioi 0] 0)
      (𝓝 (D.limitMomentRep β t k eta)) := by
  obtain ⟨z, hz⟩ := exists_tendsto_of_pairwise_dist_tendsto_zero
    (fun eps => (D.S eps).a t β k eta) (D.regMoment_pair_tendsto hq ht hβ k eta)
  have hval : D.limitMomentRep β t k eta = z := hz.limUnder_eq
  rw [hval]
  exact hz

/-- The `β = 0` member is the landed pointwise zeroth-moment representative, on the horizon. -/
theorem EpsilonLimitSetup.limitMomentRep_zero {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    D.limitMomentRep 0 t = D.limitCoeffRep t := by
  funext k eta
  have hβ : (∑ i, (0 : Fin d → ℕ) i) + q ≤ Nat.floor P.m := by simpa using hq0
  exact tendsto_nhds_unique (D.regMoment_tendsto_limitMomentRep hq ht hβ k eta)
    (D.regZeroMoment_tendsto_limitCoeffRep ht k eta)

/-! ## Uniformity, and continuity of the limiting fibre -/

/-- Along **any** family of horizon points, the regularized `β`-th moments are uniformly Cauchy
along the positive-scale filter: the majorant of `norm_regMoment_sub_le_uniform` depends on the two
scales alone.  This is `uniformCauchySeqOn_regZeroMoment_index` at a retained moment. -/
theorem EpsilonLimitSetup.uniformCauchySeqOn_regMoment_index {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    {ι : Type*} {s : Set ι} (tt : ι → ℝ)
    (kk : ι → LatticeVec d) (ee : ι → EuclideanSpace ℝ (Fin d))
    (htt : ∀ i ∈ s, tt i ∈ Set.Icc (0 : ℝ) D.T) :
    UniformCauchySeqOn (fun eps (i : ι) => (D.S eps).a (tt i) β (kk i) (ee i))
      (𝓝[Set.Ioi 0] 0) s := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨delta, hdelta, hdeltaSub⟩
  have hbound := regCauchyUniformBound_tendsto (CRem := D.CRem) P D.S D.C D.hdata
  have hscaled : Tendsto (fun p : ℝ × ℝ => Csup d q 0 0 D.q0 *
      regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N (D.S p.1) (D.S p.2))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa using hbound.const_mul (Csup d q 0 0 D.q0)
  have hboundLt : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      Csup d q 0 0 D.q0 *
        regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S p.1) (D.S p.2) < delta := by
    have h := hscaled.eventually_lt tendsto_const_nhds hdelta
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using h
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hmaxFull : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0, 0) :=
      continuousAt_fst.max continuousAt_snd
    simpa using hc.tendsto
  have hmax : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (l ×ˢ l) (𝓝 0) := by
    change Tendsto (fun p : ℝ × ℝ => max p.1 p.2)
      ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) (𝓝 0)
    rw [← nhdsWithin_prod_eq]
    exact hmaxFull.mono_left inf_le_left
  have hmaxLe : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, max p.1 p.2 ≤ 1 :=
    ((tendsto_order.1 hmax).2 1 zero_lt_one).mono fun _ hp => hp.le
  filter_upwards [hboundLt, hpos, hmaxLe] with p hpBound hp hpmax
  intro i hi
  apply hdeltaSub
  rw [dist_eq_norm]
  exact (D.norm_regMoment_sub_le_uniform hp.1 hp.2 hpmax hq (htt i hi) hβ (kk i)
    (ee i)).trans_lt hpBound

/-- **The convergence at a retained moment is uniform in the velocity frequency**, on all of
`ℝ^d` — not merely locally.  This is what lets the naming identity pass to the limit. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regMoment_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    TendstoUniformlyOn (fun eps (eta : EuclideanSpace ℝ (Fin d)) => (D.S eps).a t β k eta)
      (fun eta => D.limitMomentRep β t k eta) (𝓝[Set.Ioi 0] 0) Set.univ :=
  (D.uniformCauchySeqOn_regMoment_index (s := (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
      hq hβ (fun _ => t) (fun _ => k) (fun eta => eta)
      (fun _ _ => ht)).tendstoUniformlyOn_of_tendsto
    (fun eta _ => D.regMoment_tendsto_limitMomentRep hq ht hβ k eta)

/-- Each regularized `β`-th moment fibre is continuous in the velocity frequency:
`Limit.contDiff_moment_fibre` upgrades `RegClass.hareg` from `α = 0` to every retained index. -/
theorem EpsilonLimitSetup.continuous_regMoment_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => (D.S eps).a t β k eta) :=
  continuous_of_comp_xToEuclidean
    (contDiff_moment_fibre (fun alpha halpha => (D.S eps).hvel t alpha halpha)
      ((D.C eps heps).hareg t ht) hβ k).continuous

/-- **The limiting `β`-th fibre is continuous in the velocity frequency.**  A uniform limit of
continuous functions. -/
theorem EpsilonLimitSetup.continuous_limitMomentRep_freq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => D.limitMomentRep β t k eta) := by
  have hβmem : β ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]
    omega
  rw [← continuousOn_univ]
  refine (D.tendstoUniformlyOn_regMoment_freq hq ht hβ k).continuousOn ?_
  refine (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (D.continuous_regMoment_freq heps (Set.mem_Ici.mpr ht.1) hβmem k).continuousOn

end

end Limit

end LandauDamping
