import LandauDamping.Limit.EpsilonLimit.Field
import LandauDamping.Limit.RegCauchy.Uniform

/-!
# P15 Layer E — the canonical *continuous* pointwise zeroth-moment representative

`Field.lean` already chooses a pointwise limit `EpsilonLimitSetup.limitZeroMoment` of the
regularized zeroth velocity moments, at each **fixed** time, from the fixed-time Sobolev trace
bound `EpsilonLimitSetup.norm_regZeroMoment_sub_le`.  That is enough to identify the limiting
field, but not enough to differentiate the limit in time: a fixed-time limit carries no modulus
of continuity in `t`.

This module supplies the missing horizon-uniform half.  The trace constant
`Csup d ⌊P.m⌋ 0 0 q0` in `norm_regZeroMoment_sub_le` is already independent of `t`, `k` and `η`,
and `reg_cauchy_uniform` already bounds the `X_low` distance it multiplies by a single scalar
majorant `regCauchyUniformBound` valid on the whole horizon `[0,T]`.  Composing the two gives a
*sup-norm* Cauchy estimate, hence `UniformCauchySeqOn` on `[0,T]` along the positive-scale filter,
hence a limit that is uniform on `[0,T]` and therefore continuous in time.

**Scope: `α = 0` only.**  Every statement here reads the multi-index as literally `0`.  This is the
locked scope decision of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`: `RegClass`'s
smoothness bundle (`hS3`) and the dimension arithmetic `d < 2⌊P.m⌋` (`RegClass.hq`) are tight at
`α = 0` and fail for `|α| ≥ 1`, so no retained `α ≠ 0` admits this route.
`IsClosedFiniteMomentEquationOn` remains the equation notion at every other retained index.

**Item 1 of Stage A′ (the smoothness bundle) needs no new declaration.**  The bundle
`sobolev_sup_embedding` consumes at `α = 0` — `RegClass.hq : d < 2⌊P.m⌋`, `RegClass.hS3` (the
`S3RegX` regularity of the weighted zeroth fibre) and the `L²` fibre integrability
`hL2_zero_lin`/`hfin_zero_lin` — is exactly what `norm_regZeroMoment_sub_le` already consumes,
through `fiber_sup_le_moment_sum_on`.  Nothing further is derived from the Gaussian smoothing.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## Item 2 — the horizon-uniform sup-norm Cauchy estimate -/

/-- **Stage A′, item 2.**  A single scalar majorant for the zeroth-moment difference, valid
simultaneously at every time of the horizon `[0,T]`, every lattice mode `k` and every velocity
frequency `η`.

This is `norm_regZeroMoment_sub_le` (fixed time, whose trace constant is already `t`-free)
composed with `reg_cauchy_uniform` (the horizon-uniform `X_low` Cauchy estimate).  Its right-hand
side depends on the two scales only. -/
theorem EpsilonLimitSetup.norm_regZeroMoment_sub_le_uniform {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t 0 k eta - (D.S eps').a t 0 k eta‖ ≤
      Csup d (Nat.floor P.m) 0 0 D.q0 *
        regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S eps) (D.S eps') := by
  have hbase := D.norm_regZeroMoment_sub_le heps heps' ⟨t, ht⟩ k eta
  have hunif := reg_cauchy_uniform P (D.S eps) (D.S eps') (D.C eps heps) (D.C eps' heps')
    (D.L eps eps' heps heps') (D.hf0 eps eps') D.hT0 hmax D.hconst
    (D.henergy eps eps' heps heps') t ht
  have hxlow : xlowNorm P D.q0 (fun alpha => mixedCoeffUncurry
        ((D.S eps).a t alpha - (D.S eps').a t alpha))
      ≤ regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N
          (D.S eps) (D.S eps') := by
    simpa only [Pi.sub_apply] using hunif
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_
    (Csup_pos d (Nat.floor P.m) (D.C eps heps).hq 0 0 D.q0).le)
  simpa using hxlow

/-! ## Item 3 — uniform Cauchyness on the horizon -/

/-- **Stage A′, item 3, at an arbitrary index family.**  Along **any** family of horizon points
`i ↦ (t(i), k(i), η(i))`, the regularized zeroth moments are uniformly Cauchy along the positive-scale
filter.

The reason nothing about the family matters is that the scalar majorant of
`norm_regZeroMoment_sub_le_uniform` depends on the **two scales alone** — not on the time, the
lattice mode or the velocity frequency.  Item 3 proper is the case where the time varies and
`(k, η)` is frozen; `Limit/EpsilonLimit/PointwiseGevrey.lean` needs the case where the velocity
frequency varies and `(t, k)` is frozen (that is what makes the limiting fibre continuous in `η`),
and it is the same estimate read in a different slot. -/
theorem EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment_index {P : LDParameters d}
    (D : EpsilonLimitSetup P) {ι : Type*} {s : Set ι} (tt : ι → ℝ)
    (kk : ι → LatticeVec d) (ee : ι → EuclideanSpace ℝ (Fin d))
    (htt : ∀ i ∈ s, tt i ∈ Set.Icc (0 : ℝ) D.T) :
    UniformCauchySeqOn (fun eps (i : ι) => (D.S eps).a (tt i) 0 (kk i) (ee i))
      (𝓝[Set.Ioi 0] 0) s := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨delta, hdelta, hdeltaSub⟩
  have hbound := regCauchyUniformBound_tendsto (CRem := D.CRem) P D.S D.C D.hdata
  have hscaled : Tendsto (fun p : ℝ × ℝ => Csup d (Nat.floor P.m) 0 0 D.q0 *
      regCauchyUniformBound P D.q0 D.T D.M D.C_W D.gamma D.CRem D.N (D.S p.1) (D.S p.2))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa using hbound.const_mul (Csup d (Nat.floor P.m) 0 0 D.q0)
  have hboundLt : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      Csup d (Nat.floor P.m) 0 0 D.q0 *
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
  exact (D.norm_regZeroMoment_sub_le_uniform hp.1 hp.2 hpmax (htt i hi) (kk i)
    (ee i)).trans_lt hpBound

/-- **Stage A′, item 3.**  At each fixed `(k, η)`, the regularized zeroth moments form a uniformly
Cauchy family on the horizon `[0,T]`, along the full positive-scale filter.  The time-varying case
of `uniformCauchySeqOn_regZeroMoment_index`. -/
theorem EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    UniformCauchySeqOn (fun eps (t : ℝ) => (D.S eps).a t 0 k eta)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
  D.uniformCauchySeqOn_regZeroMoment_index (fun t => t) (fun _ => k) (fun _ => eta)
    (fun _ ht => ht)

/-! ## Item 4 — the canonical representative and its uniform convergence -/

/-- **Stage A′, item 4.**  The canonical pointwise representative of the limiting zeroth velocity
moment, reindexed by a real time and totalized by zero outside the horizon.

Inside `[0,T]` this is exactly `EpsilonLimitSetup.limitZeroMoment`; the real index is what the
downstream `HasDerivAt` statement needs. -/
noncomputable def EpsilonLimitSetup.limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : ℝ) : MixedCoeffField d d :=
  if ht : t ∈ Set.Icc (0 : ℝ) D.T then D.limitZeroMoment ⟨t, ht⟩ else 0

/-- Inside the horizon the totalized representative is the canonical fixed-time one. -/
theorem EpsilonLimitSetup.limitCoeffRep_of_mem {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    D.limitCoeffRep t = D.limitZeroMoment ⟨t, ht⟩ := by
  simp [EpsilonLimitSetup.limitCoeffRep, ht]

/-- The regularized zeroth moments converge pointwise to the totalized representative. -/
theorem EpsilonLimitSetup.regZeroMoment_tendsto_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => (D.S eps).a t 0 k eta) (𝓝[Set.Ioi 0] 0)
      (𝓝 (D.limitCoeffRep t k eta)) := by
  rw [D.limitCoeffRep_of_mem ht]
  exact D.regZeroMoment_tendsto ⟨t, ht⟩ k eta

/-- **Stage A′, item 4.**  The convergence of the previous theorem is uniform on the horizon. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn (fun eps (t : ℝ) => (D.S eps).a t 0 k eta)
      (fun t => D.limitCoeffRep t k eta) (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
  (D.uniformCauchySeqOn_regZeroMoment k eta).tendstoUniformlyOn_of_tendsto
    (fun _ ht => D.regZeroMoment_tendsto_limitCoeffRep ht k eta)

/-! ## Checkpoint A′ — continuity in time -/

/-- Each regularized zeroth moment is continuous in time on the horizon: `RegProfileSolution.heqn`
differentiates it at every nonnegative time. -/
theorem EpsilonLimitSetup.continuousOn_regZeroMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (eps : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => (D.S eps).a t 0 k eta) (Set.Icc (0 : ℝ) D.T) := by
  intro t ht
  exact (((D.S eps).heqn t ht.1 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k
    eta).continuousAt).continuousWithinAt

/-- **Checkpoint A′.**  The canonical representative is continuous in time on the horizon — the
property `xlowCoeffRep` cannot supply, and the one Stage D′'s FTC step consumes. -/
theorem EpsilonLimitSetup.continuousOn_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => D.limitCoeffRep t k eta) (Set.Icc (0 : ℝ) D.T) := by
  exact (D.tendstoUniformlyOn_limitCoeffRep k eta).continuousOn
    ((Eventually.of_forall fun eps => D.continuousOn_regZeroMoment eps k eta).frequently)

/-! ## Item 5 — the bridge back to the abstract carrier -/

/-- **Stage A′, item 5.**  The continuous representative built here and the generic `L²`
representative of the completed carrier agree almost everywhere, at every horizon time.

This is the bridge that lets the later stages cite the already-landed
`Field`/`Bounds`/`Moments` results — all stated through `xlowCoeffRep`/`limitMoment` — without
re-deriving them pointwise. -/
theorem EpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    mixedCoeffUncurry (D.limitCoeffRep t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry
        (xlowCoeffRep P D.q0 (D.limitCurve ⟨t, ht⟩)
          ⟨0, zero_mem_multiIndexLeDeg d (Nat.floor P.m)⟩) := by
  rw [D.limitCoeffRep_of_mem ht,
    ← D.limitMoment_of_mem ⟨t, ht⟩ (zero_mem_multiIndexLeDeg d (Nat.floor P.m))]
  exact D.limitZeroMoment_ae_eq_limitMoment ⟨t, ht⟩

end

end Limit

end LandauDamping
