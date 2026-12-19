import LandauDamping.Limit.EpsilonLimit.Carrier
import LandauDamping.Limit.RegCauchy.Uniform
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# P15 Layer E — existence of the fixed-time `X_low` limit

The positive regularization scales form a filter, not merely a chosen sequence.  The uniform
Layer-D estimate makes the embedded profiles a Cauchy filter in the complete `XlowLp` carrier, so
the limit is obtained directly and is automatically a full-net limit.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The order-`q0` Sobolev functional of a regularized class is finite on its horizon. -/
theorem RegClass.hfinXlow {P : LDParameters d} {eps : ℝ} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {S : RegProfileSolution P eps W}
    (C : RegClass P eps W q0 T M C_W gamma N S) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤ :=
  weightedCoeffSq_sobolev_ne_top_of_gevrey P t C.hq0.2.le (S.a t alpha)
    (C.hfin t (Set.mem_Ici.mpr ht.1) alpha halpha).2

/-- A total carrier-valued family which agrees with the regularized profile at positive scales. -/
noncomputable def regXlowPoint (P : LDParameters d)
    {q0 T M C_W gamma : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (eps : ℝ) : XlowLp P :=
  if heps : 0 < eps then
    xlowLpOf P q0 ((S eps).a t) ((S eps).hmeas t)
      (fun _alpha halpha => (C eps heps).hfinXlow ht halpha)
  else 0

/-- At a positive scale, `regXlowPoint` is the direct `xlowLpOf` embedding. -/
theorem regXlowPoint_of_pos (P : LDParameters d)
    {q0 T M C_W gamma : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) {eps : ℝ} (heps : 0 < eps) :
    regXlowPoint P S C t ht eps =
      xlowLpOf P q0 ((S eps).a t) ((S eps).hmeas t)
        (fun _alpha halpha => (C eps heps).hfinXlow ht halpha) := by
  simp [regXlowPoint, heps]

/-- **`thm:P15-limit`, Step 1 at a fixed time.** The complete-carrier representatives of the
regularized profiles converge along the full positive-scale filter. -/
theorem limit_exists_fixed_time (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ u : XlowLp P,
      Tendsto (regXlowPoint P S C t ht) (𝓝[Set.Ioi 0] 0) (𝓝 u) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  have hraw := reg_cauchy_tendsto P S C L hf0 henergy hT0 hconst hdata ht
  have hpos : ∀ᶠ p : ℝ × ℝ in l ×ˢ l, 0 < p.1 ∧ 0 < p.2 := by
    have hpairs : ∀ᶠ p : ℝ × ℝ in 𝓝[positiveScalePairs] (0, 0),
        p ∈ positiveScalePairs := self_mem_nhdsWithin
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hpairs
  have hdistEq :
      (fun p : ℝ × ℝ =>
          dist (regXlowPoint P S C t ht p.1) (regXlowPoint P S C t ht p.2))
        =ᶠ[l ×ˢ l]
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry
          ((S p.1).a t alpha - (S p.2).a t alpha))) := by
    filter_upwards [hpos] with p hp
    rw [regXlowPoint_of_pos P S C t ht hp.1,
      regXlowPoint_of_pos P S C t ht hp.2]
    exact dist_xlowLpOf P q0 ((S p.1).a t) ((S p.2).a t)
      ((S p.1).hmeas t) ((S p.2).hmeas t)
      (fun alpha halpha => (C p.1 hp.1).hfinXlow ht halpha)
      (fun alpha halpha => (C p.2 hp.2).hfinXlow ht halpha)
  have hraw' : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry
          ((S p.1).a t alpha - (S p.2).a t alpha)))
      (l ×ˢ l) (𝓝 0) := by
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using hraw
  exact exists_tendsto_of_pairwise_dist_tendsto_zero
    (regXlowPoint P S C t ht) (hraw'.congr' hdistEq.symm)

/-- The canonical fixed-time limit in the complete carrier. -/
noncomputable def limitXlowPoint (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0))
    (t : Set.Icc (0 : ℝ) T) : XlowLp P :=
  Classical.choose (limit_exists_fixed_time P S C L hf0 henergy hT0 hconst hdata t.property)

/-- The regularized representatives converge to the canonical fixed-time limit. -/
theorem regXlowPoint_tendsto_limit (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0))
    (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun eps => regXlowPoint P S C t t.property eps)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (limitXlowPoint P S C L hf0 henergy hT0 hconst hdata t)) :=
  Classical.choose_spec
    (limit_exists_fixed_time P S C L hf0 henergy hT0 hconst hdata t.property)

/-- The regularized carrier curves are uniformly Cauchy on the whole horizon. -/
theorem regXlowCurve_uniformCauchy (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0)) :
    UniformCauchySeqOn
      (fun eps (t : Set.Icc (0 : ℝ) T) => regXlowPoint P S C t t.property eps)
      (𝓝[Set.Ioi 0] 0) Set.univ := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨delta, hdelta, hdeltaSub⟩
  have hbound := regCauchyUniformBound_tendsto (CRem := CRem) P S C hdata
  have hboundLt : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
      regCauchyUniformBound P q0 T M C_W gamma CRem N (S p.1) (S p.2) < delta := by
    have := hbound.eventually_lt tendsto_const_nhds hdelta
    simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using this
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
  intro t _ht
  apply hdeltaSub
  rw [regXlowPoint_of_pos P S C t t.property hp.1,
    regXlowPoint_of_pos P S C t t.property hp.2,
    dist_xlowLpOf P q0]
  exact (reg_cauchy_uniform P (S p.1) (S p.2) (C p.1 hp.1) (C p.2 hp.2)
    (L p.1 p.2 hp.1 hp.2) (hf0 p.1 p.2) hT0 hpmax hconst
    (henergy p.1 p.2 hp.1 hp.2) t t.property).trans_lt hpBound

/-- **`thm:P15-limit`, Step 1.** Convergence holds uniformly in time on a fixed horizon. -/
theorem regXlowCurve_tendstoUniformly (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0)) :
    TendstoUniformly
      (fun eps (t : Set.Icc (0 : ℝ) T) => regXlowPoint P S C t t.property eps)
      (limitXlowPoint P S C L hf0 henergy hT0 hconst hdata)
      (𝓝[Set.Ioi 0] 0) := by
  rw [← tendstoUniformlyOn_univ]
  exact (regXlowCurve_uniformCauchy P S C L hf0 henergy hT0 hconst hdata)
    |>.tendstoUniformlyOn_of_tendsto
    (fun t _ => regXlowPoint_tendsto_limit P S C L hf0 henergy hT0 hconst hdata t)

end

end Limit

end LandauDamping
