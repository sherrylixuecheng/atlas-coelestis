import LandauDamping.Limit.EpsilonLimit.Instance

/-!
# Epsilon limits with a varying initial datum

`EpsilonLimitSetup.hdata` asks only that the initial coefficients form a Cauchy net in
`xlowNorm`.  This module derives that condition from convergence to a fixed source datum and
packages the resulting setup.  The existing common-datum constructor remains unchanged.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- Initial data converging to one source datum in `xlowNorm` are Cauchy on positive scale pairs.
Only the retained multi-index range read by `xlowNorm` needs measurability and finiteness. -/
theorem tendsto_xlowNorm_initial_diff_of_tendsto_datum (P : LDParameters d) (q0 : ℝ)
    (fapp : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fsource : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmeasApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fapp eps alpha) (coeffMeasure d d))
    (hfinApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (fapp eps alpha) ≠ ⊤)
    (hmeasSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fsource alpha) (coeffMeasure d d))
    (hfinSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (fsource alpha) ≠ ⊤)
    (happ : Tendsto (fun eps : ℝ => xlowNorm P q0 (fapp eps - fsource))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun p : ℝ × ℝ => xlowNorm P q0 (fapp p.1 - fapp p.2))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  let l : Filter (ℝ × ℝ) := 𝓝[positiveScalePairs] (0, 0)
  have hfst : Tendsto (fun p : ℝ × ℝ => xlowNorm P q0 (fapp p.1 - fsource)) l (𝓝 0) := by
    have hp : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := by
      simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using
        (tendsto_fst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝[>] 0))
    exact happ.comp hp
  have hsnd : Tendsto (fun p : ℝ × ℝ => xlowNorm P q0 (fapp p.2 - fsource)) l (𝓝 0) := by
    have hp : Tendsto Prod.snd l (𝓝[>] (0 : ℝ)) := by
      simpa [l, positiveScalePairs, nhdsWithin_prod_eq] using
        (tendsto_snd : Tendsto Prod.snd ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝[>] 0))
    exact happ.comp hp
  have hupper : ∀ᶠ p in l,
      xlowNorm P q0 (fapp p.1 - fapp p.2) ≤
        xlowNorm P q0 (fapp p.1 - fsource) + xlowNorm P q0 (fapp p.2 - fsource) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [positiveScalePairs, Set.mem_prod] at hp
    rw [xlowNorm, xlowNorm, xlowNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun alpha halpha => ?_
    have hm1 := (hmeasApp p.1 hp.1 alpha halpha).sub (hmeasSource alpha halpha)
    have hm2 := ((hmeasApp p.2 hp.2 alpha halpha).sub (hmeasSource alpha halpha)).neg
    have diff_finite (a b : CoeffIndex d d → ℂ)
        (hma : AEStronglyMeasurable a (coeffMeasure d d))
        (hmb : AEStronglyMeasurable b (coeffMeasure d d))
        (hfa : weightedCoeffSq (sobolevWeight q0) a ≠ ⊤)
        (hfb : weightedCoeffSq (sobolevWeight q0) b ≠ ⊤) :
        weightedCoeffSq (sobolevWeight q0) (a - b) ≠ ⊤ := by
      rw [sub_eq_add_neg]
      refine ne_top_of_le_ne_top ?_
        (weightedCoeffSq_add_le (measurable_sobolevWeight q0) hma hmb.neg)
      rw [weightedCoeffSq_neg]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hfa, hfb⟩)
    have hf1 := diff_finite _ _
      (hmeasApp p.1 hp.1 alpha halpha) (hmeasSource alpha halpha)
      (hfinApp p.1 hp.1 alpha halpha) (hfinSource alpha halpha)
    have hf2raw := diff_finite _ _
      (hmeasApp p.2 hp.2 alpha halpha) (hmeasSource alpha halpha)
      (hfinApp p.2 hp.2 alpha halpha) (hfinSource alpha halpha)
    have hf2 : weightedCoeffSq (sobolevWeight q0)
        (-(fapp p.2 alpha - fsource alpha)) ≠ ⊤ := by
      simpa only [weightedCoeffSq_neg] using hf2raw
    have htri := sobolevNormQ_add_le q0 hm1 hm2 hf1 hf2
    have heq : fapp p.1 alpha - fapp p.2 alpha =
        (fapp p.1 alpha - fsource alpha) + -(fapp p.2 alpha - fsource alpha) := by
      funext z
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    simpa only [Pi.sub_apply, heq, sobolevNormQ_neg] using htri
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun p => xlowNorm_nonneg P q0 (fapp p.1 - fapp p.2))
    hupper ?_
  simpa [l] using hfst.add hsnd

/-- Build the standard epsilon-limit bundle when positive-scale solutions start from initial data
that converge to a fixed source datum, rather than from one exactly common datum. -/
def epsilonLimitSetupOf_varyingDatum (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (fsource : (Fin d → ℕ) → MixedCoeffField d d)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P (eps := eps) (eps' := eps') W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hinit : ∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
      (S eps).a 0 alpha = fapp eps alpha)
    (hmeasApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fapp eps alpha)) (coeffMeasure d d))
    (hfinApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fapp eps alpha)) ≠ ⊤)
    (hmeasSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fsource alpha)) (coeffMeasure d d))
    (hfinSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fsource alpha)) ≠ ⊤)
    (happ : Tendsto (fun eps : ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry (fapp eps alpha - fsource alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem) :
    EpsilonLimitSetup P where
  q0 := q0
  T := T
  M := M
  C_W := C_W
  gamma := gamma
  CRem := CRem
  N := N
  W := W
  S := S
  C := C
  L := fun eps eps' heps heps' => regDiffLicense_of_class (C eps heps) (C eps' heps')
  hf0 := fun eps eps' => (hf0 eps).trans (hf0 eps').symm
  henergy := henergy
  hT0 := hT0
  hconst := hconst
  hdata := by
    have hbase := tendsto_xlowNorm_initial_diff_of_tendsto_datum P q0
      (fun eps alpha => mixedCoeffUncurry (fapp eps alpha))
      (fun alpha => mixedCoeffUncurry (fsource alpha))
      hmeasApp hfinApp hmeasSource hfinSource happ
    apply hbase.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [positiveScalePairs, Set.mem_prod] at hp
    congr 1
    funext alpha
    rw [hinit p.1 hp.1 alpha, hinit p.2 hp.2 alpha]
    funext z
    rfl

end

end LandauDamping.Limit
