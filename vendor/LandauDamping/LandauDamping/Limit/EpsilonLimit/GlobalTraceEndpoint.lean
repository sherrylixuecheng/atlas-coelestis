import LandauDamping.Limit.EpsilonLimit.GlobalTraceContinuity
import LandauDamping.Limit.EpsilonLimit.GlobalScatCoeff
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTimeContinuity
import LandauDamping.Limit.EpsilonLimit.HkmClass.Naming
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Right-endpoint differentiability of the global density trace. -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section
variable {d : ℕ}

namespace EpsilonLimitSetup

-- The derivative bound expands a finite family of moment representatives and their Gevrey bounds.
set_option maxHeartbeats 800000 in
-- Elaborating the uniform derivative estimate unfolds a finite family of Gevrey moment bounds.
/-- Joint closed-horizon continuity of a retained limiting moment in time and frequency. -/
theorem continuousOn_limitMomentRep_prod_closed {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    ContinuousOn (fun p : ℝ × X d => D.limitMomentRep beta p.1 k (xToEuclidean p.2))
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (X d))) := by
  let C : ℝ := (d : ℝ) * gevreyMomentSupConst d P q 0 D.M
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg d)
    (gevreyMomentSupConst_nonneg d P hq 0 D.M_nonneg)
  let K : NNReal := Real.toNNReal C
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × X d => D.limitMomentRep beta p.1 k (xToEuclidean p.2)) K ?_ ?_
  · intro t ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x _ y _
    have hderiv : ∀ z : X d, z ∈ Set.univ →
        HasFDerivWithinAt (fun z' : X d => D.limitMomentRep beta t k (xToEuclidean z'))
          (D.limitMomentFDeriv beta t k z) Set.univ z := fun z _ =>
      (D.hasFDerivAt_limitMomentRep hq ht hbeta k z).hasFDerivWithinAt
    have hbound : ∀ z : X d, z ∈ Set.univ → ‖D.limitMomentFDeriv beta t k z‖ ≤ C := by
      intro z _
      rw [EpsilonLimitSetup.limitMomentFDeriv]
      refine (norm_sum_smulRight_proj_le
        (C := gevreyMomentSupConst d P q 0 D.M) _ fun i => ?_).trans ?_
      · rw [norm_mul, Complex.norm_I, one_mul]
        have hb : (∑ j, (beta + Pi.single i (1 : ℕ) : Fin d → ℕ) j) + q ≤ Nat.floor P.m := by
          simpa [Finset.sum_add_distrib] using hbeta
        have hm := D.norm_limitMomentRep_gevrey_le_horizon ht hq hb k (xToEuclidean z)
        have he : Real.exp (-(lam P D.T * mixedBracket k (xToEuclidean z) ^ P.s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hl := (lam_pos P D.T).le
          have hb := (Real.rpow_pos_of_pos
            (mixedBracket_pos k (xToEuclidean z)) P.s).le
          nlinarith
        exact hm.trans (mul_le_of_le_one_right
          (gevreyMomentSupConst_nonneg d P hq 0 D.M_nonneg) he)
      · exact le_rfl
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hbound (convex_univ : Convex ℝ (Set.univ : Set (X d)))
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [C, K, Real.coe_toNNReal _ hC, dist_eq_norm] using hmvt
  · intro z _
    exact D.continuousOn_limitMomentRep_time hq (by omega) k (xToEuclidean z)

-- Composition unfolds the two equivalent finite-dimensional frequency models.
set_option maxHeartbeats 800000 in
-- The composition elaborates through both finite-dimensional frequency representations.
/-- Closed-horizon continuity of a retained limiting moment along the trace curve. -/
theorem continuousOn_limitMomentTrace_closed {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    ContinuousOn (fun t : ℝ => bareTrace (D.limitMomentRep beta t) t k) (Set.Icc 0 D.T) := by
  have hc : ContinuousOn (fun t : ℝ =>
      ((t, euclideanToX (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))) : ℝ × X d))
      (Set.Icc (0 : ℝ) D.T) :=
    (continuous_id.prodMk ((euclideanToXL d).continuous.comp
      (continuous_id.smul continuous_const))).continuousOn
  have hcomp := (D.continuousOn_limitMomentRep_prod_closed hq hbeta k).comp hc
    (fun t ht => ⟨ht, Set.mem_univ _⟩)
  simpa only [bareTrace, Function.comp_def, xToEuclidean_euclideanToX] using hcomp

end EpsilonLimitSetup

namespace GlobalEquationFamily
variable {P : LDParameters d}

/-- The global density trace has the continuity-equation right derivative at the origin. -/
theorem hasDerivWithinAt_globalTrace_zero (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq2 : 2 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    HasDerivWithinAt (fun t : ℝ => bareTrace (H.globalCoeff t) t k)
      (H.globalDtTrace 0 k) (Set.Ici 0) 0 := by
  let f : ℝ → ℂ := fun t => bareTrace (H.globalCoeff t) t k
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := by
    intro t ht
    exact (H.hasDerivAt_globalTrace hq (by omega) ht k).differentiableAt.differentiableWithinAt
  have hfcont : ContinuousWithinAt f (Set.Ioi 0) 0 :=
    (H.continuousOn_globalTrace hq (by omega) k 0 (by simp)).mono
      Set.Ioi_subset_Ici_self
  have hdtcont : ContinuousWithinAt (fun t : ℝ => H.globalDtTrace t k) (Set.Ici 0) 0 := by
    have hj : ∀ j : Fin d, ContinuousWithinAt
        (fun t : ℝ => bareTrace (H.globalMomentRep (Pi.single j (1 : ℕ)) t) t k)
        (Set.Ici 0) 0 := by
      intro j
      let n : ℕ := 1
      have hTpos : (0 : ℝ) < (H.horizon n).toEpsilonLimitSetup.T := by
        have hc := H.cover n
        norm_num [n] at hc ⊢
        linarith
      have hb : (∑ i, (Pi.single j (1 : ℕ) : Fin d → ℕ) i) + 1 + q
          ≤ Nat.floor P.m := by simpa using hq2
      have hbase := (H.horizon n).toEpsilonLimitSetup.continuousOn_limitMomentTrace_closed
        hq hb k 0 ⟨le_rfl, hTpos.le⟩
      have hsets : Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T
          =ᶠ[𝓝 0] Set.Ici 0 := by
        filter_upwards [Iio_mem_nhds hTpos] with s hs
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, hs.le⟩
      apply (hbase.congr_set hsets).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [H.globalMomentRep_eq_horizon (Pi.single j (1 : ℕ)) hs n]
      · rw [H.globalMomentRep_eq_horizon (Pi.single j (1 : ℕ)) le_rfl n]
    change ContinuousWithinAt (fun t : ℝ => Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ) *
      bareTrace (H.globalMomentRep (Pi.single j (1 : ℕ)) t) t k) (Set.Ici 0) 0
    apply continuousWithinAt_const.mul
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
        simpa using (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ => (0 : ℂ)) (Set.Ici 0) 0)
    | @insert a s ha ih =>
        simpa [Finset.sum_insert, ha, Pi.mul_def, Pi.add_def] using
          (continuousWithinAt_const.mul (hj a)).add ih
  have hdtlim : Tendsto (fun t : ℝ => deriv f t) (𝓝[>] 0) (𝓝 (H.globalDtTrace 0 k)) := by
    have hbase : Tendsto (fun t : ℝ => H.globalDtTrace t k) (𝓝[>] 0)
        (𝓝 (H.globalDtTrace 0 k)) :=
      hdtcont.mono Set.Ioi_subset_Ici_self
    apply hbase.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [f, globalDtTrace] using (H.deriv_globalTrace hq (by omega) ht k).symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hfcont self_mem_nhdsWithin hdtlim

/-- The scattering coefficient's zeroth slice has the same right derivative at the origin. -/
theorem hasDerivWithinAt_scatCoeff_trace_zero (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    (hq2 : 2 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    HasDerivWithinAt (fun t : ℝ => bareTrace (H.scatCoeff q t 0) t k)
      (H.globalDtTrace 0 k) (Set.Ici 0) 0 := by
  simpa only [H.scatCoeff_zero hq0] using H.hasDerivWithinAt_globalTrace_zero hq hq2 k

end GlobalEquationFamily
end
end LandauDamping.Limit
