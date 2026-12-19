import LandauDamping.Limit.EpsilonLimit.GlobalContinuity
import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity

/-! Closed-horizon continuity of the limiting density trace and its global assembly. -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section
variable {d : ℕ}

namespace EpsilonLimitEquationSetup

theorem continuousOn_limitCoeffRep_prod_closed {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (hT : (0 : ℝ) < D.toEpsilonLimitSetup.T) (k : LatticeVec d) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      D.toEpsilonLimitSetup.limitCoeffRep p.1 k p.2)
      (Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  let K : NNReal := Real.toNNReal (limitRhsConst D)
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      D.toEpsilonLimitSetup.limitCoeffRep p.1 k p.2) K ?_ ?_
  · intro t ht
    exact D.toEpsilonLimitSetup.continuous_limitCoeffRep_freq ht k |>.continuousOn
  · intro eta _
    have hopen : LipschitzOnWith K
        (fun t : ℝ => D.toEpsilonLimitSetup.limitCoeffRep t k eta)
        (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro x hx y hy
      rw [dist_eq_norm, Real.dist_eq]
      simpa [K, Real.coe_toNNReal _ (limitRhsConst_nonneg D hT.le)] using
        D.norm_limitCoeffRep_sub_le hx hy k eta
    have hcont := D.toEpsilonLimitSetup.continuousOn_limitCoeffRep k eta
    have hcont' : ContinuousOn (fun t : ℝ => D.toEpsilonLimitSetup.limitCoeffRep t k eta)
        (closure (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)) := by
      simpa [closure_Ioo hT.ne] using hcont
    have hclosed := hopen.closure hcont'
    simpa [closure_Ioo hT.ne] using hclosed

theorem continuousOn_bareTrace_closed {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (hT : (0 : ℝ) < D.toEpsilonLimitSetup.T) (k : LatticeVec d) :
    ContinuousOn (fun t : ℝ => bareTrace (D.toEpsilonLimitSetup.limitCoeffRep t) t k)
      (Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) := by
  have hcurve : ContinuousOn (fun t : ℝ =>
      ((t, t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :
        ℝ × EuclideanSpace ℝ (Fin d)))
      (Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :=
    (continuous_id.prodMk (continuous_id.smul continuous_const)).continuousOn
  exact (continuousOn_limitCoeffRep_prod_closed D hT k).comp hcurve
    (fun t ht => ⟨ht, Set.mem_univ _⟩)

end EpsilonLimitEquationSetup

namespace GlobalEquationFamily
variable {P : LDParameters d}

theorem continuousOn_globalTrace (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) (k : LatticeVec d) :
    ContinuousOn (fun t : ℝ => bareTrace (H.globalCoeff t) t k) (Set.Ici 0) := by
  intro t ht
  set n : ℕ := Nat.ceil t + 1
  have htIcc := H.mem_Icc_horizonCeil ht
  have hTpos : (0 : ℝ) < (H.horizon n).toEpsilonLimitSetup.T :=
    lt_of_le_of_lt ht (H.lt_horizonCeil t)
  have hbase := EpsilonLimitEquationSetup.continuousOn_bareTrace_closed
    (H.horizon n) hTpos k t htIcc
  have hu : t < (H.horizon n).toEpsilonLimitSetup.T := H.lt_horizonCeil t
  have hsets : Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T
      =ᶠ[𝓝 t] Set.Ici 0 := by
    filter_upwards [Iio_mem_nhds hu] with s hs
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, hs.le⟩
  apply (hbase.congr_set hsets).congr_of_eventuallyEq
  · have huWithin : ∀ᶠ s : ℝ in 𝓝[Set.Ici 0] t,
        s < (H.horizon n).toEpsilonLimitSetup.T :=
      Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hu)
    filter_upwards [self_mem_nhdsWithin, huWithin] with s hs0 hs
    rw [H.globalCoeff_eq_limitCoeffRep hq hq0 n hs0 ⟨hs0, hs.le⟩]
  · rw [H.globalCoeff_eq_limitCoeffRep hq hq0 n ht htIcc]

end GlobalEquationFamily
end
end LandauDamping.Limit
