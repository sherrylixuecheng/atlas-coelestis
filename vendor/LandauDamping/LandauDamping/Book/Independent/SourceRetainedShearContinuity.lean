import LandauDamping.Book.Independent.SourceShearContinuity
import LandauDamping.Limit.EpsilonLimit.GlobalTraceEndpoint

/-! # Finite-horizon continuity and decay of retained sheared moments -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Filter Geometry PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- Every retained limiting moment has a common positive Gevrey radius after the physical shear on
a fixed closed horizon. -/
theorem Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_shear_horizon
    {P : LDParameters d} (D : Limit.EpsilonLimitSetup P)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) D.T) :
    Limit.HasMixedGevreyDecay
      (fun k eta => D.limitMomentRep beta t k (eta + t • latticeToEuclidean k))
      (Limit.gevreyMomentSupConst d P q 0 D.M)
      (lam P D.T / (2 + D.T) ^ P.s) P.s := by
  have hbase := D.hasMixedGevreyDecay_limitMomentRep_horizon ht hq hbeta
  apply LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.coeffShear_of_abs_le hbase
  simpa [abs_of_nonneg ht.1] using ht.2

/-- With one additional retained moment, the sheared coefficient is continuous in time on the
closed horizon. -/
theorem Limit.EpsilonLimitSetup.continuousOn_limitMomentRep_shear
    {P : LDParameters d} (D : Limit.EpsilonLimitSetup P)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + 1 + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ =>
      D.limitMomentRep beta t k (eta + t • latticeToEuclidean k))
      (Icc (0 : ℝ) D.T) := by
  have hc : ContinuousOn (fun t : ℝ =>
      ((t, euclideanToX (eta + t • latticeToEuclidean k)) : ℝ × X d))
      (Icc (0 : ℝ) D.T) :=
    (continuous_id.prodMk ((Limit.euclideanToXL d).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
  have hcomp := (D.continuousOn_limitMomentRep_prod_closed hq hbeta k).comp hc
    (fun t ht => ⟨ht, Set.mem_univ _⟩)
  simpa only [Function.comp_def, xToEuclidean_euclideanToX] using hcomp

end
end LandauDamping.IndepMV
