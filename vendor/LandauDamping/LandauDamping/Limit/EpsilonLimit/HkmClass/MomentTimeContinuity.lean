import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
import LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination
import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit
import LandauDamping.Limit.CauchyRepair.EnergyHorizon

/-!
# Closed-horizon time continuity of every retained limiting moment

Uniform convergence on the entire horizon transfers the regularized coefficient continuity,
including both endpoints. No limiting equation or extra velocity derivative is used.
Source implementation, Lean validation deferred by user request.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The retained regularized moments converge uniformly in time on the closed horizon. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regMoment_time {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn (fun eps (t : ℝ) => (D.S eps).a t beta k eta)
      (fun t => D.limitMomentRep beta t k eta) (𝓝[Set.Ioi 0] 0) (Set.Icc 0 D.T) :=
  (D.uniformCauchySeqOn_regMoment_index hq hbeta (fun t : ℝ => t)
    (fun _ => k) (fun _ => eta) (fun _ ht => ht)).tendstoUniformlyOn_of_tendsto
      (fun _ ht => D.regMoment_tendsto_limitMomentRep hq ht hbeta k eta)

/-- Time continuity of every retained moment holds on `[0,T]`, including the endpoints,
with just the original trace budget. -/
theorem EpsilonLimitSetup.continuousOn_limitMomentRep_time {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => D.limitMomentRep beta t k eta) (Set.Icc 0 D.T) := by
  have hb : beta ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    mem_multiIndexLeDeg.mpr (by omega)
  apply (D.tendstoUniformlyOn_regMoment_time hq hbeta k eta).continuousOn
  apply (Eventually.of_forall (fun eps => ?_)).frequently
  intro t ht
  exact ((D.S eps).heqn t ht.1 beta hb k eta).continuousAt.continuousWithinAt

/-- The squared Sobolev norm of each retained limiting moment is continuous on the closed
horizon. A single horizon Gevrey majorant permits dominated convergence, with no extra moment
cost and no derivative at the time endpoints. -/
theorem EpsilonLimitSetup.continuousOn_sq_sobolevNormQ_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) {rho : ℝ} (hrho : 0 ≤ rho) :
    ContinuousOn (fun t => sobolevNormQ rho
      (mixedCoeffUncurry (D.limitMomentRep beta t)) ^ 2) (Set.Icc 0 D.T) := by
  have hs : 0 < P.s := by have := P.hs_lo; linarith
  have hl : 0 < 2 * lam P D.T := mul_pos (by norm_num) (lam_pos P D.T)
  apply continuousOn_sq_sobolevNormQ_of_dominated rho (fun t => D.limitMomentRep beta t)
    (Set.Icc 0 D.T)
    (fun t ht => D.aestronglyMeasurable_limitMomentRep hq ht hbeta)
    (fun k eta => D.continuousOn_limitMomentRep_time hq hbeta k eta)
    (fun p => gevreyMomentSupConst d P q 0 D.M ^ 2 *
      gevreyMajorant d (2 * lam P D.T) P.s (2 * rho) p)
    ((integrable_gevreyMajorant_coeffMeasure d hl hs (by positivity)).const_mul _) ?_
  intro t ht p
  have hbase := D.norm_limitMomentRep_gevrey_le_horizon ht hq hbeta p.1 p.2
  have hw : 0 ≤ sobolevWeight rho p.1 p.2 := (sobolevWeight_pos rho p.1 p.2).le
  have hmul := mul_le_mul_of_nonneg_left hbase hw
  have hsq : (sobolevWeight rho p.1 p.2 * ‖D.limitMomentRep beta t p.1 p.2‖) ^ 2
      ≤ (sobolevWeight rho p.1 p.2 * (gevreyMomentSupConst d P q 0 D.M *
        Real.exp (-(lam P D.T * mixedBracket p.1 p.2 ^ P.s)))) ^ 2 := by
    have hleft := mul_nonneg hw (norm_nonneg (D.limitMomentRep beta t p.1 p.2))
    nlinarith
  have hp : (mixedBracket p.1 p.2 ^ rho) ^ 2 = mixedBracket p.1 p.2 ^ (2 * rho) := by
    rw [← Real.rpow_natCast (mixedBracket p.1 p.2 ^ rho) 2,
      ← Real.rpow_mul (mixedBracket_nonneg p.1 p.2)]
    congr 1
    ring
  have he : Real.exp (-(lam P D.T * mixedBracket p.1 p.2 ^ P.s)) ^ 2
      = Real.exp (-((2 * lam P D.T) * mixedBracket p.1 p.2 ^ P.s)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ _ := hsq
    _ = gevreyMomentSupConst d P q 0 D.M ^ 2 *
        gevreyMajorant d (2 * lam P D.T) P.s (2 * rho) p := by
      rw [sobolevWeight_apply, mul_pow, mul_pow, hp, he, gevreyMajorant]
      ring

end
end Limit
end LandauDamping
