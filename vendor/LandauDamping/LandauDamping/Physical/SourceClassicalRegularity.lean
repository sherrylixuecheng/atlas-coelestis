import LandauDamping.Limit.EpsilonLimit.GlobalSolution
import LandauDamping.Limit.EpsilonLimit.GlobalTraceContinuity
import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity

/-! # Joint regularity of the constructed physical solution -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry PeriodicBox PeriodicSynthesis Set
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- The physical field is jointly continuous through both time endpoints of a horizon. -/
theorem EpsilonLimitEquationSetup.continuousOn_physicalField_closed
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hT : 0 < D.toEpsilonLimitSetup.T) (j : Fin d) :
    ContinuousOn (fun q : ℝ × X d =>
      physicalField D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep q.1) q.1 q.2 j)
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  let Ca : ℝ := gevreySupConst d P 0 D.toEpsilonLimitSetup.M
  have hCa0 : 0 ≤ Ca :=
    gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg
  have hlam : 0 < lam P D.toEpsilonLimitSetup.T := lam_pos P _
  have hs : 0 < P.s := s_pos P
  let u : LatticeVec d → ℝ := fun k => D.toEpsilonLimitSetup.C_W * Ca *
    (latticeNorm k * Real.exp (-(lam P D.toEpsilonLimitSetup.T * latticeBracket k ^ P.s)))
  have hu : Summable u :=
    (summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d) hlam hs).mul_left _
  refine continuousOn_tsum (u := u) (fun k => ?_) hu (fun k q hq => ?_)
  · have ht := D.continuousOn_bareTrace_closed hT k
    have hc : ContinuousOn (fun q : ℝ × X d =>
        bareTrace (D.toEpsilonLimitSetup.limitCoeffRep q.1) q.1 k)
        (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
      exact ht.comp continuous_fst.continuousOn (fun q hq => hq.1)
    have he : ContinuousOn (fun q : ℝ × X d =>
        bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitCoeffRep q.1) q.1 k j)
        (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ Set.univ) := by
      simpa only [bareFieldCoeff, Pi.mul_def] using!
        ((continuousOn_const.mul continuousOn_const).mul continuousOn_const).mul hc
    exact he.mul (((continuous_latticeChar k).comp continuous_snd).continuousOn)
  · rw [norm_mul, norm_latticeChar, mul_one]
    exact (norm_bareFieldCoeff_le_of_gevrey hC.hgam hC.hCW.le hC.hW hCa0
      (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon hq.1 m xi)
      q.1 k j).trans (by
        have hline := latticeBracket_le_mixedBracket_onLine q.1 k
        have hr := Real.rpow_le_rpow
          (le_trans zero_le_one (one_le_latticeBracket k)) hline hs.le
        dsimp only [u]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.hCW.le hCa0)
        refine mul_le_mul_of_nonneg_left ?_ (latticeNorm_nonneg k)
        rw [Real.exp_le_exp]
        nlinarith)

/- The full horizon solution, including the equilibrium, is jointly `C¹` at every interior
space-time point. -/
set_option maxHeartbeats 1000000 in
-- Elaborating the two composed finite-dimensional derivatives needs a larger local budget.
theorem EpsilonLimitEquationSetup.contDiffAt_one_classicalSolution
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    ContDiffAt ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution r.1 r.2.1 r.2.2) p := by
  have heq : (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution r.1 r.2.1 r.2.2) = fun r =>
        (fourierModeNormalization d : ℂ)⁻¹ *
          (profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) r.2.2 +
            D.toEpsilonLimitSetup.classicalReconstruction r.1
              (r.2.1 - r.1 • euclideanToX r.2.2) r.2.2) := by
    rfl
  rw [heq]
  have hequil : ContDiffAt ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) r.2.2) p := by
    have hv := contDiff_profileReconstruction D.hasMixedGevreyDecay_f0 (0 : X d)
    exact (hv.of_le (by simp)).comp (velProj d).contDiff |>.contDiffAt
  have htransportAll : ContDiff ℝ 1 (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      (q.1, q.2.1 - q.1 • euclideanToXL d q.2.2, q.2.2)) := by
    fun_prop
  have htransport : ContDiffAt ℝ 1 (freeTransportMap d) p := by
    simpa only [freeTransportMap, euclideanToXL_apply] using! htransportAll.contDiffAt
  have hbasePert := D.contDiffAt_one_classicalReconstruction_prod
    (p := freeTransportMap d p) hp
  have hpert := hbasePert.comp p htransport
  exact contDiffAt_const.mul (hequil.add hpert)

/-- The global physical solution is jointly `C¹` at every positive time. -/
theorem GlobalEquationFamily.contDiffAt_one_globalClassicalSolution
    {P : LDParameters d} (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    {p : ℝ × X d × EuclideanSpace ℝ (Fin d)} (hp : 0 < p.1) :
    ContDiffAt ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      H.globalClassicalSolution r.1 r.2.1 r.2.2) p := by
  let n := Nat.ceil p.1 + 1
  have hpn : p.1 ∈ Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Ioo_horizonCeil hp
  exact ((H.horizon n).contDiffAt_one_classicalSolution hpn).congr_of_eventuallyEq
    (H.globalClassicalSolution_eventuallyEq hq hq0 n hpn p.2.1 p.2.2)

/-- The global physical solution is jointly `C¹` on the positive-time slab. -/
theorem GlobalEquationFamily.contDiffOn_one_globalClassicalSolution
    {P : LDParameters d} (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) :
    ContDiffOn ℝ 1 (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      H.globalClassicalSolution r.1 r.2.1 r.2.2)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  intro p hp
  exact (H.contDiffAt_one_globalClassicalSolution hq hq0 hp.1).contDiffWithinAt

end

end LandauDamping.Limit
