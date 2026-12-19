import LandauDamping.Gevrey.Density.Assembly
import LandauDamping.Limit.Admissible

/-! # Nonempty regularization window at admissible equilibrium data -/
namespace LandauDamping
open CylinderFourier FieldTrace Geometry PeriodicBox
variable {d : ℕ}

/-- The density defect constant is nonnegative at nonnegative data constants. -/
theorem Density.CdefFlat_nonneg (P : LDParameters d) {C_W' G0 : ℝ}
    (hCW : 0 ≤ C_W') (hG : 0 ≤ G0) : 0 ≤ Density.CdefFlat P C_W' G0 := by
  have hL : 0 ≤ Density.Lam0 P C_W' G0 := Density.Lam0_nonneg P hCW hG
  have hp : 0 < P.sstar := Density.sstar_pos P
  have hr : 0 < (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) := by
    apply Real.rpow_pos_of_pos
    have := Density.lam1_sub_lam_zero_pos P
    positivity
  have hgam : 0 < Real.Gamma (1 + 1 / P.sstar) :=
    Real.Gamma_pos_of_pos (by positivity)
  unfold Density.CdefFlat
  positivity

/-- The corrected threshold is positive at every admissible equilibrium, including zero defect. -/
theorem Limit.EquilibriumClass.density_eps1_pos
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : Limit.EquilibriumClass P W C_W f0) (hCW : 0 ≤ C_W) :
    0 < Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 := by
  apply Density.eps1_pos
  · exact Volterra.Resolvent.Cres_nonneg P
      (Volterra.Resolvent.kappa0_nonneg hCW EC.hC_f0 EC.hlam0)
      (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
  · exact Density.CdefFlat_nonneg P hCW
      ((norm_nonneg _).trans (EC.f0hat_le_G0 0))

end LandauDamping
