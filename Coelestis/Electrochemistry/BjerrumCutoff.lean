import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EC-27 · Bjerrum cutoff from the radial Boltzmann weight

For an oppositely charged pair with dimensionless Coulomb potential
`−L/r`, `L>0`, the unnormalised radial density in three dimensions is
`r² exp(L/r)` up to a positive constant. Its derivative has the sign of
`2r−L`, implying a unique minimum at `L/2`. This is the pair-model
cutoff criterion. The overall electrolyte density and association
thermodynamics are outside the radial model.
-/
namespace Coelestis.Electrochemistry

open Real Set

/-- Boltzmann-weighted density of radial shells, omitting the constant factor. -/
noncomputable def bjerrumRadialWeight (L r : ℝ) : ℝ :=
  r ^ 2 * exp (L / r)

/-- Differentiation isolates the sign of the radial slope. -/
theorem bjerrumRadialWeight_hasDerivAt (L : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (bjerrumRadialWeight L) (exp (L / r) * (2 * r - L)) r := by
  have hd := ((hasDerivAt_id r).pow 2).mul
    (((hasDerivAt_const r L).div (hasDerivAt_id r) hr.ne').exp)
  convert hd using 1
  · funext t
    rfl
  · simp only [id_eq, Pi.div_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat,
      pow_one, mul_one, zero_mul, zero_sub]
    field_simp
    ring

/-- The three-dimensional radial weight has a strict global minimum at
the Bjerrum cutoff on positive radii. -/
theorem bjerrum_cutoff_strict_min {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (h : r ≠ L / 2) :
    bjerrumRadialWeight L (L / 2) < bjerrumRadialWeight L r := by
  have hMid : 0 < L / 2 := half_pos hL
  obtain hr' | hr' := lt_or_gt_of_ne h
  · have hAnti : StrictAntiOn (bjerrumRadialWeight L) (Ioc 0 (L / 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · intro x hx
        exact (bjerrumRadialWeight_hasDerivAt L hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(bjerrumRadialWeight_hasDerivAt L hx.1).deriv]
        exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith [hx.2])
    exact hAnti ⟨hr, hr'.le⟩ ⟨hMid, le_rfl⟩ hr'
  · have hMono : StrictMonoOn (bjerrumRadialWeight L) (Ici (L / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · intro x hx
        exact (bjerrumRadialWeight_hasDerivAt L (hMid.trans_le hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(bjerrumRadialWeight_hasDerivAt L (hMid.trans hx)).deriv]
        exact mul_pos (exp_pos _) (by linarith [mem_Ioi.mp hx])
    exact hMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr'.le) hr'

end Coelestis.Electrochemistry
