import Coelestis.Plasma.MHDNegativeEnergy

/-!
# PL-10 · Unbounded displacement from negative perturbation energy

The release-from-rest estimate implies that a strictly negative initial
potential energy produces arbitrarily large squared displacement.  This is a
conditional instability statement for the supplied global trajectory.  It does
not construct the MHD force operator or an eigenmode.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every prescribed squared amplitude is exceeded at some nonnegative time. -/
theorem exists_time_norm_sq_gt_of_negative_potential
    (A : H →L[ℝ] H) (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (q v : ℝ → H) (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-A (q t)) t) (hRest : v 0 = 0)
    (hNeg : ⟪q 0, A (q 0)⟫_ℝ < 0) (C : ℝ) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 ≤ t ∧ C < ‖q t‖ ^ 2 := by
  let E : ℝ := ⟪q 0, A (q 0)⟫_ℝ
  let R : ℝ := (C + ‖q 0‖ ^ 2) / (-E)
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
  have hEn : 0 < (n : ℝ) := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right R 1) hn
    exact this
  have hnR : R < (n : ℝ) := lt_of_le_of_lt (le_max_left R 1) hn
  have hsq : (C + ‖q 0‖ ^ 2) < (-E) * (n : ℝ) ^ 2 := by
    have hratio : C + ‖q 0‖ ^ 2 < (-E) * (n : ℝ) := by
      dsimp [R] at hnR
      have hEpos : 0 < -E := neg_pos.mpr hNeg
      field_simp [hEpos.ne'] at hnR
      nlinarith
    have hnone : (1 : ℝ) ≤ (n : ℝ) := le_of_lt hEn
    nlinarith
  have hbound := mhd_displacement_sq_ge_of_release_from_rest
    A hSym q v hq hv hRest (t := (n : ℝ)) (by positivity)
  refine ⟨(n : ℝ), by positivity, ?_⟩
  dsimp [E] at hsq hbound
  nlinarith

end Coelestis.Plasma
