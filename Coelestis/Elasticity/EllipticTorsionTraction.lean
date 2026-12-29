import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.Tactic

/-!
# Traction-free lateral boundary of an elliptic torsion shaft (EA-31)

Evaluate the imported Prandtl stress function's shear stresses against
the outward normal direction of each concentric elliptical level surface.
The axial traction is zero by cancellation. On the physical lateral wall the
normal is a nonzero multiple of that direction, so the boundary condition holds.

Appended (EA-31.2, EA-31.3): for the imported circular and elliptic Prandtl functions, which
vanish on the boundary, the torque equals twice the integral of the stress function over the
cross-section (disk of radius `R ≥ 0`, ellipse with semiaxes `a, b > 0`).
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion

/-- The axial shear traction of the elliptic Prandtl shaft vanishes along the lateral normal. -/
theorem elliptic_torsion_lateral_traction_zero (μ α a b : ℝ) (x : Fin 3 → ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    (x 0 / a ^ 2) * pd (ellipPhi μ α a b) 1 x -
      (x 1 / b ^ 2) * pd (ellipPhi μ α a b) 0 x = 0 := by
  unfold ellipPhi
  simp (disch := fun_prop) [pd_mul, pd_const, pd_sq, pd_sub', pd_add', pd_coord,
    pd_neg', div_eq_mul_inv]
  ring

-- ===== Appended 2026-12-25 by Claude Opus 5.5 medium (EA-31.2, EA-31.3; restores EA-19) =====

section PrandtlTorqueIntegral

open MeasureTheory Real

/-- `∫∫_{disk R} (R² - x₁² - x₂²) = π R⁴ / 2`, in polar coordinates. -/
private lemma torsion_disk_paraboloid_integral {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in disk R, (R ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) = π * R ^ 4 / 2 := by
  rw [← integral_indicator (measurableSet_disk R), ← integral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target,
      p.1 • (disk R).indicator (fun p : ℝ × ℝ => R ^ 2 - (p.1 ^ 2 + p.2 ^ 2))
        (polarCoord.symm p) =
      (Set.Iic R).indicator (fun r => R ^ 2 * r - r ^ 3) p.1 * (fun _ => (1 : ℝ)) p.2 :=
    fun p hp => by
    have h1 : 0 < p.1 := hp.1
    have hs : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      have := sin_sq_add_cos_sq p.2
      linear_combination p.1 ^ 2 * this
    by_cases h : p.1 ≤ R
    · have hd : polarCoord.symm p ∈ disk R := by
        simp only [disk, polarCoord_symm_apply, Set.mem_ofPred_eq, hs]
        exact pow_le_pow_left₀ h1.le h 2
      rw [Set.indicator_of_mem hd, Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      simp only [polarCoord_symm_apply, hs, smul_eq_mul]
      ring
    · have hd : polarCoord.symm p ∉ disk R := by
        simp only [disk, polarCoord_symm_apply, Set.mem_ofPred_eq, hs, not_le]
        exact pow_lt_pow_left₀ (lt_of_not_ge h) hR two_ne_zero
      rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem (by simpa using h)]
      simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet key]
  have hp := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    ((Set.Iic R).indicator (fun r => R ^ 2 * r - r ^ 3)) (fun _ => (1 : ℝ))
    (Set.Ioi 0) (Set.Ioo (-π) π)
  rw [← Measure.volume_eq_prod] at hp
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π, _ = _
  rw [hp, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hR]
  have hI : (∫ x in (0 : ℝ)..R, R ^ 2 * x - x ^ 3) = R ^ 4 / 4 := by
    rw [intervalIntegral.integral_sub (f := fun x : ℝ => R ^ 2 * x) (g := fun x : ℝ => x ^ 3)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  rw [hI]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [pi_pos])]
  ring

/-- **Prandtl torque formula for the circular shaft**: the torque of the Prandtl stresses equals
twice the integral of the stress function `Φ`, which vanishes on the boundary circle
(`circ_boundary`). -/
theorem circ_torque_eq_two_integral_prandtl (μ α R : ℝ) (hR : 0 ≤ R) :
    torque (pd (circPhi μ α R) 1) (fun x => -pd (circPhi μ α R) 0 x) (disk R) =
      2 * ∫ p in disk R, circPhi μ α R (pt p) := by
  have hΦ : ∀ p : ℝ × ℝ, circPhi μ α R (pt p) = μ * α / 2 * (R ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) :=
    fun p => by simp only [circPhi, pt]; simp; ring
  simp only [hΦ]
  rw [integral_const_mul, torsion_disk_paraboloid_integral hR, torque_circ hR]
  ring

/-- **Prandtl torque formula for the elliptical bar**: the torque of the Prandtl stresses equals
twice the integral of the stress function `Φ`, which vanishes on the boundary ellipse
(`ellip_boundary`). -/
theorem ellip_torque_eq_two_integral_prandtl (μ α a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    torque (pd (ellipPhi μ α a b) 1) (fun x => -pd (ellipPhi μ α a b) 0 x) (ellipse a b) =
      2 * ∫ p in ellipse a b, ellipPhi μ α a b (pt p) := by
  have h : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [torque_ellip ha hb, setIntegral_ellipse ha hb (by unfold ellipPhi pt; fun_prop)]
  have hΦ : ∀ q : ℝ × ℝ, ellipPhi μ α a b (pt (a * q.1, b * q.2)) =
      μ * α * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) * (1 ^ 2 - (q.1 ^ 2 + q.2 ^ 2)) := fun q => by
    simp only [ellipPhi, pt]
    simp
    field_simp
    ring
  simp only [hΦ]
  rw [integral_const_mul, torsion_disk_paraboloid_integral zero_le_one]
  field_simp

end PrandtlTorqueIntegral

end Coelestis.Elasticity
