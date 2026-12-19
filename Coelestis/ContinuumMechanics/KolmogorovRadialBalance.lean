import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Integrated inertial-range balance (FL-15)

For stationary homogeneous isotropic incompressible turbulence, the idealized inertial
balance for the longitudinal third-order structure function S₃ is
(r⁴ S₃)' = -4 ε r⁴. This module assumes that scalar balance on (0, R) and regularity
of S₃ at zero. The weighted difference from the four-fifths profile has derivative
zero and vanishes at zero. The velocity-field derivation, forcing and viscosity
corrections, and justification of the inertial limit are outside this statement.
-/

namespace Coelestis.ContinuumMechanics

/-- Integration of the radial inertial balance with regularity at the origin. -/
theorem kolmogorov_four_fifths_of_radial_balance {S₃ : ℝ → ℝ} {ε R : ℝ}
    (hR : 0 < R) (horigin : ContinuousAt S₃ 0)
    (hbalance : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt (fun t ↦ t ^ 4 * S₃ t) (-4 * ε * r ^ 4) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    S₃ r = -(4 / 5 : ℝ) * ε * r := by
  let F : ℝ → ℝ := fun t ↦ t ^ 4 * S₃ t + (4 / 5 : ℝ) * ε * t ^ 5
  have hderiv : ∀ t ∈ Set.Ioo 0 R, HasDerivAt F 0 t := by
    intro t ht
    convert (hbalance t ht).add (((hasDerivAt_id t).pow 5).const_mul ((4 / 5 : ℝ) * ε)) using 1
    · funext x
      simp only [F, Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num
      ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) R).isPreconnected
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv)
  have hcont : ContinuousAt F 0 :=
    ((continuousAt_id.pow 4).mul horigin).add
      (continuousAt_const.mul (continuousAt_id.pow 5))
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo 0 R) := by
    rw [closure_Ioo hR.ne]
    exact ⟨le_rfl, hR.le⟩
  have hc0 := hcont.continuousWithinAt.eq_const_of_mem_closure h0 hc
  have hzero : c = 0 := by simpa [F] using hc0.symm
  have hweighted : r ^ 4 * (S₃ r + (4 / 5 : ℝ) * ε * r) = 0 := by
    calc
      _ = F r := by dsimp [F]; ring
      _ = 0 := (hc r hr).trans hzero
  have hpower : r ^ 4 ≠ 0 := pow_ne_zero _ hr.1.ne'
  have h := (mul_eq_zero.mp hweighted).resolve_left hpower
  linarith

end Coelestis.ContinuumMechanics
