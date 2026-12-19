import LandauDamping.Gevrey.InitialBounds
import LandauDamping.Gevrey.SmallDataAt

/-!
# Initial bootstrap bounds at an enclosing datum radius

This module supplies the initial energy estimate for `SmallDataAt P mu` whenever `mu` encloses
the solution weight's initial radius `lam P 0`.
-/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox

variable {d : ℕ}

/-- The initial energy is bounded by small data measured at any radius above `lam P 0`. -/
theorem Ener_eps_zero_le_at (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    {mu : ℝ} (hmu : lam P 0 ≤ mu)
    (eps0 : ℝ) (hsmall : SmallDataAt P mu fin eps0)
    (hinit : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), fcoeff 0 alpha = fin alpha) :
    Ener_eps P fcoeff 0 ≤ eps0 := by
  rw [Ener_eps_zero_eq]
  refine le_trans (Finset.sum_le_sum ?_) hsmall.budget
  intro alpha halpha
  rw [hinit alpha halpha]
  exact gevreyNormB_zero_le_sharpAt_of_lam_zero_le P hmu (hsmall.finite alpha halpha)

/-- Both bootstrap quantities satisfy their initial bounds at any radius above `lam P 0`. -/
theorem initial_bounds_at (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (rhohat : ℝ → LatticeVec d → ℂ)
    {mu : ℝ} (hmu : lam P 0 ≤ mu)
    (eps0 : ℝ) (hsmall : SmallDataAt P mu fin eps0)
    (hinit : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), fcoeff 0 alpha = fin alpha) :
    Rho_eps P rhohat 0 = 0 ∧ Ener_eps P fcoeff 0 ≤ eps0 :=
  ⟨Rho_eps_zero P rhohat, Ener_eps_zero_le_at P fin fcoeff hmu eps0 hsmall hinit⟩

end LandauDamping
