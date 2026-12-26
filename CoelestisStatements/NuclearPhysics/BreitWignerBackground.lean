import CoelestisStatements.NuclearPhysics.BreitWigner

import Mathlib.Tactic

/-!
# NP-06 · The one-pole elastic profile with a background phase

For `S(E) = e^{2iδ} (E − E_r − iΓ/2)/(E − E_r + iΓ/2)` the elastic quantity `|1 − S|²/4` equals
`((E − E_r) sin δ − (Γ/2) cos δ)² / ((E − E_r)² + Γ²/4)`. At `E = E_r` its value is `cos² δ`, so it
is the Lorentzian `breitWignerProfile` at every energy exactly when `sin δ = 0`. If `sin δ ≠ 0` it
vanishes at `E = E_r + (Γ/2) cos δ / sin δ`, so it is not a Lorentzian of any centre and width.

Assumptions: `Γ > 0`, real energies, one isolated pole, constant background phase `δ`.
Not covered: energy-dependent widths or backgrounds, inelastic channels.

Proof sketch: write `e^{2iδ}` with `cos δ`, `sin δ` and clear the denominator.

Catalogue id: NP-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex

/-- The elastic profile for an arbitrary constant background phase. -/
theorem breitWigner_background_profile (δ E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 =
      ((E - Er) * Real.sin δ - Γ / 2 * Real.cos δ) ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4) := by
  sorry

/-- At the pole energy the elastic quantity is `cos² δ`. -/
theorem breitWigner_background_at_resonance (δ Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS δ Er Er Γ‖ ^ 2 / 4 = Real.cos δ ^ 2 := by
  sorry

/-- The Lorentzian profile holds at all energies exactly when the background phase is a multiple
of `π`, written as `sin δ = 0`. -/
theorem breitWigner_lorentzian_iff_sin_eq_zero (δ Er Γ : ℝ) (hΓ : 0 < Γ) :
    (∀ E, ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er Γ) ↔
      Real.sin δ = 0 := by
  sorry

/-- With `sin δ ≠ 0` the elastic quantity has an exact zero at a finite energy. -/
theorem breitWigner_background_zero (δ Er Γ : ℝ) (hΓ : 0 < Γ) (hSin : Real.sin δ ≠ 0) :
    ‖1 - breitWignerS δ (Er + Γ / 2 * (Real.cos δ / Real.sin δ)) Er Γ‖ ^ 2 / 4 = 0 := by
  sorry

/-- Counterexample to dropping `δ_bg = 0`: no centre and positive width give a Lorentzian. -/
theorem breitWigner_background_not_lorentzian (δ Er Γ : ℝ) (hΓ : 0 < Γ) (hSin : Real.sin δ ≠ 0) :
    ¬ ∃ Er' Γ' : ℝ, 0 < Γ' ∧
      ∀ E, ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er' Γ' := by
  sorry

end Coelestis.NuclearPhysics
