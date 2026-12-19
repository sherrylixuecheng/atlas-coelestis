import ContinuumMechanics.Elastostatics.Variational
import Mathlib.Tactic

/-!
# Charge continuity from macroscopic Maxwell equations (EL-51)

For differentiable macroscopic electric displacement D, magnetic intensity H,
and free current J, use the equations div D = ρ and curl H − ∂ₜ D = J.
Commuting space-time derivatives cancels the displacement divergence and
commuting the spatial derivatives cancels div curl. This derivation requires
no constitutive relation for the medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- Macroscopic Gauss and Ampère–Maxwell equations imply free-charge continuity. -/
theorem macroscopic_maxwell_free_charge_continuity
    (D H J : Fin 3 → (Fin 4 → ℝ) → ℝ) (ρ : (Fin 4 → ℝ) → ℝ)
    (hD : ∀ i, ContDiff ℝ 2 (D i)) (hH : ∀ i, ContDiff ℝ 2 (H i))
    (hGauss : ρ = fun x => ∑ i : Fin 3, pd (D i) i.succ x)
    (hAmpere : ∀ i : Fin 3, J i =
      pd (H (i + 2)) (i + 1).succ - pd (H (i + 1)) (i + 2).succ - pd (D i) 0) :
    ∀ x, pd ρ 0 x + (∑ i : Fin 3, pd (J i) i.succ x) = 0 := by
  sorry

end Coelestis.Electromagnetism
