import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Absolute-value limit superior for the Mermin–Wagner estimates

The ring and square-torus estimates convert an eventual absolute bound on a real sequence
to upper and lower bounds on its absolute-value limit superior.
-/

set_option autoImplicit false
open Filter

namespace Coelestis.CriticalPhenomena

/-- An eventual bound pins the limit superior of absolute values between 0 and the bound. -/
theorem mw_limsup_abs_le {u : ℕ → ℝ} {G : ℝ} (h : ∀ᶠ n in atTop, |u n| ≤ G) :
    0 ≤ limsup (fun n => |u n|) atTop ∧ limsup (fun n => |u n|) atTop ≤ G :=
  ⟨le_limsup_of_frequently_le (Frequently.of_forall fun n => abs_nonneg (u n))
      (isBoundedUnder_of_eventually_le h),
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => abs_nonneg (u n)) h⟩

end Coelestis.CriticalPhenomena
