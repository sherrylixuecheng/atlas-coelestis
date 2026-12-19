import Mathlib

/-!
# CP-20 · Switching finite Ising current assignments along a prescribed path

Represent parallel current units by labelled edge copies. A fixed
path of edge copies is switched between the two colors by symmetric
difference. This toggles source parity at exactly the odd-degree
vertices of the path. Switching is an exact bijection of colorings
with the corresponding source constraints. The weighted current
expansion and construction of a suitable path from a connectivity
event are separate parts of the random-current argument.
-/

set_option autoImplicit false
open Set
open scoped symmDiff

namespace Coelestis.CriticalPhenomena

noncomputable def isingCurrentParity {E V : Type*} (incident : V → Set E) (C : Set E) (v : V) : ℕ :=
  (C ∩ incident v).ncard % 2

theorem ising_current_path_toggle {E V : Type*} [Finite E]
    (incident : V → Set E) (C P : Set E) (v : V) :
    isingCurrentParity incident (C ∆ P) v =
      (isingCurrentParity incident C v + isingCurrentParity incident P v) % 2 := by
  sorry
theorem ising_current_switch_equiv {E V : Type*} [Finite E]
    (incident : V → Set E) (P allowed : Set E) (hP : P ⊆ allowed)
    (b : V → ℕ) (hb : ∀ v, b v < 2) :
    Nonempty ({C : Set E // C ⊆ allowed ∧ ∀ v, isingCurrentParity incident C v = b v} ≃
      {C : Set E // C ⊆ allowed ∧ ∀ v, isingCurrentParity incident C v =
        (b v + isingCurrentParity incident P v) % 2}) := by
  sorry
end Coelestis.CriticalPhenomena
