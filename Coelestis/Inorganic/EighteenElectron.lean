import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic

/-!
# Electron counting and nine-orbital saturation (IC-08)

For a mononuclear complex with only L and X donor functions, L contributes two electrons
in both conventions. X contributes one in neutral counting and two as an anionic donor in
ionic counting. The total charge and each X donor's formal charge give the metal oxidation
state. The counts agree by cancellation of the oxidation-state correction.

In an orbital model that places the counted electrons in nine spatial valence orbitals
(one s, three p and five d in the metal valence basis), Pauli capacities bound each orbital's
occupation by two. The total reaches eighteen exactly when every orbital is doubly occupied.
This model assumes confinement to the nine orbitals and gives no energetic stability criterion.
Metal–metal bonds, Z acceptor functions, orbital-energy ordering, and spin-state selection
in larger spaces are outside its scope.
-/

namespace Coelestis.Inorganic

open scoped BigOperators

/-- Formal valence count from neutral L (two-electron) and X (one-electron) fragments.
A positive total complex charge removes electrons. -/
def neutralLXCount (group : ℕ) (charge : ℤ) (l x : ℕ) : ℤ :=
  (group : ℤ) + 2 * (l : ℤ) + (x : ℤ) - charge

/-- Formal valence count with an ionic metal center and two-electron L and X donors. -/
def ionicLXCount (group : ℕ) (oxidation : ℤ) (l x : ℕ) : ℤ :=
  (group : ℤ) - oxidation + 2 * (l : ℤ) + 2 * (x : ℤ)

/-- Charge balance makes both L/X electron counts agree. -/
theorem lx_electron_counts_agree (group l x : ℕ) {oxidation charge : ℤ}
    (hChargeBalance : oxidation - (x : ℤ) = charge) :
    ionicLXCount group oxidation l x = neutralLXCount group charge l x := by
  unfold ionicLXCount neutralLXCount
  omega

/-- With at most two electrons per orbital, eighteen electrons in the nine-orbital space
are equivalent to complete double occupation. -/
theorem nine_orbital_saturation (occupation : Fin 9 → ℕ)
    (hPauli : ∀ i, occupation i ≤ 2) :
    (∑ i, occupation i) = 18 ↔ ∀ i, occupation i = 2 := by
  have hCapacity : (∑ _i : Fin 9, (2 : ℕ)) = 18 := by simp
  constructor
  · intro hTotal i
    by_contra hOccupation
    have hBelow : occupation i < 2 := lt_of_le_of_ne (hPauli i) hOccupation
    have hSumBelow : (∑ j, occupation j) < ∑ _j : Fin 9, (2 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hPauli j) ⟨i, Finset.mem_univ i, hBelow⟩
    rw [hTotal, hCapacity] at hSumBelow
    exact (lt_irrefl 18) hSumBelow
  · intro hFull
    simpa only [hFull] using hCapacity

end Coelestis.Inorganic
