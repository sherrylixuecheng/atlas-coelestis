import Mathlib.Tactic
import Coelestis.Inorganic.EighteenElectron

/-!
# IC-08 · Which neutral mononuclear carbonyls can reach eighteen electrons

**Theory.** `neutralLXCount group charge l x` is the formal count of `EighteenElectron`. A
neutral binary carbonyl has only two-electron donors: `charge = 0`, `x = 0`.

**Results.** Some number of CO ligands gives eighteen electrons exactly when the group number is
even and at most eighteen (`neutral_carbonyl_eighteen_iff`), and then `2 l = 18 - group`. For
vanadium (group 5) no neutral mononuclear carbonyl can, V(CO)₆ has 17 and its anion 18
(`vanadium_hexacarbonyl_count`); a Vaska-type d⁸ complex (group 9, three L, one X) has 16.
So the statement "every isolable mononuclear complex has count eighteen" is refuted by any
isolable compound of these compositions; the existence of the compounds is experimental input.

**Proof sketch.** Integer arithmetic.

**Not covered.** Stability, orbital energies, metal–metal bonds.
Catalogue id: IC-08 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- A neutral mononuclear binary carbonyl reaches eighteen electrons for some number of ligands
exactly when the group number is even and at most eighteen. -/
theorem neutral_carbonyl_eighteen_iff (group : ℕ) :
    (∃ l : ℕ, neutralLXCount group 0 l 0 = 18) ↔ Even group ∧ group ≤ 18 := by
  unfold neutralLXCount
  constructor
  · rintro ⟨l, h⟩
    refine ⟨⟨9 - l, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨k, hk⟩, hle⟩
    refine ⟨9 - k, ?_⟩
    omega

/-- V(CO)₆, its anion, any neutral V(CO)ₗ, and a square-planar d⁸ complex. -/
theorem vanadium_hexacarbonyl_count :
    neutralLXCount 5 0 6 0 = 17 ∧ neutralLXCount 5 (-1) 6 0 = 18 ∧
      (∀ l : ℕ, neutralLXCount 5 0 l 0 ≠ 18) ∧ neutralLXCount 9 0 3 1 = 16 := by
  refine ⟨by norm_num [neutralLXCount], by norm_num [neutralLXCount], fun l h => ?_,
    by norm_num [neutralLXCount]⟩
  unfold neutralLXCount at h
  omega

/-- Without the Pauli capacity the total alone does not fix the occupation of nine orbitals. -/
theorem nine_orbital_needs_capacity :
    ∃ occupation : Fin 9 → ℕ, (∑ i, occupation i) = 18 ∧ ¬ ∀ i, occupation i = 2 := by
  refine ⟨fun i => if i = 0 then 18 else 0, by simp, fun h => ?_⟩
  have h0 := h 0
  simp at h0

end Coelestis.Inorganic
