import Coelestis.Symmetry.CharacterTable
import CoelestisTest.Symmetry.IsotypicProjector

/-!
# Tests for SY-22 (character identities for a given complete family)

* Non-vacuity: for the trivial group `Unit`, the trivial representation on `ℂ` is irreducible and
  forms a complete set of pairwise non-isomorphic irreducibles, so the hypotheses of SY-22.1–SY-22.4
  hold together; SY-22.2 and SY-22.3 then give `1² = 1` and one conjugacy class.
* Known answer for the regular representation: on `S₂`, translating the delta function at `1` by
  the swap and evaluating at the swap gives `1`.
-/

namespace Coelestis.Symmetry.Test.CharacterTable

open Module Representation

/-- For the trivial group every irreducible representation is isomorphic to the trivial one on
`ℂ` (completeness hypothesis of SY-22). -/
private theorem unit_complete : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ Unit U), τ.IsIrreducible →
      ∃ _i : Unit, Nonempty (τ.Equiv (Representation.trivial ℂ Unit ℂ)) := by
  intro U _ _ _ τ _
  refine ⟨(), ?_⟩
  have hU : finrank ℂ U = finrank ℂ ℂ := by
    rw [IsIrreducible.finrank_eq_one_of_isMulCommutative τ, finrank_self]
  let e : U ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq U ℂ hU
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  ext u
  obtain rfl : g = 1 := rfl
  simp only [LinearMap.comp_apply, map_one, one_apply_eq_self]

/-- SY-22.2 on the trivial group: `∑ d_i² = |G|` with one one-dimensional irreducible. -/
example : ∑ _i : Unit, finrank ℂ ℂ ^ 2 = Fintype.card Unit :=
  sum_finrank_sq_eq_card (Wι := fun _ => ℂ) (fun _ => Representation.trivial ℂ Unit ℂ)
    (fun _ _ _ => rfl) unit_complete

/-- SY-22.3 on the trivial group: it has exactly one conjugacy class. -/
example : Nat.card (ConjClasses Unit) = 1 := by
  rw [← card_irreducibles_eq_card_conjClasses (Wι := fun _ => ℂ)
    (fun _ => Representation.trivial ℂ Unit ℂ) (fun _ _ _ => rfl) unit_complete]
  simp

/-- Known answer: `(swap · δ₁)(swap) = δ₁(swap⁻¹ swap) = 1` in the regular representation of
`S₂`. -/
example : regularRep (Equiv.swap (0 : Fin 2) 1)
    (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : ℂ) else 0) (Equiv.swap 0 1) = 1 := by
  simp [regularRep_apply]

end Coelestis.Symmetry.Test.CharacterTable
