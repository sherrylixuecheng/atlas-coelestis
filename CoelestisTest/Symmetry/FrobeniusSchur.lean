import Coelestis.Symmetry.FrobeniusSchur

/-!
# SY-16 · Frobenius–Schur indicator checks

The trivial representation on one complex dimension has indicator `+1`. Ordinary complex
conjugation provides an antiunitary commuting with this irreducible representation and squaring
to the identity. This witnesses the hypotheses of the time-reversal compatibility statement.
-/

open scoped ComplexConjugate
open Module Representation Coelestis.Symmetry

namespace CoelestisTest.Symmetry

private noncomputable abbrev trivialLine : Representation ℂ PUnit ℂ :=
  Representation.trivial ℂ PUnit ℂ

private instance : IsIrreducible trivialLine := by
  have : IsSimpleOrder (Submodule ℂ ℂ) :=
    is_simple_module_of_finrank_eq_one (CommSemiring.finrank_self ℂ)
  have : Nontrivial (Subrepresentation trivialLine) :=
    ⟨⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩⟩
  exact ⟨fun S => (eq_bot_or_eq_top S.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊥) h)
    (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊤) h)⟩

private def conjugation : ℂ →ₗ⋆[ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := fun c x => map_mul (starRingEnd ℂ) c x

example : frobeniusSchurIndicator trivialLine = 1 := by
  simp [frobeniusSchurIndicator, Representation.character, Representation.trivial]

example : frobeniusSchurIndicator trivialLine = (1 : ℂ) := by
  refine frobeniusSchur_eq_timeReversal_square trivialLine ?_ conjugation ?_ ?_ 1 ?_
  · intro g x y
    rfl
  · intro x y
    change inner ℂ (conj x) (conj y) = conj (inner ℂ x y)
    simp [RCLike.inner_apply]
  · intro g x
    rfl
  · intro x
    simp [conjugation]

end CoelestisTest.Symmetry
