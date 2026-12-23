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

/-- The sign representation of `S₂` on `ℂ`: `π ↦ sign(π)`. -/
private noncomputable def signRep : Representation ℂ (Equiv.Perm (Fin 2)) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    (((Units.coeHom ℂ).comp (Units.map (Int.castRingHom ℂ).toMonoidHom)).comp Equiv.Perm.sign)

private theorem signRep_apply (π : Equiv.Perm (Fin 2)) (z : ℂ) :
    signRep π z = (Equiv.Perm.sign π : ℂ) * z := by
  simp [signRep]

private theorem signRep_character (π : Equiv.Perm (Fin 2)) :
    signRep.character π = Equiv.Perm.sign π := by
  unfold Representation.character signRep
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.trace_one]
  simp

private instance : IsIrreducible signRep := by
  have : IsSimpleOrder (Submodule ℂ ℂ) :=
    is_simple_module_of_finrank_eq_one (CommSemiring.finrank_self ℂ)
  have : Nontrivial (Subrepresentation signRep) :=
    ⟨⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩⟩
  exact ⟨fun S => (eq_bot_or_eq_top S.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊥) h)
    (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊤) h)⟩

/-- Known answer for a nontrivial group: the sign representation of `S₂` has indicator
`(1/2) (χ(1) + χ(τ²)) = (1/2) (1 + 1) = 1`. -/
example : frobeniusSchurIndicator signRep = 1 := by
  norm_num [frobeniusSchurIndicator, signRep_character, Fintype.card_perm, Nat.factorial,
    Int.units_sq]

/-- The same value through the time-reversal theorem: complex conjugation commutes with the
real sign representation of `S₂` and squares to `+1`. -/
example : frobeniusSchurIndicator signRep = 1 := by
  refine frobeniusSchur_eq_timeReversal_square signRep ?_ conjugation ?_ ?_ 1 ?_
  · intro g x y
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
      simp [signRep_apply, h, RCLike.inner_apply]
  · intro x y
    change inner ℂ (conj x) (conj y) = conj (inner ℂ x y)
    simp [RCLike.inner_apply]
  · intro g x
    simp [conjugation, signRep_apply]
  · intro x
    simp [conjugation]

end CoelestisTest.Symmetry
