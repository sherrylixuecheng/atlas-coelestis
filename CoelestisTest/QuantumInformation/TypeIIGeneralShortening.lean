import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Coelestis.QuantumInformation.TypeIIGeneralShortening

/-! # QI-107 tests

The two-qubit Bell state with stabilizers `XX`, `ZZ` is a binary Type II `[[2,0,2]]` stabilizer
state. All three hypotheses of `typeII_shortening_at` (code, distance `2`, Type II) are
discharged by finite checks over `Fp 2`, and the theorem is applied at coordinate `0`. The
abstract length-4 instance of the original test is kept. -/

open Coelestis.QuantumInformation

open QecCert

example (H : Fin (1 * (4 - 0)) → SympVec (Fp 2) 4)
    (hcode : IsStabilizerCode (Fp 2) (Fp 2) 4 0 2 H) (hType : IsTypeIIBinary H) :
    ∃ H' : Fin (1 * (3 - 1)) → SympVec (Fp 2) 3,
      IsPureStabilizerCode (Fp 2) (Fp 2) 3 1 1 H' ∧ IsTypeIIBinary H' :=
  typeII_shortening_at (n := 3) (d := 2) (by norm_num) 0 H hcode hType

namespace CoelestisTest.QuantumInformation.TypeIIGeneralShortening

/-- Bell-state stabilizers: row `0` is `XX`, row `1` is `ZZ`. -/
private def bell : Fin 2 → SympVec (Fp 2) 2 :=
  ![⟨![1, 1], ![0, 0]⟩, ⟨![0, 0], ![1, 1]⟩]

private theorem fin2_eta (f : Fin 2 → Fp 2) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

private theorem sympVec2_eta (v : SympVec (Fp 2) 2) :
    v = ⟨![v.x 0, v.x 1], ![v.z 0, v.z 1]⟩ := by
  cases v with
  | mk x z =>
    show SympVec.mk x z = SympVec.mk ![x 0, x 1] ![z 0, z 1]
    rw [← fin2_eta x, ← fin2_eta z]

private theorem bell_isotropic : IsTraceIsotropic (Fp 2) bell := by
  unfold IsTraceIsotropic
  decide

private theorem bell_indep : LinearIndepSymp (Fp 2) bell := by
  have key : ∀ a b : Fp 2, linCombSymp ![a, b] bell = 0 → a = 0 ∧ b = 0 := by decide
  intro c hc
  rw [fin2_eta c] at hc
  obtain ⟨h0, h1⟩ := key _ _ hc
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem bell_distance :
    ∀ v : SympVec (Fp 2) 2, IsNontrivialLogical (Fp 2) 0 bell v → 2 ≤ sympWeight v := by
  have key : ∀ a b c e : Fp 2,
      (∀ i : Fin 2, traceSympForm (K := Fp 2) (bell i) (⟨![a, b], ![c, e]⟩ : SympVec (Fp 2) 2) = 0) →
      (⟨![a, b], ![c, e]⟩ : SympVec (Fp 2) 2) ≠ 0 →
      2 ≤ sympWeight (⟨![a, b], ![c, e]⟩ : SympVec (Fp 2) 2) := by
    decide
  intro v hv
  unfold IsNontrivialLogical at hv
  rw [if_pos (rfl : (0 : ℕ) = 0)] at hv
  obtain ⟨hdual, hne⟩ := hv
  rw [sympVec2_eta v] at hdual hne ⊢
  exact key (v.x 0) (v.x 1) (v.z 0) (v.z 1) hdual hne

/-- The Bell state is a `[[2,0,2]]` binary stabilizer state. -/
private theorem bell_code : IsStabilizerCode (Fp 2) (Fp 2) 2 0 2 bell :=
  ⟨Nat.zero_le 2, ⟨bell_indep, bell_isotropic⟩, bell_distance⟩

/-- The Bell state is Type II: both generators have even weight. -/
private theorem bell_typeII : IsTypeIIBinary bell :=
  (binary_typeII_iff_rows_even bell_isotropic).2 (by decide)

/-- Headline theorem (QI-107.1) with every hypothesis discharged: shortening the Bell state
at coordinate `0` yields a pure one-qubit Type II code of length `1`. -/
example :
    ∃ H' : Fin (1 * (1 - 1)) → SympVec (Fp 2) 1,
      IsPureStabilizerCode (Fp 2) (Fp 2) 1 1 (2 - 1) H' ∧ IsTypeIIBinary H' :=
  typeII_shortening_at (n := 1) (d := 2) le_rfl 0 bell bell_code bell_typeII

/-- Known answers: `XX` has weight `2`, `XX` and `ZZ` commute, `X` and `Z` anticommute. -/
example : sympWeight (bell 0) = 2 := by decide

example : sympForm (bell 0) (bell 1) = 0 := by decide

example :
    sympForm (⟨![1, 0], ![0, 0]⟩ : SympVec (Fp 2) 2) ⟨![0, 0], ![1, 0]⟩ = 1 := by
  decide

end CoelestisTest.QuantumInformation.TypeIIGeneralShortening
