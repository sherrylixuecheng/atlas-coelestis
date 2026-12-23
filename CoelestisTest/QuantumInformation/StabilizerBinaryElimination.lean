import Coelestis.QuantumInformation.StabilizerBinaryElimination

/-! QI-125 tests for the binary symplectic row-operation interface.

One qubit is represented by its binary `(x, z)` pair; the commutation form is
`x z' + z x'` over `ZMod 2`.  The witnesses instantiate both preservation
theorems on a concrete tableau. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation
namespace StabilizerBinaryEliminationTest

/-- One-qubit binary tableau with the symplectic form `x z' + z x'`. -/
def oneQubit : BinarySymplecticTableau (Fin 2) (ZMod 2 × ZMod 2) where
  form a b := a.1 * b.2 + a.2 * b.1
  add_left a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  add_right a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  alternating a := by
    show a.1 * a.2 + a.2 * a.1 = 0
    rw [mul_comm a.2 a.1]
    exact ZModModule.add_self _

/-- Known answer: `X = (1,0)` and `Z = (0,1)` anticommute. -/
example : oneQubit.form (1, 0) (0, 1) = 1 := by decide

/-- Known answer: adding `X` to `Y` gives `Z` (`(1,1) + (1,0) = (0,1)`). -/
example : oneQubit.rowAdd ((1, 0) : ZMod 2 × ZMod 2) (1, 1) = (0, 1) := by decide

/-- Two copies of `Y = (1,1)`: a commuting block. -/
def yy : Fin 2 → ZMod 2 × ZMod 2 := fun _ => (1, 1)

private theorem yy_commute : ∀ i j, oneQubit.form (yy i) (yy j) = 0 :=
  fun _ _ => oneQubit.alternating (1, 1)

/-- Witness: the commuting hypotheses hold together, so row addition `1 := 1 + 0`
keeps the block commuting. -/
example : ∀ i j, oneQubit.form
    (Function.update yy 1 (oneQubit.rowAdd (yy 0) (yy 1)) i)
    (Function.update yy 1 (oneQubit.rowAdd (yy 0) (yy 1)) j) = 0 :=
  oneQubit.rowAdd_preserves_pairwise_commuting (source := 0) (target := 1)
    yy_commute (yy_commute 0)

/-- Witness: rows `Z, Z` have cleared x-coordinate, which survives row addition. -/
example : ∀ i (k : Unit), k ∈ (Finset.univ : Finset Unit) →
    (fun (_ : Unit) (v : ZMod 2 × ZMod 2) => v.1) k
      (Function.update (fun _ : Fin 2 => ((0, 1) : ZMod 2 × ZMod 2)) 1
        (oneQubit.rowAdd (0, 1) (0, 1)) i) = 0 :=
  oneQubit.rowAdd_preserves_prior_pivot_coordinates
    (rows := fun _ : Fin 2 => ((0, 1) : ZMod 2 × ZMod 2)) (source := 0) (target := 1)
    (fun _ v => v.1) (fun _ _ _ => rfl) Finset.univ (fun _ _ _ => rfl)

end StabilizerBinaryEliminationTest
end Coelestis.QuantumInformation
