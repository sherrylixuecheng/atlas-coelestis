import Coelestis.ManyBody.JointFermionVacuum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MB-02: one fermionic mode on a two-dimensional space, starting from the filled state. -/

set_option autoImplicit false

namespace CoelestisTest.ManyBody

open Coelestis.ManyBody Matrix

private def annihilator : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

private theorem annihilator_sq : annihilator * annihilator = 0 := by decide

private def mode : Unit → Module.End ℤ (Fin 2 → ℤ) := fun _ => annihilator.mulVecLin

private theorem mode_sq (i : Unit) (x : Fin 2 → ℤ) : mode i (mode i x) = 0 := by
  simp [mode, annihilator_sq]

example : ∃ w : Fin 2 → ℤ, w ≠ 0 ∧ ∀ i ∈ (Finset.univ : Finset Unit), mode i w = 0 :=
  exists_joint_vacuum mode mode_sq (fun i j x => by simp [mode, annihilator_sq])
    Finset.univ (v := ![0, 1]) (by decide)

/-- The filled state is not a vacuum; its image is the empty state. -/
example : annihilator *ᵥ ![0, 1] = ![1, 0] := by decide

end CoelestisTest.ManyBody
