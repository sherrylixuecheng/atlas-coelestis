import Coelestis.QuantumInformation.ControlledCircuitFaithfulness

open Coelestis.QuantumInformation

open Qrig Qrig.Circ

example {G R : Type} [GateSig G] {act : (g : G) → Vec R → Vec R} (v : Vec R) :
    den act (Circ.id (G := G) 1) v 0 = v 0 := by
  simpa [den_id] using controlled_denotation_reflects (act := act) true
    (Circ.id (G := G) 1) (Circ.id 1) (fun _ => rfl) v 0 (by norm_num)

/-- A gate signature with no base generators, for concrete Clifford-free circuits. -/
local instance : GateSig Empty := ⟨fun _ => 0⟩

/-- Known answer: `C¹(X)` (CNOT) exchanges the amplitudes of `|10⟩` and `|11⟩`. -/
example (v : Vec ℤ) : den (G := Empty) (fun e => e.elim) (Circ.ctrl true Circ.x) v 3 = v 2 := by
  simp [den, inHalf, ctrlOff]

/-- Faithfulness in a non-trivial case: `X ≠ id` on one wire, so by the theorem the
controlled versions `C¹(X)` and `C¹(id)` already differ. -/
example : ¬ ∀ v : Vec ℤ, den (G := Empty) (fun e => e.elim) (Circ.ctrl true Circ.x) v =
    den (G := Empty) (fun e => e.elim) (Circ.ctrl true (Circ.id 1)) v := by
  intro h
  have h0 := controlled_denotation_reflects (R := ℤ) true Circ.x (Circ.id 1) h
    (fun i => if i = 0 then 1 else 0) 0 (by norm_num)
  simp [den] at h0
