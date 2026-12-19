import Coelestis.QuantumInformation.ControlledCircuitFaithfulness

open Coelestis.QuantumInformation

open Qrig Qrig.Circ

example {G R : Type} [GateSig G] {act : (g : G) → Vec R → Vec R} (v : Vec R) :
    den act (Circ.id (G := G) 1) v 0 = v 0 := by
  simpa [den_id] using controlled_denotation_reflects (act := act) true
    (Circ.id (G := G) 1) (Circ.id 1) (fun _ => rfl) v 0 (by norm_num)
