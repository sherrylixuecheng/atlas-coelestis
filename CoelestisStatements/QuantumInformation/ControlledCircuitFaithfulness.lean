import QrigProofs.ControlEquations

/-!
# QI-103 · Reflection of denotational equality by controlled circuits

A controlled finite circuit acts on an active half of the encoded register
and is the identity on the other half. For either control color, injecting a
target input into the active half recovers its output. Consequently equality
of the controlled denotations implies equality of the original denotations
on every valid target index, for arbitrary base-gate actions.
-/

namespace Coelestis.QuantumInformation

open Qrig Qrig.Circ

/-- Controlled denotational equality reflects target equality on the valid index window. -/
theorem controlled_denotation_reflects {G R : Type} [GateSig G]
    {act : (g : G) → Vec R → Vec R} {n : ℕ} (b : Bool) (f g : Circ G n)
    (h : ∀ v, den act (ctrl b f) v = den act (ctrl b g) v) :
    ∀ (v : Vec R) (i : ℕ), i < 2 ^ n → den act f v i = den act g v i := by
  sorry

end Coelestis.QuantumInformation
