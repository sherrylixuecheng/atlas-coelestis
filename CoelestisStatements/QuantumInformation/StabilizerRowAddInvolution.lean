import CoelestisStatements.QuantumInformation.StabilizerBinaryElimination

/-!
# QI-125 · Involutivity of a binary tableau row addition

Over `ZMod 2`, adding the same source row twice cancels it. Thus the
elementary tableau operation `target := target + source` is its own inverse.
This is the algebraic reversibility used by binary symplectic elimination.

The operation is the row update in Gottesman, *The Heisenberg Representation
of Quantum Computers*, arXiv:quant-ph/9807006 (1998),
https://arxiv.org/abs/quant-ph/9807006.

Catalogue: QI-125.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation
namespace BinarySymplecticTableau

variable {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem rowAdd_involutive
    (T : BinarySymplecticTableau ι V) (source target : V) :
    T.rowAdd source (T.rowAdd source target) = target := by
  sorry

theorem rowAdd_update_involutive
    [DecidableEq ι] (T : BinarySymplecticTableau ι V) {rows : ι → V}
    (source target : ι) (hne : source ≠ target) :
    Function.update
        (Function.update rows target (T.rowAdd (rows source) (rows target)))
        target (T.rowAdd (rows source) (T.rowAdd (rows source) (rows target))) = rows := by
  sorry

end BinarySymplecticTableau
end Coelestis.QuantumInformation
