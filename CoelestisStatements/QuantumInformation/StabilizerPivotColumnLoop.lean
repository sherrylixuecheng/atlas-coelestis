import CoelestisStatements.QuantumInformation.StabilizerPivotColumnElimination

/-!
# QI-125 · Finite pivot-column loop

The finite loop maps targets whose pivot bit agrees with a source bit and
clears the resulting coordinate. Human route: Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

def clearPivotColumn {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau Unit V) (source : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (targets : List V) (sourceBit : ZMod 2) : List V :=
  targets.map (fun target => if coord target = sourceBit then T.rowAdd source target else target)

theorem clearPivotColumn_coord_zero {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau Unit V) (source : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (hsource : coord source = 1) (targets : List V) :
    ∀ target ∈ clearPivotColumn T source coord hcoord targets 1, coord target = 0 := by
  sorry

end Coelestis.QuantumInformation
