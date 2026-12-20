import CoelestisStatements.QuantumInformation.StabilizerBinaryElimination

/-!
# QI-125 · Symplectic pivot-column elimination

Adding a binary source row clears a target pivot coordinate when the two
coordinates agree and leaves the source row fixed. Human route: Gottesman
(1998), https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

theorem binary_rowAdd_clears_coordinate {ι V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau ι V)
    (source target : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (heq : coord source = coord target) :
    coord (T.rowAdd source target) = 0 := by
  sorry

theorem binary_pivot_clears_target {ι V : Type*}
    [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau ι V)
    (rows : ι → V) (source target : ι) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (hne : source ≠ target)
    (heq : coord (rows source) = coord (rows target)) :
    coord (Function.update rows target
      (T.rowAdd (rows source) (rows target)) target) = 0 ∧
    Function.update rows target
      (T.rowAdd (rows source) (rows target)) source = rows source := by
  sorry

end Coelestis.QuantumInformation
