import Coelestis.QuantumInformation.StabilizerBinaryElimination

/-!
# QI-125 · Symplectic pivot-column elimination

A binary row operation clears a target entry when the source pivot row has the
same entry.  This is the elementary column step used in the symplectic Gaussian
elimination of stabilizer tableaus.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- In characteristic two, adding a source row clears a target coordinate when
    the two coordinates agree. -/
theorem binary_rowAdd_clears_coordinate {ι V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau ι V)
    (source target : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (heq : coord source = coord target) :
    coord (T.rowAdd source target) = 0 := by
  unfold BinarySymplecticTableau.rowAdd
  rw [hcoord, heq]
  exact ZModModule.add_self (coord target)

/-- A pivot row can clear every target row whose pivot-column entry agrees with
    the source entry, without changing the source row. -/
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
  constructor
  · simp only [Function.update]
    exact binary_rowAdd_clears_coordinate T (rows source) (rows target) coord hcoord heq
  · exact T.rowAdd_source_fixed hne

end Coelestis.QuantumInformation
