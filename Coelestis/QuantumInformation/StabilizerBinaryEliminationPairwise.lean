import Coelestis.QuantumInformation.StabilizerBinaryElimination

/-!
# QI-125 · Pairwise commutation invariant for binary row elimination

This is the two-row invariant used by a Gaussian tableau elimination step.  If
one source row commutes with the active block, adding it to a target row keeps
all rows in the block pairwise commuting.  The statement is independent of the
gate realization and can therefore be used before choosing Clifford gates.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open BinarySymplecticTableau

variable {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

 theorem rowAdd_preserves_pairwise_commuting
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι}
    (hsource : ∀ i, T.form (rows source) (rows i) = 0)
    (hcomm : ∀ i j, T.form (rows i) (rows j) = 0)
    (hne : source ≠ target) :
    ∀ i j,
      T.form
        (Function.update rows target
          (T.rowAdd (rows source) (rows target)) i)
        (Function.update rows target
          (T.rowAdd (rows source) (rows target)) j) = 0 := by
  intro i j
  by_cases hi : i = target
  · subst i
    by_cases hj : j = target
    · subst j
      simp [Function.update, BinarySymplecticTableau.rowAdd,
        T.add_left, T.add_right, hcomm, hsource]
    · simp [Function.update, hj, BinarySymplecticTableau.rowAdd,
        T.add_left, T.add_right, hcomm, hsource]
  · by_cases hj : j = target
    · subst j
      simp [Function.update, hi, BinarySymplecticTableau.rowAdd,
        T.add_left, T.add_right, hcomm, hsource]
    · simp [Function.update, hi, hj, hcomm]

end Coelestis.QuantumInformation
