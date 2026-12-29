import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Conjugation of cyclic Fourier characters

The ring and square-torus Fourier orthogonality proofs use the same identity for the
standard additive character on `ZMod L` with `L` nonzero.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.CriticalPhenomena

/-- Conjugating the standard additive character negates its argument. -/
theorem mw_stdAddChar_conj {L : ℕ} [NeZero L] (a : ZMod L) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

end Coelestis.CriticalPhenomena
