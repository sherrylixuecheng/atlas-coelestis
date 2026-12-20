import Mathlib

/-!
# QI-125 · Pivot-preserving binary tableau row operations

This statement isolates the invariant needed by a genuine recursive
Gottesman tableau elimination.  Adding a commuting source row to one target
row preserves pairwise commutation and keeps previously cleared pivot
coordinates cleared.  The statement is an interface only.  It does not claim
that an arbitrary row operation has already been synthesized as a Clifford
circuit.

Human route: Gottesman (1998), https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

structure BinarySymplecticTableau (ι : Type*) (V : Type*) [AddCommGroup V]
    [Module (ZMod 2) V] where
  form : V → V → ZMod 2
  add_left : ∀ a b c, form (a + b) c = form a c + form b c
  add_right : ∀ a b c, form a (b + c) = form a b + form a c
  alternating : ∀ a, form a a = 0

namespace BinarySymplecticTableau

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]

def rowAdd (T : BinarySymplecticTableau ι V) (source target : V) : V := target + source

theorem rowAdd_preserves_pairwise_commuting
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι}
    (hcomm : ∀ i j, T.form (rows i) (rows j) = 0)
    (hsource : ∀ i, T.form (rows source) (rows i) = 0) :
    ∀ i j, T.form
      (Function.update rows target (T.rowAdd (rows source) (rows target)) i)
      (Function.update rows target (T.rowAdd (rows source) (rows target)) j) = 0 := by
  sorry


theorem rowAdd_preserves_prior_pivot_coordinates
    {κ : Type*} [DecidableEq κ]
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι}
    (coord : κ → V → ZMod 2)
    (hcoord : ∀ k a b, coord k (a + b) = coord k a + coord k b)
    (prior : Finset κ)
    (hzero : ∀ i k, k ∈ prior → coord k (rows i) = 0) :
    ∀ i k, k ∈ prior →
      coord k (Function.update rows target
        (T.rowAdd (rows source) (rows target)) i) = 0 := by
  sorry

end BinarySymplecticTableau
end Coelestis.QuantumInformation
