import Mathlib

/-!
# QI-125 · Binary symplectic elimination primitives

A finite binary tableau is represented by a module together with an alternating
bilinear commutation form.  Adding one generator row to another is the
 elementary row operation used by symplectic Gaussian elimination.  The
bilinearity theorem below records the invariant needed by the recursive pivot
algorithm: pairwise commutation is preserved when the added row commutes with
all rows in the active block.
The pivot-preserving interface follows the binary tableau reduction of
Gottesman (1998), https://arxiv.org/abs/quant-ph/9807006.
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

/-- Elementary row addition `target := target + source`. -/
def rowAdd (T : BinarySymplecticTableau ι V) (source target : V) : V :=
  target + source

theorem form_rowAdd_left (T : BinarySymplecticTableau ι V)
    (source target test : V) :
    T.form (T.rowAdd source target) test =
      T.form target test + T.form source test := by
  exact T.add_left target source test

theorem form_rowAdd_right (T : BinarySymplecticTableau ι V)
    (source target test : V) :
    T.form test (T.rowAdd source target) =
      T.form test target + T.form test source := by
  exact T.add_right test target source

/-- If source commutes with every row in a block, row addition preserves
pairwise commutation inside that block. -/
theorem rowAdd_preserves_commuting
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι}
    (hsource : ∀ i, T.form (rows source) (rows i) = 0)
    (hcomm : ∀ i j, T.form (rows i) (rows j) = 0) :
    ∀ i, T.form (Function.update rows target
      (T.rowAdd (rows source) (rows target)) i) (rows i) = 0 := by
  intro i
  classical
  by_cases hi : i = target
  · subst i
    simp only [Function.update, dif_pos rfl, rowAdd]
    rw [T.add_left]
    simp [hcomm, hsource]
  · simp only [Function.update, dif_neg hi]
    exact hcomm i i

/-- A row addition does not alter the source row. -/
theorem rowAdd_source_fixed
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι} (hne : source ≠ target) :
    Function.update rows target
      (T.rowAdd (rows source) (rows target)) source = rows source := by
  simp [Function.update, hne]

/-!  The following interface is the missing invariant for a recursive tableau
    elimination: adding a commuting source row to one target row keeps the
    whole active block commuting.  A separate coordinate hypothesis records
    that already selected pivot columns stay cleared. -/

theorem rowAdd_preserves_pairwise_commuting
    (T : BinarySymplecticTableau ι V)
    {rows : ι → V} {source target : ι}
    (hcomm : ∀ i j, T.form (rows i) (rows j) = 0)
    (hsource : ∀ i, T.form (rows source) (rows i) = 0) :
    ∀ i j, T.form
      (Function.update rows target (T.rowAdd (rows source) (rows target)) i)
      (Function.update rows target (T.rowAdd (rows source) (rows target)) j) = 0 := by
  intro i j
  classical
  by_cases hi : i = target
  · subst i
    by_cases hj : j = target
    · subst j
      simp only [Function.update, dif_pos rfl, rowAdd]
      simp only [T.add_left, T.add_right]
      simp [T.alternating, hcomm, hsource]
    · simp only [Function.update, dif_pos rfl, dif_neg hj, rowAdd]
      rw [T.add_left]
      simp [hcomm, hsource]
  · by_cases hj : j = target
    · subst j
      simp only [Function.update, dif_neg hi, dif_pos rfl, rowAdd]
      rw [T.add_right]
      simp [hcomm, hsource]
    · simp only [Function.update, dif_neg hi, dif_neg hj]
      exact hcomm i j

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
  intro i k hk
  classical
  by_cases hi : i = target
  · subst i
    simp only [Function.update, dif_pos rfl, BinarySymplecticTableau.rowAdd]
    rw [hcoord]
    simp [hzero source k hk, hzero target k hk]
  · simp only [Function.update, dif_neg hi]
    exact hzero i k hk

end BinarySymplecticTableau
end Coelestis.QuantumInformation
