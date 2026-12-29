import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.BigOperators

/-!
# MB-04 · Moving one operator through a word of arbitrary length

In a ring let `a x = c x + ε (x a)` for every letter `x` of a word, with `ε = -1` for fermions and
`ε = 1` for bosons. Moving `a` from the left end of the word to the right end produces one
contraction with each letter, with the power of `ε` counting the letters passed, plus the
uncontracted word followed by `a`. This is the recursion from which the finite Wick expansion for
words of any length follows by induction, and a functional that kills `x * a` sees only the
contractions.

The canonical commutation relation has no representation by nonempty finite matrices (trace), so
the bosonic use of the identity needs an infinite-dimensional space.

Proof idea: induction on the word; the no-go statement is the trace of a commutator.
Not covered: time ordering and the assembled normal-ordered sum (see `QF-05.1` and `QF-110` for
abstract versions already in the library).
Catalogue id MB-04.

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

/-- Sum over the letters of a word of its contraction with a fixed operator, with sign `ε` for
each letter passed. -/
def wordContraction {A : Type*} [Ring A] (ε : ℤ) (c : A → A) : List A → A
  | [] => 0
  | x :: rest => c x * rest.prod + ε • (x * wordContraction ε c rest)

/-- Move an operator from the left end to the right end of an arbitrary word. -/
theorem mul_word_eq_contraction_add {A : Type*} [Ring A] (ε : ℤ) (c : A → A) (a : A)
    (word : List A) (hComm : ∀ x ∈ word, a * x = c x + ε • (x * a)) :
    a * word.prod =
      wordContraction ε c word + ε ^ word.length • (word.prod * a) := by
  induction word with
  | nil => simp [wordContraction]
  | cons x tail ih =>
    have hHead := hComm x (List.mem_cons_self)
    have hTail := ih (fun y hy => hComm y (List.mem_cons_of_mem _ hy))
    simp only [List.prod_cons, List.length_cons, wordContraction]
    rw [← mul_assoc a, hHead, add_mul, smul_mul_assoc, mul_assoc x a, hTail,
      mul_add, smul_add, mul_smul_comm, smul_smul, ← pow_succ', add_assoc,
      mul_assoc x tail.prod a]

/-- An additive functional that kills every product ending in `a` sees only the contractions. -/
theorem vacuum_word_eq_contraction {A B : Type*} [Ring A] [AddCommGroup B] (φ : A →+ B)
    (ε : ℤ) (c : A → A) (a : A) (hVac : ∀ x, φ (x * a) = 0)
    (word : List A) (hComm : ∀ x ∈ word, a * x = c x + ε • (x * a)) :
    φ (a * word.prod) = φ (wordContraction ε c word) := by
  rw [mul_word_eq_contraction_add ε c a word hComm, map_add, map_zsmul, hVac, smul_zero, add_zero]

/-- The canonical commutation relation has no nonempty finite matrix representation. -/
theorem no_finite_matrix_ccr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℂ) : A * B - B * A ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_one] at ht
  exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ht.symm

end Coelestis.ManyBody
