import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shared elementary facts for quantum bit-string proofs

Finite-field and normalization lemmas used by the Bernstein–Vazirani and Simon algorithm
formalizations. These statements depend only on `ZMod 2` and bit-string operations.
-/

set_option autoImplicit false

namespace CoelestisShared.QuantumBits

/-- Every element of `ZMod 2` is either zero or one. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The square of the Hadamard normalization factor. -/
theorem sqrt2_pow_sq (n : ℕ) :
    ((Real.sqrt 2 : ℂ)) ^ n * ((Real.sqrt 2 : ℂ)) ^ n = 2 ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

/-- The Hadamard normalization factor is nonzero. -/
theorem sqrt2_pow_ne_zero (n : ℕ) : ((Real.sqrt 2 : ℂ)) ^ n ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- Negation is the identity on bit strings over `ZMod 2`. -/
theorem bv_neg_eq_self {n : ℕ} (z : Fin n → ZMod 2) : -z = z :=
  funext fun i => ZMod.neg_eq_self_mod_two (z i)

/-- Equal bit strings have zero sum when their sum is zero. -/
theorem bv_eq_of_add_eq_zero {n : ℕ} {x z : Fin n → ZMod 2} (h : x + z = 0) : x = z := by
  rw [← bv_neg_eq_self z, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- A bit string added to itself is zero. -/
theorem bv_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  have h := add_neg_cancel x
  rwa [bv_neg_eq_self] at h

end CoelestisShared.QuantumBits
