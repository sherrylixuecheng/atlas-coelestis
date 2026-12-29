import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# SY-13 (extension draft) · Zero modes of a cyclic transition state and its two Kekulé products

**Theory and setting.** A cyclic pericyclic transition state of `2m` orbitals in the Hückel model,
with alternant on-site energies set to zero. Its bonds split into two perfect matchings: the
reactant matching with resonance integrals `a i` and the product matching with integrals `b i`,
`i : ZMod m`. A nonbonding (zero-energy) amplitude `x` on one sublattice satisfies
`a i x i + b i x (i + 1) = 0`. A Möbius arrangement changes the sign of one integral.

**Result.** If all `a i` are nonzero and `∏ a i ≠ (−1)ᵐ ∏ b i`, there is no zero mode. With all
integrals positive this holds for every odd `m`, that is for `4k + 2` electrons in a Hückel ring,
whatever the individual bond strengths. For even `m` and equal integrals a zero mode exists.

**Proof sketch.** If no `x i` vanishes, multiply the `m` equations and cancel `∏ x i`. If some `x i`
vanishes, propagate backwards: `a (i − 1) x (i − 1) = −b (i − 1) x i = 0`.

**Not covered.** The assignment of a Hückel or Möbius sign pattern to a given stereochemical course
(suprafacial or antarafacial), overlap, and electron repulsion.

Catalogue id: SY-13. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Finset

/-- No zero mode if the reactant and product matching weights do not cancel. -/
theorem cyclic_zero_mode_eq_zero (m : ℕ) [NeZero m] (a b x : ZMod m → ℝ)
    (hReactant : ∀ i, a i ≠ 0) (hProduct : ∏ i, a i ≠ (-1) ^ m * ∏ i, b i)
    (hZero : ∀ i, a i * x i + b i * x (i + 1) = 0) : x = 0 := by
  classical
  by_contra hX
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hX (funext h)
  have hStep (i : ZMod m) (hi : x i ≠ 0) : x (i + 1) ≠ 0 := by
    intro h
    have hz := hZero i
    rw [h, mul_zero, add_zero] at hz
    exact (mul_ne_zero (hReactant i) hi) hz
  have hNat (k : ℕ) : x (j + (k : ZMod m)) ≠ 0 := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [Nat.cast_succ, add_assoc] using hStep _ ih
  have hAll (i : ZMod m) : x i ≠ 0 := by
    simpa only [ZMod.natCast_zmod_val, add_comm j (i - j), sub_add_cancel] using hNat (i - j).val
  have hEq (i : ZMod m) : a i * x i = (-b i) * x (i + 1) := by linarith [hZero i]
  have hProd : (∏ i, a i * x i) = ∏ i, (-b i) * x (i + 1) :=
    Finset.prod_congr rfl fun i _ => hEq i
  have hShift : (∏ i, x (i + 1)) = ∏ i, x i := Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) x
  simp only [Finset.prod_mul_distrib, hShift, Finset.prod_neg, Finset.card_univ, ZMod.card] at hProd
  exact hProduct (mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hAll i) hProd)

/-- Aromatic (allowed) case: positive integrals and an odd number `m` of bonds in each matching
leave no zero mode for any bond strengths. -/
theorem cyclic_huckel_no_zero_mode_of_odd (m : ℕ) [NeZero m] (hOdd : Odd m)
    (a b x : ZMod m → ℝ) (hReactant : ∀ i, 0 < a i) (hProduct : ∀ i, 0 < b i)
    (hZero : ∀ i, a i * x i + b i * x (i + 1) = 0) : x = 0 := by
  refine cyclic_zero_mode_eq_zero m a b x (fun i => (hReactant i).ne') ?_ hZero
  have ha : 0 < ∏ i, a i := Finset.prod_pos fun i _ => hReactant i
  have hb : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hProduct i
  rw [hOdd.neg_one_pow]
  linarith

/-- Antiaromatic case: for even `m` and equal integrals the alternating vector is a zero mode. -/
theorem cyclic_huckel_zero_mode_of_even (n : ℕ) [NeZero n] :
    ∃ x : ZMod (2 * n) → ℝ, x ≠ 0 ∧ ∀ i, 1 * x i + 1 * x (i + 1) = 0 := by
  letI : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  let x (i : ZMod (2 * n)) : ℝ := (-1) ^ i.val
  have hn : 1 < 2 * n := by have := NeZero.ne n; omega
  letI : Fact (1 < 2 * n) := ⟨hn⟩
  refine ⟨x, ?_, ?_⟩
  · intro h
    have hh := congrFun h 0
    norm_num [x] at hh
  · intro i
    simp only [one_mul, x, ZMod.val_add, ZMod.val_one]
    have hAll : i.val < 2 * n := ZMod.val_lt i
    by_cases h : i.val + 1 < 2 * n
    · rw [Nat.mod_eq_of_lt h, pow_succ]
      ring
    · have hEq : i.val + 1 = 2 * n := by omega
      rw [hEq, Nat.mod_self, pow_zero]
      have hEven : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      rw [← hEq, pow_succ] at hEven
      linarith

end Coelestis.Symmetry
