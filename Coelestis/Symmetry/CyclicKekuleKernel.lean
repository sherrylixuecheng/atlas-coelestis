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

Catalogue id: SY-13. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Finset

/-- No zero mode if the reactant and product matching weights do not cancel. -/
theorem cyclic_zero_mode_eq_zero (m : ℕ) [NeZero m] (a b x : ZMod m → ℝ)
    (hReactant : ∀ i, a i ≠ 0) (hProduct : ∏ i, a i ≠ (-1) ^ m * ∏ i, b i)
    (hZero : ∀ i, a i * x i + b i * x (i + 1) = 0) : x = 0 := by
  have hSome : ∃ i, x i = 0 := by
    by_contra hNone
    push_neg at hNone
    have hX : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hNone i
    have hShift : ∏ i, x (i + 1) = ∏ i, x i := Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) x
    have hMul : (∏ i, a i) * ∏ i, x i = ((-1) ^ m * ∏ i, b i) * ∏ i, x i := by
      calc (∏ i, a i) * ∏ i, x i = ∏ i, a i * x i := by rw [Finset.prod_mul_distrib]
        _ = ∏ i, (-1) * (b i * x (i + 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          linarith [hZero i]
        _ = (-1) ^ m * ((∏ i, b i) * ∏ i, x (i + 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, ZMod.card]
        _ = ((-1) ^ m * ∏ i, b i) * ∏ i, x i := by rw [hShift]; ring
    exact hProduct (mul_right_cancel₀ hX hMul)
  obtain ⟨i₀, h0⟩ := hSome
  have hBack : ∀ k : ℕ, x (i₀ - (k : ZMod m)) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := hZero (i₀ - ((k + 1 : ℕ) : ZMod m))
      have e : i₀ - ((k + 1 : ℕ) : ZMod m) + 1 = i₀ - (k : ZMod m) := by push_cast; ring
      rw [e, ih, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hReactant _)
  funext i
  have h := hBack (i₀ - i).val
  rw [ZMod.natCast_zmod_val] at h
  simpa using h

/-- Aromatic (allowed) case: positive integrals and an odd number `m` of bonds in each matching
leave no zero mode for any bond strengths. -/
theorem cyclic_huckel_no_zero_mode_of_odd (m : ℕ) [NeZero m] (hOdd : Odd m)
    (a b x : ZMod m → ℝ) (hReactant : ∀ i, 0 < a i) (hProduct : ∀ i, 0 < b i)
    (hZero : ∀ i, a i * x i + b i * x (i + 1) = 0) : x = 0 := by
  refine cyclic_zero_mode_eq_zero m a b x (fun i => (hReactant i).ne') ?_ hZero
  have hA : 0 < ∏ i, a i := Finset.prod_pos fun i _ => hReactant i
  have hB : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hProduct i
  rw [hOdd.neg_one_pow]
  intro h
  linarith

/-- Antiaromatic case: for even `m` and equal integrals the alternating vector is a zero mode. -/
theorem cyclic_huckel_zero_mode_of_even (n : ℕ) [NeZero n] :
    ∃ x : ZMod (2 * n) → ℝ, x ≠ 0 ∧ ∀ i, 1 * x i + 1 * x (i + 1) = 0 := by
  haveI : NeZero (2 * n) := ⟨by have hn := NeZero.ne n; omega⟩
  refine ⟨fun i => if i.val % 2 = 0 then 1 else -1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro i
    have hParity : (i + 1).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
        Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
      constructor <;> intro h <;> omega
    by_cases h : i.val % 2 = 0
    · have h' : ¬ (i + 1).val % 2 = 0 := fun hc => (hParity.mp hc) h
      simp only [if_pos h, if_neg h']
      norm_num
    · have h' : (i + 1).val % 2 = 0 := hParity.mpr h
      simp only [if_neg h, if_pos h']
      norm_num

end Coelestis.Symmetry
