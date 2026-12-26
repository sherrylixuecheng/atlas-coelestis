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
  sorry

/-- Aromatic (allowed) case: positive integrals and an odd number `m` of bonds in each matching
leave no zero mode for any bond strengths. -/
theorem cyclic_huckel_no_zero_mode_of_odd (m : ℕ) [NeZero m] (hOdd : Odd m)
    (a b x : ZMod m → ℝ) (hReactant : ∀ i, 0 < a i) (hProduct : ∀ i, 0 < b i)
    (hZero : ∀ i, a i * x i + b i * x (i + 1) = 0) : x = 0 := by
  sorry

/-- Antiaromatic case: for even `m` and equal integrals the alternating vector is a zero mode. -/
theorem cyclic_huckel_zero_mode_of_even (n : ℕ) [NeZero n] :
    ∃ x : ZMod (2 * n) → ℝ, x ≠ 0 ∧ ∀ i, 1 * x i + 1 * x (i + 1) = 0 := by
  sorry

end Coelestis.Symmetry
