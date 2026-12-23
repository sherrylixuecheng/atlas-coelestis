import Mathlib

/-!
# CP-11 · Logarithmic infrared divergence of a finite square mesh

Use one triangular set of nonzero square-lattice momentum modes.
For a momentum step q and field at most q², the inverse regularized
lattice Laplacian on these modes has a harmonic lower bound. This
is the discrete two-dimensional infrared estimate in the regime where
the field is of the order of one squared momentum step. The spin
commutator inequality relating the sum to magnetization is separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def merminWagnerSquareModes (N : ℕ) (q h : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
    (h + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹

theorem merminWagner_square_log_lower (N : ℕ) (q h : ℝ)
    (hq : 0 < q) (hh : 0 < h) (hfield : h ≤ q ^ 2) :
    Real.log (N + 1 : ℕ) / (3 * q ^ 2) ≤ merminWagnerSquareModes N q h := by
  sorry

theorem merminWagnerSquareModes_nonneg (N : ℕ) (q h : ℝ)
    (hh : 0 < h) : 0 ≤ merminWagnerSquareModes N q h := by
  sorry

end Coelestis.CriticalPhenomena
