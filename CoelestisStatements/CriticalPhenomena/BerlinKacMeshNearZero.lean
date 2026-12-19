import Mathlib

/-!
# CP-19 · Uniform near-zero estimate for the three-dimensional mesh

On the wedge where the first coordinate is maximal, shell n has n²
mesh points with the two shorter coordinates in [0,n). A lattice
gap bounded below by c(qn)² gives a total contribution at most
qN/c under the three-dimensional mesh-volume weight q³. This controls
the singular Riemann sum near zero in the wedge. The full thermodynamic
free energy needs the remaining wedges and the saddle-point limit.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def berlinKacWedgeSum (N : ℕ) (q : ℝ) (gap : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  q ^ 3 * ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
    (gap n j k)⁻¹

theorem berlinKac_wedge_near_zero (N : ℕ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (gap : ℕ → ℕ → ℕ → ℝ)
    (hgap : ∀ n ∈ Finset.Icc 1 N, ∀ j < n, ∀ k < n, c * (q * n) ^ 2 ≤ gap n j k) :
    berlinKacWedgeSum N q gap ≤ q * N / c := by
  sorry
end Coelestis.CriticalPhenomena
