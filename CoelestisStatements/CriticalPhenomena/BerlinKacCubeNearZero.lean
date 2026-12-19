import Mathlib

/-!
# CP-19 · Near-zero resolvent on the punctured three-dimensional cube

The nonnegative integer cube is partitioned by the maximum coordinate.
The shell with maximum n contains exactly (n+1)^3 − n^3 points, including
all ties. With a gap at least c(qn)^2, the q³-weighted contribution
of the entire punctured cube is at most 7 q N / c. The nearest-neighbour
cosine dispersion satisfies this estimate up to the Brillouin boundary.
This gives a uniform near-zero mesh bound in dimension three.
-/

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

def berlinKacOctantBox (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n).product ((range n).product (range n))

def berlinKacMaxCoordinate (p : ℕ × ℕ × ℕ) : ℕ := max p.1 (max p.2.1 p.2.2)

noncomputable def berlinKacOctantGap (q : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  2 * (1 - Real.cos (q * p.1)) + 2 * (1 - Real.cos (q * p.2.1)) +
    2 * (1 - Real.cos (q * p.2.2))

theorem berlinKac_octant_mesh_bound (N : ℕ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (gap : ℕ × ℕ × ℕ → ℝ)
    (hgap : ∀ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1,
      c * (q * berlinKacMaxCoordinate p) ^ 2 ≤ gap p) :
    q ^ 3 * ∑ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1, (gap p)⁻¹ ≤
      7 * q * N / c := by
  sorry

theorem berlinKac_cosine_octant_mesh_bound (N : ℕ) (q : ℝ) (hq : 0 < q)
    (hzone : q * N ≤ Real.pi) :
    q ^ 3 * ∑ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1,
      (berlinKacOctantGap q p)⁻¹ ≤ 7 * q * N / (4 / Real.pi ^ 2) := by
  sorry

end Coelestis.CriticalPhenomena
