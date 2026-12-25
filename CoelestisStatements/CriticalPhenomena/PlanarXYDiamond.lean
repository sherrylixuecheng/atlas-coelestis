import CoelestisStatements.CriticalPhenomena.PlanarXYLimit
import CoelestisStatements.CriticalPhenomena.BKTDiamondBound

/-!
# CP-22 · The planar XY diamond and the endpoint of the decay regime

Four half-open sides count each lattice vertex exactly once. For a finite-box
diamond test with sum below one, strictness and finite-volume continuity exclude
the supremum from the testing set. At and above that endpoint the bound passes
to the thermodynamic limit and the diamond-boundary step
(`BKTDiamondBound`) converts it to a pointwise square bound.

The transition argument is conditional. It requires convergence,
a nonempty bounded testing region, a decay criterion below a
successful test, and the two comparisons with the diagonal corner. These
inputs are not inferred from the lattice geometry.
The critical endpoint also satisfies the lower bound, without assuming that
the infinite-volume limit is continuous in the inverse temperature.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Counterclockwise lattice walk from the eastern tip, with the final tip excluded. -/
def planarXYDiamondPoint (n i : ℕ) : ℤ × ℤ :=
  if i < 2 * n then (2 * (n : ℤ) - i, i)
  else if i < 4 * n then (2 * (n : ℤ) - i, 4 * (n : ℤ) - i)
  else if i < 6 * n then ((i : ℤ) - 6 * n, 4 * (n : ℤ) - i)
  else ((i : ℤ) - 6 * n, (i : ℤ) - 8 * n)

/-- The radius-2n diamond about the origin, empty by convention for n = 0. -/
def planarXYDiamond (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (8 * n)).image (planarXYDiamondPoint n)

/-- No double counting even at the four tips. -/
theorem planarXYDiamond_card (n : ℕ) : (planarXYDiamond n).card = 8 * n := by
  sorry

/-- The enumeration exhausts precisely the integer ℓ¹ sphere of radius 2n. -/
theorem planarXYDiamond_mem {n : ℕ} (hn : 0 < n) (w : ℤ × ℤ) :
    w ∈ planarXYDiamond n ↔ w.1.natAbs + w.2.natAbs = 2 * n := by
  sorry

/-- Every tested site is inside the finite volume, so the outside-angle
extension does not enter a successful test. -/
theorem planarXYDiamond_subset_box {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m) :
    planarXYDiamond n ⊆ planarXYBox m := by
  sorry

/-- Finite free-box test at the origin. The box must contain the whole boundary. -/
noncomputable def planarXYDiamondSum (m n : ℕ) (β : ℝ) : ℝ :=
  ∑ z ∈ planarXYDiamond n, planarXYCorrelation m β (0, 0) z

/-- This continuity is finite-volume only. -/
theorem planarXYDiamondSum_continuous (m n : ℕ) : Continuous (planarXYDiamondSum m n) := by
  sorry

def planarXYSubunit : Set ℝ :=
  {β | 0 < β ∧ ∃ n m : ℕ, 0 < n ∧ 2 * n ≤ m ∧ planarXYDiamondSum m n β < 1}

/-- The corner lies on both boundaries. The comparisons link the origin-centred
diamond to an arbitrary pair, including the needed translation symmetry. -/
theorem planarXY_lower_from_diamond (f : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (hsum : ∀ n : ℕ, 0 < n → 1 ≤ ∑ z ∈ planarXYDiamond n, f (0, 0) z)
    (hdiamond : ∀ n : ℕ, 0 < n → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = 2 * n →
      f (0, 0) z ≤ f (0, 0) (n, n))
    (hsquare : ∀ x y, x ≠ y → f (0, 0) (planarXYRadius x y, planarXYRadius x y) ≤ f x y)
    (x y : ℤ × ℤ) (hne : x ≠ y) :
    1 / (8 * (planarXYRadius x y : ℝ)) ≤ f x y := by
  sorry

/-- Derive both regimes, including the inverse-radius estimate at the critical
point itself, from finite tests and comparison hypotheses. -/
theorem planarXY_transition_of_diamond_tests (f : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (hlim : ∀ β : ℝ, 0 < β → ∀ x y,
      Tendsto (fun m => planarXYCorrelation m β x y) atTop (𝓝 (f β x y)))
    (hsmall : planarXYSubunit.Nonempty) (hlarge : BddAbove planarXYSubunit)
    (hdecay : ∀ β γ : ℝ, 0 < β → β < γ → γ ∈ planarXYSubunit →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, f β x y ≤ Real.exp (-c * planarXYRadius x y))
    (hdiamond : ∀ β : ℝ, 0 < β → ∀ n : ℕ, 0 < n → ∀ z : ℤ × ℤ,
      z.1.natAbs + z.2.natAbs = 2 * n → f β (0, 0) z ≤ f β (0, 0) (n, n))
    (hsquare : ∀ β : ℝ, 0 < β → ∀ x y, x ≠ y →
      f β (0, 0) (planarXYRadius x y, planarXYRadius x y) ≤ f β x y) :
    ∃ βc : ℝ, 0 < βc ∧
      (∀ β : ℝ, 0 < β → β < βc → ∃ c : ℝ, 0 < c ∧
        ∀ x y, f β x y ≤ Real.exp (-c * planarXYRadius x y)) ∧
      (∀ β : ℝ, βc ≤ β → ∀ x y, x ≠ y →
        1 / (8 * (planarXYRadius x y : ℝ)) ≤ f β x y) := by
  sorry

end Coelestis.CriticalPhenomena
