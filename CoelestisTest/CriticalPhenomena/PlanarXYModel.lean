import Coelestis.CriticalPhenomena.PlanarXYModel

/-!
# Finite planar XY model tests (CP-22)

The origin is in the radius-zero box and its zero-angle spin has unit self
overlap. With no bonds the Gibbs weight is one at every inverse temperature.
The square-radius formula is checked for a displacement with mixed signs.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : (0 : ℤ × ℤ) ∈ planarXYBox 0 := by decide

example (θ : ↥(planarXYBox 0) → ℝ) : planarXYDot 0 θ 0 0 = 1 := by
  simp [planarXYDot]

example (β : ℝ) (θ : ↥(planarXYBox 0) → ℝ) : planarXYWeight 0 β θ = 1 := by
  have hbox : planarXYBox 0 = {(0, 0)} := by decide
  unfold planarXYWeight
  rw [Finset.sum_eq_single_of_mem (0 : ℤ × ℤ) (by decide)]
  · have hx : (1, 0) ∉ planarXYBox 0 := by decide
    have hy : (0, 1) ∉ planarXYBox 0 := by decide
    simp [hx, hy]
  · intro b hb hne
    change b ≠ (0, 0) at hne
    exact (hne (by simpa [hbox] using hb)).elim

example : planarXYRadius (2, -3) (0, 0) = 3 := by decide

end Coelestis.CriticalPhenomena
