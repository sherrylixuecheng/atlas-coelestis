import Mathlib

/-!
# CP-20 · Local four-replica moment positivity

The four signed linear spin combinations give eight axial cells and
eight mixed cells. Opposite axial cells pair through parity, while the
mixed cells factor through the three independent sign choices of an
even sign pattern. This proves nonnegativity of every local monomial
moment. The expansion of the interacting four-replica weight and the
magnetization derivative are separate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

abbrev GHSCell := Bool × Bool × Bool × Bool

noncomputable def ghsSpin (b : Bool) : ℝ := if b then 1 else -1

noncomputable def ghsT (q : GHSCell) : ℝ :=
  ghsSpin q.1 + ghsSpin q.2.1 + ghsSpin q.2.2.1 + ghsSpin q.2.2.2

noncomputable def ghsU (q : GHSCell) : ℝ :=
  ghsSpin q.1 + ghsSpin q.2.1 - ghsSpin q.2.2.1 - ghsSpin q.2.2.2

noncomputable def ghsV (q : GHSCell) : ℝ :=
  ghsSpin q.1 - ghsSpin q.2.1 + ghsSpin q.2.2.1 - ghsSpin q.2.2.2

noncomputable def ghsW (q : GHSCell) : ℝ :=
  -ghsSpin q.1 + ghsSpin q.2.1 + ghsSpin q.2.2.1 - ghsSpin q.2.2.2

/-- The moment on a single cell summed over all four spin replicas. -/
theorem ghs_local_moment (i j k l : ℕ) :
    0 ≤ ∑ q : GHSCell, ghsT q ^ i * ghsU q ^ j * ghsV q ^ k * ghsW q ^ l := by
  let parity (n : ℕ) : ℝ := 1 + (-1 : ℝ)^n
  have hParity (n : ℕ) : 0 ≤ parity n := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [parity, h]
  have hFactor :
      (∑ q : GHSCell, ghsT q ^ i * ghsU q ^ j * ghsV q ^ k * ghsW q ^ l) =
        4^i * parity i * 0^j * 0^k * 0^l +
        0^i * 4^j * parity j * 0^k * 0^l +
        0^i * 0^j * 4^k * parity k * 0^l +
        0^i * 0^j * 0^k * 4^l * parity l +
        2^(i+j+k+l) * parity (i+j+k+l) * parity (k+l) * parity (j+l) := by
    simp only [Fintype.sum_prod_type]
    norm_num [Fintype.univ_bool, ghsT, ghsU, ghsV, ghsW, ghsSpin]
    simp only [parity, show (-4 : ℝ) = (-1) * 4 by norm_num,
      show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow, pow_add]
    rcases neg_one_pow_eq_or ℝ i with hi | hi <;>
      rcases neg_one_pow_eq_or ℝ j with hj | hj <;>
      rcases neg_one_pow_eq_or ℝ k with hk | hk <;>
      rcases neg_one_pow_eq_or ℝ l with hl | hl <;>
      simp only [hi, hj, hk, hl] <;> ring
  rw [hFactor]
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (by have := hParity i; positivity) (by have := hParity j; positivity))
        (by have := hParity k; positivity))
      (by have := hParity l; positivity))
    (by
      have h1 := hParity (i+j+k+l)
      have h2 := hParity (k+l)
      have h3 := hParity (j+l)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1) h2) h3)

end Coelestis.CriticalPhenomena
