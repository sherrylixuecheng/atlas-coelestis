import Coelestis.CondensedMatter.HaldaneBlochGaugeCharts

/-!
# CD-14 · Norm identity for the two Bloch charts

The chart transition scalar has the norm forced by the Pauli-sphere
normalization.  This is the algebraic step needed before normalizing the two
local eigenvectors and extracting their U(1) transition phase.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The squared norm of the north-to-south transition scalar is the product
of the two pole denominators. -/
theorem haldane_chart_transition_norm_sq (x y z r : ℝ)
    (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    Complex.normSq ((x : ℂ) - y * Complex.I) = (r + z) * (r - z) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im]
  norm_num
  nlinarith [hr]

/-- In the positive-radius chart, a nonzero planar component makes both chart
transition denominators nonzero. -/
theorem haldane_chart_transition_denominators_nonzero
    (x y z r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hrpos : 0 < r) (hplanar : x ≠ 0 ∨ y ≠ 0) :
    r + z ≠ 0 ∧ r - z ≠ 0 := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    rcases hplanar with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  constructor
  · intro hplus
    have hz : z = -r := by linarith
    nlinarith [hr]
  · intro hminus
    have hz : z = r := by linarith
    nlinarith [hr]

end Coelestis.CondensedMatter
