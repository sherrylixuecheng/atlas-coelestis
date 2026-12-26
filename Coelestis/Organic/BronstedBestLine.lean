import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import ChemPaperLib.Electrochemistry.Marcus

/-!
# OR-06 · The best Brønsted line inside the Marcus model

**Theory.** A linear free-energy relation is a line `α x + c` through the barriers
`marcusBarrier λ x`. OR-06.9 excludes three equally spaced points on one line.

**Results.** No three distinct points lie on one line, equally spaced or not
(`marcus_three_points_not_linear`); two points always do (`marcus_two_points_linear`), so the
number three is sharp. On the window `|x| ≤ δ` every line has an error of at least `δ²/(8λ)` at
one of `-δ, 0, δ` (`marcus_line_error_lower`), and the line with slope `1/2` and intercept
`λ/4 + δ²/(8λ)` attains this bound on the whole window (`marcus_line_error_attained`).

**Proof sketch.** The deviation from a line is a quadratic with leading coefficient `1/(4λ)`;
second differences at `-δ, 0, δ` give the lower bound.

**Not covered.** Statistical fits, experimental data.
Catalogue id: OR-06 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

private lemma marcusBarrier_expand {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    marcusBarrier lam x = lam / 4 + x / 2 + x ^ 2 / (4 * lam) := by
  have hne : lam ≠ 0 := hlam.ne'
  unfold marcusBarrier
  first | (field_simp; ring1) | field_simp

/-- Three distinct reaction free energies never give barriers on one line. -/
theorem marcus_three_points_not_linear {lam x y z : ℝ} (hlam : 0 < lam) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ ∃ α c : ℝ, marcusBarrier lam x = α * x + c ∧ marcusBarrier lam y = α * y + c ∧
      marcusBarrier lam z = α * z + c := by
  rintro ⟨α, c, h1, h2, h3⟩
  rw [marcusBarrier_expand hlam] at h1 h2 h3
  have hk : 0 < 1 / (4 * lam) := by positivity
  have hProd : 1 / (4 * lam) * ((x - y) * (y - z) * (x - z)) = 0 := by
    linear_combination (y - z) * h1 - (x - z) * h2 + (x - y) * h3
  exact mul_ne_zero hk.ne'
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
      (sub_ne_zero.mpr hxz)) hProd

/-- Two points always lie on one line. -/
theorem marcus_two_points_linear (lam : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    ∃ α c : ℝ, marcusBarrier lam x = α * x + c ∧ marcusBarrier lam y = α * y + c := by
  have h : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨(marcusBarrier lam y - marcusBarrier lam x) / (y - x),
    marcusBarrier lam x - (marcusBarrier lam y - marcusBarrier lam x) / (y - x) * x,
    by ring, ?_⟩
  have h1 : (marcusBarrier lam y - marcusBarrier lam x) / (y - x) * (y - x) =
      marcusBarrier lam y - marcusBarrier lam x := div_mul_cancel₀ _ h
  linear_combination -h1

/-- Any line misses one of the three barriers at `-δ, 0, δ` by at least `δ²/(8λ)`. -/
theorem marcus_line_error_lower {lam : ℝ} (hlam : 0 < lam) (δ α c E : ℝ)
    (hNeg : |marcusBarrier lam (-δ) - (α * -δ + c)| ≤ E)
    (hZero : |marcusBarrier lam 0 - (α * 0 + c)| ≤ E)
    (hPos : |marcusBarrier lam δ - (α * δ + c)| ≤ E) : δ ^ 2 / (8 * lam) ≤ E := by
  rw [marcusBarrier_expand hlam] at hNeg hZero hPos
  have h1 := (abs_le.mp hNeg).2
  have h2 := (abs_le.mp hZero).1
  have h3 := (abs_le.mp hPos).2
  have h4 : δ ^ 2 / (4 * lam) = 2 * (δ ^ 2 / (8 * lam)) := by ring
  have h5 : (-δ) ^ 2 / (4 * lam) = 2 * (δ ^ 2 / (8 * lam)) := by ring
  have h6 : (0 : ℝ) ^ 2 / (4 * lam) = 0 := by simp
  rw [h5] at h1
  rw [h6] at h2
  rw [h4] at h3
  linarith

/-- The line `x/2 + λ/4 + δ²/(8λ)` attains the bound on the whole window. -/
theorem marcus_line_error_attained {lam δ x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ δ) :
    |marcusBarrier lam x - (1 / 2 * x + (lam / 4 + δ ^ 2 / (8 * lam)))| ≤
      δ ^ 2 / (8 * lam) := by
  rw [marcusBarrier_expand hlam]
  have hSq : x ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h1 : 0 ≤ x ^ 2 / (4 * lam) := by positivity
  have h2 : x ^ 2 / (4 * lam) ≤ δ ^ 2 / (4 * lam) :=
    div_le_div_of_nonneg_right hSq (by positivity)
  have h3 : δ ^ 2 / (4 * lam) = 2 * (δ ^ 2 / (8 * lam)) := by ring
  rw [h3] at h2
  rw [abs_le]
  constructor <;> linarith

end Coelestis.Organic
