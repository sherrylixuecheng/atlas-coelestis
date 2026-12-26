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

/-- Three distinct reaction free energies never give barriers on one line. -/
theorem marcus_three_points_not_linear {lam x y z : ℝ} (hlam : 0 < lam) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ ∃ α c : ℝ, marcusBarrier lam x = α * x + c ∧ marcusBarrier lam y = α * y + c ∧
      marcusBarrier lam z = α * z + c := by
  sorry

/-- Two points always lie on one line. -/
theorem marcus_two_points_linear (lam : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    ∃ α c : ℝ, marcusBarrier lam x = α * x + c ∧ marcusBarrier lam y = α * y + c := by
  sorry

/-- Any line misses one of the three barriers at `-δ, 0, δ` by at least `δ²/(8λ)`. -/
theorem marcus_line_error_lower {lam : ℝ} (hlam : 0 < lam) (δ α c E : ℝ)
    (hNeg : |marcusBarrier lam (-δ) - (α * -δ + c)| ≤ E)
    (hZero : |marcusBarrier lam 0 - (α * 0 + c)| ≤ E)
    (hPos : |marcusBarrier lam δ - (α * δ + c)| ≤ E) : δ ^ 2 / (8 * lam) ≤ E := by
  sorry

/-- The line `x/2 + λ/4 + δ²/(8λ)` attains the bound on the whole window. -/
theorem marcus_line_error_attained {lam δ x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ δ) :
    |marcusBarrier lam x - (1 / 2 * x + (lam / 4 + δ ^ 2 / (8 * lam)))| ≤
      δ ^ 2 / (8 * lam) := by
  sorry

end Coelestis.Organic
