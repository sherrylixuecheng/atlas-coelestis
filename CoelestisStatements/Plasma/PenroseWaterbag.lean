import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

/-!
# Penrose instability for the symmetric double waterbag (PL-31)

The distribution has height h on [a,b] and [−b,−a], with 0 < a < b.
For imaginary phase velocity iη, reflection symmetry pairs the four
velocity jumps. With electrostatic constants absorbed into h, the real
dispersion equation is χ(η) = k². When k² lies strictly between zero and
the zero-speed susceptibility, continuity gives a root at η>0, hence a
growing mode for k>0. This uses the waterbag dispersion function; the
general Vlasov spectral and contour arguments are outside its scope.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- Susceptibility from the two symmetric pairs of velocity jumps. -/
noncomputable def waterbagSusceptibility (a b h η : ℝ) : ℝ :=
  2 * h * (a / (a ^ 2 + η ^ 2) - b / (b ^ 2 + η ^ 2))

/-- Four jump contributions to the complex waterbag susceptibility. -/
noncomputable def waterbagDielectricResponse (a b h : ℝ) (z : ℂ) : ℂ :=
  h * (1 / ((a : ℂ) - z) - 1 / ((b : ℂ) - z) +
    1 / (-(b : ℂ) - z) - 1 / (-(a : ℂ) - z))

/-- The four complex velocity jumps reduce to the real response on the
positive imaginary axis. -/
theorem waterbag_response_imaginary (a b h η : ℝ) (ha : 0 < a) (hb : 0 < b) :
    waterbagDielectricResponse a b h ((η : ℂ) * Complex.I) =
      (waterbagSusceptibility a b h η : ℂ) := by
  sorry

/-- The symmetric double waterbag has a positive imaginary phase speed below
its zero-speed Penrose threshold. -/
theorem penrose_doubleWaterbag_growing_mode (a b h k : ℝ)
    (ha : 0 < a) (hab : a < b) (hh : 0 < h) (hk : 0 < k)
    (hThreshold : k ^ 2 < 2 * h * (1 / a - 1 / b)) :
    ∃ η : ℝ, 0 < η ∧ η < b ∧
      waterbagDielectricResponse a b h ((η : ℂ) * Complex.I) = (k : ℂ) ^ 2 := by
  sorry

end Coelestis.Plasma
