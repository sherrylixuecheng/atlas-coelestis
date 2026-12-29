import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleFourDimensional

/-!
# QF-32 · Invariant continuation of the four-dimensional Euclidean scalar bubble

Take two positive internal masses and one positive Pauli–Villars mass. The
Euclidean bubble extends holomorphically to the invariant plane slit from
the first of the physical and regulator thresholds. The upper-minus-lower
jump is the difference of the corresponding unequal-mass cut coefficients.

For holomorphy, the logarithm arguments stay off its cut and a compact
Feynman-parameter interval bounds the complex derivative locally. Near
the real cut, the external invariant induces the width `ε x (1 - x)`.
The log jump is bounded by `2π` and agrees in the limit with the
constant-width jump away from the at most two denominator roots.

This starts from the four-dimensional Euclidean integral. The Lorentzian
contour rotation and general one-loop graphs remain separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Feynman denominator at a complex external invariant. -/
def bubbleInvariantDenominator (a b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((unequalBubbleDenominator a b 0 x : ℝ) : ℂ) - z * ((x * (1 - x) : ℝ) : ℂ)

/-- Principal-branch log integral for one pair of internal masses. -/
noncomputable def bubbleInvariantLog (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1, Complex.log (bubbleInvariantDenominator a b z x)

/-- Pauli–Villars difference with the four-dimensional Euclidean normalization. -/
noncomputable def euclideanBubblePVAnalytic (a b M : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (bubbleInvariantLog M M z - bubbleInvariantLog a b z)

/-- The Euclidean momentum integral fixes the spacelike values of the extension. -/
theorem euclidean_bubble_pv_analytic_spacelike (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (p : EuclideanSpace ℝ (Fin 4)) :
    euclideanBubblePVAnalytic a b M ((-‖p‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ℓ, euclideanBubblePV a b M p ℓ : ℝ) : ℂ) := by
  sorry

/-- Holomorphy holds off the ray beginning at the first normal threshold. -/
theorem euclidean_bubble_pv_analytic_holomorphic (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    DifferentiableOn ℂ (euclideanBubblePVAnalytic a b M)
      {z | z.re < min ((a + b) ^ 2) ((M + M) ^ 2) ∨ z.im ≠ 0} := by
  sorry

/-- The genuine invariant-edge jump includes the regulator cut when present. -/
theorem euclidean_bubble_pv_invariant_jump (a b M s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    Tendsto (fun ε : ℝ =>
      euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ) -
        euclideanBubblePVAnalytic a b M (⟨s, -ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ 2 *
        (unequalBubbleDiscLimit M M s - unequalBubbleDiscLimit a b s))) := by
  sorry

end Coelestis.QuantumFieldTheory
