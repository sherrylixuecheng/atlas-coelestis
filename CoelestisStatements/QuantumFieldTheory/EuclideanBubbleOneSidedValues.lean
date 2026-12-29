import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleInvariantContinuation
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Separate vertical boundary values of the Euclidean Pauli–Villars bubble (QF-32)

For positive internal masses and fixed real invariant s, the real log
modulus of the Feynman denominator is integrable on the parameter interval,
including at simple and double roots. Above the real invariant axis the
regularized denominator has modulus at least the modulus of the real
denominator. This gives a common integrable bound for its log modulus under
small vertical shifts. Conjugacy below the axis and the previously verified
jump then identify each edge as the real log-modulus integral plus or minus
half the jump. This includes the physical and regulator thresholds.
Only vertical limits at fixed s are considered. A Lorentzian contour
rotation, removing the regulator and more general cuts are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- The real logarithmic boundary term for one pair of internal masses. -/
noncomputable def bubbleInvariantBoundaryReal (a b s : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, Real.log |unequalBubbleDenominator a b s x|

/-- The integrable real log modulus gives the limit of the real part of
the one-pair bubble along the upper vertical edge. -/
theorem bubble_invariant_log_real_upper_limit (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x ↦ Real.log |unequalBubbleDenominator a b s x|) (Icc (0 : ℝ) 1) ∧
    Tendsto (fun ε : ℝ ↦ (bubbleInvariantLog a b (⟨s, ε⟩ : ℂ)).re)
      (𝓝[>] 0) (𝓝 (bubbleInvariantBoundaryReal a b s)) := by
  sorry

/-- Each vertical edge exists separately and equals the real logarithmic
term plus or minus half the invariant jump. -/
theorem euclidean_bubble_pv_invariant_edges (a b M s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    let R := (Real.pi ^ 2 * (bubbleInvariantBoundaryReal M M s - bubbleInvariantBoundaryReal a b s) : ℝ)
    let J := (Real.pi : ℂ) ^ 2 * (unequalBubbleDiscLimit M M s - unequalBubbleDiscLimit a b s)
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((R : ℂ) + J / 2)) ∧
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic a b M (⟨s, -ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((R : ℂ) - J / 2)) := by
  sorry

end Coelestis.QuantumFieldTheory
