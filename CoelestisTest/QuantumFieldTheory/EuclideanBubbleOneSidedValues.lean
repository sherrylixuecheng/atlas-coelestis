import Coelestis.QuantumFieldTheory.EuclideanBubbleOneSidedValues

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

private theorem bubbleBoundary_at_zero_equal_masses (a : ℝ) :
    bubbleInvariantBoundaryReal a a 0 = Real.log (a ^ 2) := by
  have hDen (x : ℝ) : unequalBubbleDenominator a a 0 x = a ^ 2 := by
    unfold unequalBubbleDenominator
    ring
  simp [bubbleInvariantBoundaryReal, hDen, abs_of_nonneg (sq_nonneg a),
    Measure.real, Real.volume_Icc]

-- At zero invariant the two equal-mass denominators are constant.
example :
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic 1 1 2 (⟨0, ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 * Real.log 4 : ℝ) : ℂ)) ∧
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic 1 1 2 (⟨0, -ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 * Real.log 4 : ℝ) : ℂ)) := by
  have h := euclidean_bubble_pv_invariant_edges 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [bubbleBoundary_at_zero_equal_masses, unequalBubbleDiscLimit] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4), Complex.ofReal_ofNat] using h

-- The physical double root at s = 4 is included, and the edges agree there.
example :
    ∃ R : ℝ,
      Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic 1 1 2 (⟨4, ε⟩ : ℂ)) (𝓝[>] 0) (𝓝 (R : ℂ)) ∧
      Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic 1 1 2 (⟨4, -ε⟩ : ℂ)) (𝓝[>] 0) (𝓝 (R : ℂ)) := by
  refine ⟨Real.pi ^ 2 * (bubbleInvariantBoundaryReal 2 2 4 - bubbleInvariantBoundaryReal 1 1 4), ?_⟩
  have h := euclidean_bubble_pv_invariant_edges 1 1 2 4
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [unequalBubbleDiscLimit] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] using h

end CoelestisTest.QuantumFieldTheory
