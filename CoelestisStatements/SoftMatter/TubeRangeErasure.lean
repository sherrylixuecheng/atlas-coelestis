import CoelestisStatements.SoftMatter.TubeRouseReptation

/-!
# PS-11 · Complete erasure of an original sliding tube segment

The signed contour walk erases sections of its original interval as it
moves past them. Once vacated a section is regarded as lost. The original
interval of length `N` is gone when the span of the signed walk reaches
`N`. The same nonnegative waits run on this walk and the two bounding
symmetric absorbing walks. Bounding the erasure time by those exit
times gives the cubic order under Rouse drag.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- Unabsorbed signed displacement after the first `k` tosses. -/
def tubeSignedContour : ℕ → (ℕ → Bool) → ℤ
  | 0, _ => 0
  | k + 1, path =>
      (if path 0 then 1 else -1) + tubeSignedContour k (fun j => path (j + 1))

/-- The accumulated waits before the running span reaches the length of
the original tube. A wait at index `k` precedes toss `k`. -/
noncomputable def tubeRangeErasureWait (N : ℕ) (state : TubeResetState) : ℝ≥0∞ := by
  classical
  exact ⨆ n : ℕ, ∑ k ∈ (Finset.range n).filter (fun k =>
    ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i state.1 - tubeSignedContour j state.1 < (N : ℤ)),
    state.2 k

/-- A span of `N` cannot be reached while the path remains strictly within
radius `⌈N/2⌉`. First contact with radius `N` has already erased the tube. -/
theorem tube_range_erasure_between_exits (N : ℕ) (state : TubeResetState) :
    tubeCoinPhysicalExit (2 * ((N + 1) / 2)) ((N + 1) / 2) state ≤
      tubeRangeErasureWait N state ∧
    tubeRangeErasureWait N state ≤ tubeCoinPhysicalExit (2 * N) N state := by
  sorry

/-- Rouse hopping yields two-sided cubic bounds on the mean time for
complete erasure of the original tube in the sliding lattice model. -/
theorem tube_rouse_mean_range_erasure (N : ℕ) (hN : 0 < N)
    (a ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := tubeCoinClockMeasure ν
    ENNReal.ofReal ((a ^ 2 * ζ / (8 * θ)) * (N : ℝ) ^ 3) ≤
        (∫⁻ state, tubeRangeErasureWait N state ∂μ) ∧
      (∫⁻ state, tubeRangeErasureWait N state ∂μ) ≤
        ENNReal.ofReal ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3) := by
  sorry

end Coelestis.SoftMatter
