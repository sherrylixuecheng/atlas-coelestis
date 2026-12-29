import CoelestisStatements.SoftMatter.TubeRandomHoldingClock
import CoelestisStatements.SoftMatter.TubeRenewalFiniteMean

/-!
# PS-87 · Independent midpoint resets of the random holding-time tube clock

Every renewal starts at the midpoint of the same absorbing tube shape and
uses a fresh fair-coin path and a fresh sequence of nonnegative holding times.
Their independent product gives the actual IID escape durations. The mean
duration is derived from the one-hop mean and the midpoint first-exit formula.
A separate independent product of centered coil steps gives a net displacement
on the joint space. The finite-mean renewal theorem gives its long-time
coordinate mean-square rate. Under the stated Rouse one-hop mean and coil
second moment, the midpoint time scales cubically and the diffusivity scales
as an inverse square. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function ProbabilityTheory Topology

namespace Coelestis.SoftMatter

/-- One reset is a fresh coin path and a fresh path of holding times. -/
abbrev TubeResetState := (ℕ → Bool) × (ℕ → ℝ≥0∞)

/-- The complete sequence of independently reset tube runs. -/
noncomputable def tubeResetMeasure (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measure (ℕ → TubeResetState) :=
  Measure.infinitePi (fun _ : ℕ => tubeCoinClockMeasure ν)

/-- The real exit duration of the nth run of the tube with midpoint `N`. -/
noncomputable def tubeMidpointResetWait (N k : ℕ) (runs : ℕ → TubeResetState) : ℝ :=
  (tubeCoinPhysicalExit (2 * N) N (runs k)).toReal

/-- Independent coil increments with the given coordinate step law. -/
noncomputable def tubeResetStepMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ρ)

/-- The net coordinate displacement after all renewals completed by time `t`. -/
def tubeResetDisplacement (P : ℝ → (ℕ → TubeResetState) → ℕ) (t : ℝ)
    (state : (ℕ → TubeResetState) × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (P t state.1), state.2 i

/-- The actual reset clock has measurable IID durations, simultaneously finite almost surely,
and its mean is the one-hop mean times the squared midpoint index. -/
theorem tube_midpoint_reset_waits_iid (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : (∫⁻ s, s ∂ν) ≠ ∞) (N : ℕ) (hN : 0 < N) :
    let μ := tubeResetMeasure ν
    let D := tubeMidpointResetWait N
    (∀ k, Measurable (D k)) ∧ iIndepFun D μ ∧
      (∀ k, IdentDistrib (D k) (D 0) μ μ) ∧
      (∀ᵐ runs ∂μ, ∀ k, tubeCoinPhysicalExit (2 * N) N (runs k) < ∞) ∧
      (∀ k, Integrable (D k) μ ∧ (∫ runs, D k runs ∂μ) =
        (N : ℝ) ^ 2 * (∫⁻ s, s ∂ν).toReal) := by
  sorry

/-- Independent resets from the actual midpoint clock give a cubic mean escape time and
inverse-square coordinate diffusivity. The displacement is the actual stopped net sum
on the product of the independent clock and increment laws. -/
theorem tube_midpoint_reset_diffusion (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ)
    (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ) (hFinite : (∫⁻ s, s ∂ν) ≠ ∞)
    (hScale : (∫⁻ s, s ∂ν).toReal = a ^ 2 * ζ * (N : ℝ) / (2 * θ))
    (hSteps : MemLp (id : ℝ → ℝ) 2 ρ) (hCenter : (∫ x, x ∂ρ) = 0)
    (hSecond : (∫ x, x ^ 2 ∂ρ) = (N : ℝ) * b ^ 2 / 3) :
    let μ := tubeResetMeasure ν
    let Q := tubeResetStepMeasure ρ
    let D := tubeMidpointResetWait N
    (∫ runs, D 0 runs ∂μ) = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
      ∃ P : ℝ → (ℕ → TubeResetState) → ℕ, (∀ t, Measurable (P t)) ∧
        (∀ᵐ runs ∂μ, ∀ t : ℝ, 0 ≤ t →
          tubeRenewalEpoch D (P t runs) runs ≤ t ∧ t < tubeRenewalEpoch D (P t runs + 1) runs) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (fun state => tubeResetDisplacement P t state ^ 2) (μ.prod Q)) ∧
        Tendsto (fun t : ℝ => (∫ runs, (P t runs : ℝ) ∂μ) / t) atTop
          (𝓝 (1 / ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3))) ∧
        Tendsto (fun t : ℝ => (∫ state, tubeResetDisplacement P t state ^ 2 ∂μ.prod Q) / (2 * t))
          atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2)) := by
  sorry

end Coelestis.SoftMatter
