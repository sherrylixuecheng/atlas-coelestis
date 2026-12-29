import CoelestisStatements.QuantumFieldTheory.HaarLocalGauge
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Gauge-invariant weak limit states on a compact configuration space (QF-29)

Represent the finite-volume laws on one compact metric configuration
space with continuous local gauge maps. Weak compactness gives one
subsequence on which the probability laws converge as states. For each
gauge map, its eventual invariance along the finite-volume sequence
passes to the limit by continuity of pushforward. The same weak limit
then has zero expectation for every continuous observable with zero
Haar average on each local orbit.

The chosen embedding of finite volumes and its eventual local gauge
invariance are hypotheses. The DLR property, uniqueness and the
nonzero-source thermodynamic construction are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {G : Type*} [Group G] [MulAction G Ω]

theorem elitzur_weak_subsequence_invariant
    (states : ℕ → ProbabilityMeasure Ω)
    (hContinuous : ∀ a : G, Continuous (fun x : Ω => a • x))
    (hEventually : ∀ a : G,
      ∀ᶠ n in atTop, (states n).map (fun x : Ω => a • x) = states n) :
    ∃ (state : ProbabilityMeasure Ω) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (states ∘ φ) atTop (𝓝 state) ∧
      ∀ a : G, MeasurePreserving (fun x : Ω => a • x)
        (state : Measure Ω) (state : Measure Ω) := by
  sorry

theorem elitzur_weak_state_haar_vanishing
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (haar : Measure G) [IsProbabilityMeasure haar]
    (states : ℕ → ProbabilityMeasure Ω)
    (hAction : Continuous (fun z : G × Ω => z.1 • z.2))
    (hEventually : ∀ a : G,
      ∀ᶠ n in atTop, (states n).map (fun x : Ω => a • x) = states n) :
    ∃ (state : ProbabilityMeasure Ω) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (states ∘ φ) atTop (𝓝 state) ∧
      ∀ A : Ω → ℝ, Continuous A → (∀ x, (∫ a, A (a • x) ∂haar) = 0) →
        (∫ x, A x ∂(state : Measure Ω)) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
