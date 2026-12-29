import Coelestis.QuantumFieldTheory.HaarLocalGauge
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

private theorem compact_configuration_separable : TopologicalSpace.SeparableSpace Ω :=
  TopologicalSpace.isSeparable_univ_iff.mp (isCompact_univ : IsCompact (univ : Set Ω)).isSeparable

theorem elitzur_weak_subsequence_invariant
    (states : ℕ → ProbabilityMeasure Ω)
    (hContinuous : ∀ a : G, Continuous (fun x : Ω => a • x))
    (hEventually : ∀ a : G,
      ∀ᶠ n in atTop, (states n).map (fun x : Ω => a • x) = states n) :
    ∃ (state : ProbabilityMeasure Ω) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (states ∘ φ) atTop (𝓝 state) ∧
      ∀ a : G, MeasurePreserving (fun x : Ω => a • x)
        (state : Measure Ω) (state : Measure Ω) := by
  letI : TopologicalSpace.SeparableSpace Ω := compact_configuration_separable
  obtain ⟨state, _, φ, hStrict, hLim⟩ :=
    (isCompact_univ : IsCompact (univ : Set (ProbabilityMeasure Ω))).tendsto_subseq
      (fun n => Set.mem_univ (states n))
  refine ⟨state, φ, hStrict, hLim, fun a => ?_⟩
  have hMap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (states ∘ φ) state hLim (hContinuous a)
  have hTail : (fun n => ((states ∘ φ) n).map (fun x : Ω => a • x)) =ᶠ[atTop]
      (states ∘ φ) :=
    hStrict.tendsto_atTop.eventually (hEventually a)
  have hPoint : state.map (fun x : Ω => a • x) = state :=
    tendsto_nhds_unique hMap (hLim.congr' hTail.symm)
  exact ⟨(hContinuous a).measurable,
    congrArg (fun ν : ProbabilityMeasure Ω => (ν : Measure Ω)) hPoint⟩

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
  letI : TopologicalSpace.SeparableSpace Ω := compact_configuration_separable
  letI : SecondCountableTopology Ω := UniformSpace.secondCountable_of_separable Ω
  have hContinuous (a : G) : Continuous (fun x : Ω => a • x) :=
    hAction.comp (continuous_const.prodMk continuous_id)
  obtain ⟨state, φ, hStrict, hLim, hInvariant⟩ :=
    elitzur_weak_subsequence_invariant states hContinuous hEventually
  refine ⟨state, φ, hStrict, hLim, fun A hA hCentered => ?_⟩
  have hJoint : Integrable (fun z : G × Ω => A (z.1 • z.2))
      (haar.prod (state : Measure Ω)) :=
    (hA.comp hAction).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact haar_localGauge_expectation_zero haar (state : Measure Ω) A hInvariant
    hJoint (ae_of_all _ hCentered)

end Coelestis.QuantumFieldTheory
