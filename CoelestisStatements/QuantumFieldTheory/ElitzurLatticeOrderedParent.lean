import CoelestisStatements.QuantumFieldTheory.ElitzurOpenCircleOrderedParent
import Mathlib.Data.Nat.Pairing

/-!
# QF-29 · Ordered weak limits on general lattice exhaustions

For the exact finite-volume Gibbs laws with finite coordinate footprints,
protected interiors and arbitrary exterior filling, coordinatewise tightness
gives weak thermodynamic accumulations at each source and weak accumulations
of every sequence selected from these. Joint probability-small local source
changes imply that every zero-source ordered accumulation is locally
gauge invariant and satisfies Haar cancellation for integrable probes.
QF-29.50. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Along an arbitrary exhausting sequence of protected interiors, the Gibbs
laws at each fixed source have weak thermodynamic accumulation laws. With
uniform coordinate tightness over volumes and sources, every selection of
such laws has a weak accumulation. When the source tends to zero and its
local log change tends to zero in Gibbs probability jointly with volume,
each ordered accumulation has local gauge invariance and integrable Haar
cancellation. -/
theorem elitzur_lattice_exhaustion_ordered_limit {I C G : Type*} [Countable C] [MeasurableSpace G]
    {X : C → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace.MetrizableSpace (X c)]
    [∀ c, SecondCountableTopology (X c)] [∀ c, MeasurableSpace (X c)] [∀ c, BorelSpace (X c)]
    (haar : Measure G) [IsProbabilityMeasure haar] (foot : C → Finset I)
    (Λ interior : ℕ → Finset I) (hSub : ∀ n, interior n ⊆ Λ n)
    (hExhaust : ∀ x : I, ∀ᶠ n in atTop, x ∈ interior n)
    (exterior : ℕ → ∀ c, X c) (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (hLocal : ∀ x b c, x ∉ foot c → ∀ y : X c, rot x b c y = y)
    (hCont : ∀ x b c, Continuous (rot x b c))
    (hAction : ∀ x c, Measurable (fun p : G × X c => rot x p.1 c p.2))
    (base : ∀ n, Measure (ExhaustionField X foot (Λ n))) [∀ n, IsProbabilityMeasure (base n)]
    (bulk : ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (source : ℝ → ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (boundary : ∀ n, ExhaustionBoundary X foot (Λ n) (interior n) → ℝ)
    (hL : ∀ t n, Measurable (exhaustionLogWeight (bulk n) (source t n) (boundary n)))
    (hWeight : ∀ t n, Integrable (fun p =>
      Real.exp (exhaustionLogWeight (bulk n) (source t n) (boundary n) p)) (base n))
    (hReference : ∀ n x b, x ∈ interior n →
      MeasurePreserving (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b) (base n) (base n))
    (hBulk : ∀ n x b p, x ∈ interior n →
      bulk n (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p) = bulk n p)
    (hSource : ∀ x b (ε : ℝ), 0 < ε →
      Tendsto (fun tn : ℝ × ℕ =>
        ((base tn.2).tilted (exhaustionLogWeight (bulk tn.2) (source tn.1 tn.2)
          (boundary tn.2))).real
          {p | ε ≤ |source tn.1 tn.2
            ((exhaustionInteriorGauge foot (Λ tn.2) (interior tn.2) rot x b).symm p) -
              source tn.1 tn.2 p|}) (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 0))
    (hTight : ∀ c, IsTightMeasureSet (range fun tn : ℝ × ℕ =>
      ((base tn.2).tilted (exhaustionLogWeight (bulk tn.2) (source tn.1 tn.2) (boundary tn.2))).map
        (fun p => exhaustionFill foot (Λ tn.2) (exterior tn.2) p c))) :
    ∃ states : ℝ → ℕ → ProbabilityMeasure (∀ c, X c),
      (∀ t n, (states t n : Measure (∀ c, X c)) =
        ((base n).tilted (exhaustionLogWeight (bulk n) (source t n) (boundary n))).map
          (exhaustionFill foot (Λ n) (exterior n))) ∧
      let Acc := fun t (ω : ProbabilityMeasure (∀ c, X c)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (states t ∘ φ) atTop (𝓝 ω)
      (∀ t, ∃ ω, Acc t ω) ∧
      ∀ (h : ℕ → ℝ), Tendsto h atTop (𝓝 0) →
        ∀ (fixed : ℕ → ProbabilityMeasure (∀ c, X c)), (∀ j, Acc (h j) (fixed j)) →
          (∃ (ω : ProbabilityMeasure (∀ c, X c)) (ψ : ℕ → ℕ),
            StrictMono ψ ∧ Tendsto (fixed ∘ ψ) atTop (𝓝 ω)) ∧
          ∀ (ω : ProbabilityMeasure (∀ c, X c)) (ψ : ℕ → ℕ), StrictMono ψ →
            Tendsto (fixed ∘ ψ) atTop (𝓝 ω) →
            ∀ x : I,
              (∀ b, MeasurePreserving (fun p : ∀ c, X c => fun c => rot x b c (p c))
                (ω : Measure (∀ c, X c)) (ω : Measure (∀ c, X c))) ∧
              ∀ F : (∀ c, X c) → ℝ, Integrable F (ω : Measure (∀ c, X c)) →
                (∀ᵐ p ∂(ω : Measure (∀ c, X c)), (∫ b, F (fun c => rot x b c (p c)) ∂haar) = 0) →
                (∫ p, F p ∂(ω : Measure (∀ c, X c))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
