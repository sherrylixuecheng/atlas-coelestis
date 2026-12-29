import CoelestisStatements.QuantumFieldTheory.ElitzurOpenCircleWilsonParent

/-!
# QF-29 · Ordered weak limits of the open U(1) Wilson ensemble

At every fixed source, compactness gives subsequential weak accumulation on
the bare-link space. For any zero-source sequence and any choices of these
fixed-source limits, the limit of a further weak subsequence can be
approximated by one joint volume and source sequence. The open-lattice
joint theorem then gives local gauge invariance and the single-link
Haar law for that same ordered limit.
QF-29.48–49. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical Topology ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Limits of chosen row subsequential limits in a metric topology admit
a diagonal realization whose column indices tend to infinity. -/
theorem tendsto_diagonal_of_row_subsequences {X : Type*} [PseudoMetricSpace X]
    (laws : ℕ → ℕ → X) (fixed : ℕ → X) (limit : X)
    (hFixed : ∀ j, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (laws j ∘ φ) atTop (𝓝 (fixed j)))
    (hLimit : Tendsto fixed atTop (𝓝 limit)) :
    ∃ n : ℕ → ℕ, (∀ j, j ≤ n j) ∧ Tendsto (fun j => laws j (n j)) atTop (𝓝 limit) := by
  sorry

/-- Every fixed-source bare-link family has thermodynamic weak accumulations.
For any choices of one such law at each vanishing source, every subsequent
weak accumulation preserves the local gauge rotations and has Haar law
and zero complex phase expectation on each individual link. -/
theorem open_u1_wilson_exhaustion_ordered_limit
    (Λ : ℕ → Finset OpenU1Site) (hExhaust : ∀ x, ∀ᶠ n in atTop, x ∈ Λ n)
    (exterior : ℕ → OpenU1Link → Circle) (β : ℕ → ℝ) :
    ∃ states : ℝ → ℕ → ProbabilityMeasure (OpenU1Link → Circle),
      (∀ t n, (states t n : Measure (OpenU1Link → Circle)) =
        (openU1Gibbs (Λ n) (β n) t).map (exhaustionFill openU1Foot (Λ n) (exterior n))) ∧
      let Acc := fun t (ω : ProbabilityMeasure (OpenU1Link → Circle)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (states t ∘ φ) atTop (𝓝 ω)
      (∀ t : ℝ, ∃ ω, Acc t ω) ∧
      ∀ (h : ℕ → ℝ), Tendsto h atTop (𝓝 0) →
        ∀ (fixed : ℕ → ProbabilityMeasure (OpenU1Link → Circle)), (∀ j, Acc (h j) (fixed j)) →
          (∃ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (ψ : ℕ → ℕ),
            StrictMono ψ ∧ Tendsto (fixed ∘ ψ) atTop (𝓝 ω)) ∧
          ∀ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (ψ : ℕ → ℕ), StrictMono ψ →
            Tendsto (fixed ∘ ψ) atTop (𝓝 ω) →
            (∀ x : OpenU1Site, ∀ b : Circle, MeasurePreserving
              (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e))
              (ω : Measure (OpenU1Link → Circle)) (ω : Measure (OpenU1Link → Circle))) ∧
            ∀ e : OpenU1Link,
              (ω : Measure (OpenU1Link → Circle)).map (fun u => u e) = openU1Haar ∧
              (∫ u, ((u e : Circle) : ℂ) ∂(ω : Measure (OpenU1Link → Circle))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
