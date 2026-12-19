import RBMProof.Statement
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-!
# SM-36 · Almost-sure trajectory accuracy for common random-batch couplings

For sizes that are eventually at least linear in the sequence index,
the exponent-two hitting-probability estimate is summable. On a common
probability space the Borel–Cantelli lemma then gives eventual trajectory
accuracy, uniformly over the time horizon and particles. The Coulomb and
screened Coulomb corollary uses the input systems and scale assumptions of
the critical random-batch theorem. The common-space realizations, with the
same hitting-event probabilities, are assumed in the common-space theorem.
The product-space theorem constructs these realizations by coordinate
projection from the supplied systems.
-/

namespace Coelestis.StatMech

open Filter MeasureTheory Set RBMProof
open scoped Topology

universe u v

/-- The norm of the difference between one particle and its reference path. -/
noncomputable def randomBatchError {d : ℕ} {K : Space d → Space d} {ρ ν β σ T : ℝ}
    (S : SequenceData d K ρ ν β σ T) (k : ℕ) (w : S.Ω k) (t : ℝ)
    (i : Fin (S.N k)) : ℝ :=
  letI := S.measurableSpace k
  ‖(S.system k).particle t w i - (S.system k).reference t w i‖

/-- An eventual inverse-square bound in system size gives eventual avoidance of
the exceptional events almost surely if sizes eventually dominate the index. -/
theorem random_batch_ae_avoidance {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ → ℕ) (hit : ℕ → Set Ω)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ N k)
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      μ.real (hit k) ≤ C * (N k : ℝ) ^ (-2 : ℝ)) :
    ∀ᵐ w ∂μ, ∀ᶠ k in atTop, w ∉ hit k := by
  sorry

/-- The lifted coupled paths eventually lie within the critical error threshold,
simultaneously for every time and particle, on a common full-measure set. -/
theorem critical_random_batch_ae_accuracy {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {m : ℝ} (hm : m = 0 ∨ m = 1)
    {ρ ν β α σ T : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hCut : β < min 1 (ρ + ν) / (n + 1 : ℝ))
    (hα : 0 < α) (hRate : α < (min 1 (ρ + ν) - ((n : ℝ) - 1) * β) / 2)
    (S : SequenceData.{u} (n + 1) (fun x => c • integratedHeatGradient n m x) ρ ν β σ T)
    (liftSample : ∀ k, Ω → S.Ω k)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ S.N k)
    (hLaw : ∀ k, μ (liftSample k ⁻¹' hitEvent S α k) = S.P k (hitEvent S α k)) :
    ∀ᵐ w ∂μ, (∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
      randomBatchError S k (liftSample k w) t i < (S.N k : ℝ) ^ (-α)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (liftSample k w) t i < ε) := by
  sorry

/-- SM-36.3: Almost-sure uniform accuracy on the countable product of the
supplied probability spaces, using coordinate lifts. -/
theorem critical_random_batch_product_accuracy {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {m : ℝ} (hm : m = 0 ∨ m = 1)
    {ρ ν β α σ T : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hCut : β < min 1 (ρ + ν) / (n + 1 : ℝ))
    (hα : 0 < α) (hRate : α < (min 1 (ρ + ν) - ((n : ℝ) - 1) * β) / 2)
    (S : SequenceData.{u} (n + 1) (fun x => c • integratedHeatGradient n m x) ρ ν β σ T)
    (hGrowth : ∀ᶠ k in atTop, k + 1 ≤ S.N k) :
    letI := S.measurableSpace
    letI := S.probability
    ∀ᵐ w ∂Measure.infinitePi S.P,
      (∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (w k) t i < (S.N k : ℝ) ^ (-α)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ i,
        randomBatchError S k (w k) t i < ε) := by
  sorry

end Coelestis.StatMech
