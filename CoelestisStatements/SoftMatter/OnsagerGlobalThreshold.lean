import CoelestisStatements.SoftMatter.OnsagerDiluteGlobalMinimum

/-!
# PS-13 · Global isotropic threshold for the centered Onsager functional

The free energy relative to isotropy is entropy minus coupling times the
interaction gain. The infimum of entropy divided by positive gain gives
the exact interval of couplings on which isotropy is globally minimizing.
The dilute bound gives a positive lower endpoint for the threshold, and
any strict ordered trial gives a strict upper bound. The infimum argument
requires neither a restriction to quadrupole trials nor a compactness
assumption. Attainment by a distinct density at the threshold requires
additional analysis.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- One threshold controls all competitors in an entropy-minus-interaction model. -/
theorem onsager_global_threshold_from_gain {A : Type*} (entropy gain : A → ℝ)
    (low trial : ℝ) (hTrial : 0 < trial)
    (hEntropy : ∀ x, 0 ≤ entropy x) (hDilute : ∀ x, low * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < trial * gain x) :
    ∃ threshold : ℝ, low ≤ threshold ∧ threshold < trial ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x, 0 ≤ entropy x - c * gain x) ↔ c ≤ threshold) := by
  sorry

/-- Normalized nonnegative densities for which the relative entropy is finite. -/
def OnsagerFiniteEntropyDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  {f : X → ℝ // (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = 1 ∧
    Integrable (fun x => f x * Real.log (f x) - f x + 1) μ}

/-- The isotropic threshold for all finite-entropy densities of a bounded centered model. -/
theorem onsager_density_global_threshold {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : X × X → ℝ) (B trial : ℝ)
    (hB : 0 < B) (hTrial : 0 < trial)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B) :
    let E := fun f : OnsagerFiniteEntropyDensity μ =>
      ∫ x, f.val x * Real.log (f.val x) - f.val x + 1 ∂μ
    let G := fun f : OnsagerFiniteEntropyDensity μ =>
      -(∫ z, K z * ((f.val z.1 - 1) * (f.val z.2 - 1)) ∂(μ.prod μ))
    (∃ f, E f < trial * G f) →
    ∃ threshold : ℝ, 1 / (4 * B) ≤ threshold ∧ threshold < trial ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ f, 0 ≤ E f - c * G f) ↔ c ≤ threshold) := by
  sorry

/-- Compactness away from isotropy and a local ratio bound suffice for coexistence. -/
theorem onsager_coexistence_of_compact_gain {A : Type*} [TopologicalSpace A]
    (entropy gain : A → ℝ) (S : Set A) (trial : ℝ)
    (hEntropy : ∀ x, 0 ≤ entropy x) (hCompact : IsCompact S)
    (hGain : ∀ x ∈ S, 0 < gain x)
    (hRatio : LowerSemicontinuousOn (fun x => entropy x / gain x) S)
    (hOutside : ∀ x ∉ S, trial * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < trial * gain x) :
    ∃ (threshold : ℝ) (y : A), y ∈ S ∧ 0 ≤ threshold ∧ threshold < trial ∧
      entropy y - threshold * gain y = 0 ∧
      (∀ x, 0 ≤ entropy x - threshold * gain x) ∧
      (∀ x ∉ S, 0 < gain x → 0 < entropy x - threshold * gain x) := by
  sorry

end Coelestis.SoftMatter
