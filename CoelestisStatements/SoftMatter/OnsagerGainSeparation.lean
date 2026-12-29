import CoelestisStatements.SoftMatter.OnsagerGlobalThreshold
import CoelestisStatements.SoftMatter.OnsagerWeakCompactness

/-!
# PS-89 · Gain separation from a local isotropic stability bound

An entropy lower bound in terms of squared distance prevents favorable
competitors from having vanishing interaction gain when a supplied local
stability bound excludes a fixed neighborhood of isotropy. The resulting
positive gain floor gives threshold attainment if the corresponding gain
sublevel is compact and the entropy-to-gain ratio is lower semicontinuous.
For finite-entropy densities, the existing entropy control gives this floor
in L¹. Their matching probability measures lie in a weakly compact sublevel
of the continuous entropy tests. This argument uses a local stability input
and makes no general claim about a physical two-concentration transition.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.SoftMatter

/-- Local stability at the comparison coupling and quadratic entropy control
give strict distance and gain floors for any competitor winning below it. -/
theorem onsager_gain_floor_of_local_stability {A : Type*} (entropy gain deviation : A → ℝ)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hSquare : ∀ x, deviation x ^ 2 ≤ 4 * entropy x)
    (hLocal : ∀ x, deviation x ≤ δ → C * gain x ≤ entropy x)
    (x : A) (c : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C)
    (hBetter : entropy x < c * gain x) : δ < deviation x ∧ δ ^ 2 / (4 * C) < gain x := by
  sorry

/-- Compactness and lower semicontinuity on the explicit positive-gain
sublevel give a positively separated threshold minimizer and identify the exact global
isotropic-minimality interval in the centered functional. -/
theorem onsager_coexistence_from_local_gain_separation {A : Type*} [TopologicalSpace A]
    (entropy gain deviation : A → ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hSquare : ∀ x, deviation x ^ 2 ≤ 4 * entropy x)
    (hLocal : ∀ x, deviation x ≤ δ → C * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < C * gain x) :
    let S := {x | δ ^ 2 / (4 * C) ≤ gain x ∧ entropy x ≤ C * gain x}
    IsCompact S → LowerSemicontinuousOn (fun x => entropy x / gain x) S →
    ∃ (threshold : ℝ) (y : A), 0 ≤ threshold ∧ threshold < C ∧
      δ < deviation y ∧ δ ^ 2 / (4 * C) < gain y ∧
      entropy y - threshold * gain y = 0 ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x, 0 ≤ entropy x - c * gain x) ↔ c ≤ threshold) := by
  sorry

/-- Favorable density competitors give members of a single weakly compact
positive-gain sublevel when their centered gain agrees with the pair gain of
their associated probability measure. Only the upper bound on dual entropy
tests by the actual density entropy is needed for this inclusion. -/
theorem onsager_favorable_densities_in_weak_gain_sublevel
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (K : C(X × X, ℝ)) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    let E := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      ∫ x, f.val x * Real.log (f.val x) - f.val x + 1 ∂μ.toMeasure
    let D := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      ∫ x, |f.val x - 1| ∂μ.toMeasure
    let G := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      -(∫ z, K z * ((f.val z.1 - 1) * (f.val z.2 - 1)) ∂(μ.prod μ).toMeasure)
    let S := {ν | δ ^ 2 / (4 * C) ≤ onsagerWeakPairGain μ K ν ∧
      ∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ C * onsagerWeakPairGain μ K ν}
    (∀ f, D f ≤ δ → C * G f ≤ E f) →
    IsCompact S ∧ ∀ (f : OnsagerFiniteEntropyDensity μ.toMeasure) (ν : ProbabilityMeasure X),
      ν.toMeasure = μ.toMeasure.withDensity (fun x => ENNReal.ofReal (f.val x)) →
      G f = onsagerWeakPairGain μ K ν →
      ∀ c : ℝ, 0 ≤ c → c ≤ C → E f < c * G f → ν ∈ S := by
  sorry

end Coelestis.SoftMatter
