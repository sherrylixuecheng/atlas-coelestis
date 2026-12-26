import CoelestisStatements.GeneralRelativity.PenroseSingularity

import Mathlib.Tactic

/-!
# Chronological exit at the focusing bound: a Minkowski cone and closed regularity (GR-52)

GR-52.2 refutes the exit statement at `T = m / a` on the ordered real line. Here the same failure
occurs in Minkowski space. The ingoing radial null ray from the round sphere of radius `r₀` at
time zero reaches the tip at parameter `r₀`. The tip lies in the causal future of the sphere and
outside its chronological future. With `m = 2`, `a = 2 / r₀` and `θ s = -2 / (r₀ - s)` all
hypotheses of GR-52.1 hold and `m / a = r₀`.

If the expansion is differentiable on the closed interval `[0, T]` for a horismos segment, the
bound becomes strict and the generator has left by `T = m / a` itself.

Setting: `ℝ × E` with `E` a real normed space; the physical case is Euclidean three-space, where
`θ` is the expansion of the cone. The value of `θ` is given, not derived from a congruence.
Proof sketch: triangle inequality for the causal relations; `1/θ - s/m` is nondecreasing.
Catalogue id: GR-52. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set

/-- Points reached from the sphere of radius `r₀` at time zero with speed below one. -/
def sphereChronologicalFuture (E : Type*) [NormedAddCommGroup E] (r₀ : ℝ) : Set (ℝ × E) :=
  {p | ∃ x : E, ‖x‖ = r₀ ∧ ‖p.2 - x‖ < p.1}

/-- Points reached from the sphere of radius `r₀` at time zero with speed at most one. -/
def sphereCausalFuture (E : Type*) [NormedAddCommGroup E] (r₀ : ℝ) : Set (ℝ × E) :=
  {p | ∃ x : E, ‖x‖ = r₀ ∧ ‖p.2 - x‖ ≤ p.1}

/-- The causal relation of Minkowski space `ℝ × E`. -/
def flatCausal {E : Type*} [NormedAddCommGroup E] (p q : ℝ × E) : Prop :=
  ‖q.2 - p.2‖ ≤ q.1 - p.1

/-- The ingoing radial null ray that starts at `r₀ • n`. -/
def ingoingRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r₀ : ℝ) (n : E) (s : ℝ) :
    ℝ × E := (s, (r₀ - s) • n)

/-- A horismos segment with expansion regular on a closed interval is shorter than `m / a`. -/
theorem riccati_closed_interval_lt {θ dθ : ℝ → ℝ} {m a T : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hT : 0 ≤ T) (hInitial : θ 0 ≤ -a)
    (hDeriv : ∀ s ∈ Icc 0 T, HasDerivAt θ (dθ s) s)
    (hRiccati : ∀ s ∈ Icc 0 T, dθ s ≤ -(θ s) ^ 2 / m) : T < m / a := by
  sorry

/-- With the expansion regular on the closed horismos segment, exit holds at `T = m / a` too. -/
theorem chronological_exit_at_bound_of_closed_regular
    {M : Type*} {I J : Set M} (causal : M → M → Prop) (γ : ℝ → M)
    (hFuture : ∀ s, 0 ≤ s → γ s ∈ J)
    (hCausal : ∀ s t, 0 ≤ s → s ≤ t → causal (γ s) (γ t))
    (hPushUp : ∀ p ∈ I, ∀ q, causal p q → q ∈ I)
    {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hExpansion : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, γ s ∈ J \ I) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -a ∧
        (∀ s ∈ Icc 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Icc 0 T, dθ s ≤ -(θ s) ^ 2 / m))
    {T : ℝ} (hLate : m / a ≤ T) : γ T ∈ I := by
  sorry

/-- The ingoing cone of a round sphere in Minkowski space satisfies the hypotheses of the
Riccati exit theorem with `m = 2` and `a = 2 / r₀`, and its tip, at `m / a = r₀`, is outside
the chronological future of the sphere. -/
theorem minkowski_cone_exit_fails_at_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : ℝ} {n : E} (hUnit : ‖n‖ = 1) (hRadius : 0 < r₀) :
    (∀ s, 0 ≤ s → ingoingRay r₀ n s ∈ sphereCausalFuture E r₀) ∧
    (∀ s t, 0 ≤ s → s ≤ t → flatCausal (ingoingRay r₀ n s) (ingoingRay r₀ n t)) ∧
    (∀ p ∈ sphereChronologicalFuture E r₀, ∀ q, flatCausal p q →
      q ∈ sphereChronologicalFuture E r₀) ∧
    (∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, ingoingRay r₀ n s ∈
        sphereCausalFuture E r₀ \ sphereChronologicalFuture E r₀) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -(2 / r₀) ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / 2)) ∧
    2 / (2 / r₀) = r₀ ∧
    ingoingRay r₀ n r₀ ∉ sphereChronologicalFuture E r₀ := by
  sorry

end Coelestis.GeneralRelativity
