import Mathlib

/-!
# Twin paradox for polygonal worldlines (SR-03 extension)

**Theory.** In Minkowski spacetime the proper time along a straight segment with displacement
`v = (v⁰, v⃗)` is `τ(v) = √((v⁰)² - |v⃗|²)` (units `c = 1`). For future-directed causal
displacements the reverse triangle inequality `τ(u) + τ(v) ≤ τ(u + v)` holds; by induction, a
traveller whose worldline is a polygon with legs `v₁, …, vₙ` ages `Σ τ(vᵢ)`, never more than the
inertial twin who goes straight between the same two events and ages `τ(Σ vᵢ)`.

**Setting.** `1 + d` dimensions for any `d : ℕ` (so both `1 + 1` and `1 + 3`); a displacement is a
pair `(t, x) : ℝ × EuclideanSpace ℝ (Fin d)` with the Euclidean norm on the spatial part, and the
sum of displacements is componentwise. Definitions in this file:
* `minkowskiProperTime v = √(v.1² - ‖v.2‖²)`;
* `IsFutureCausalVec v : ‖v.2‖ ≤ v.1` (future-directed causal or zero; includes lightlike legs);
* `IsFutureTimelikeVec v : ‖v.2‖ < v.1` (future-directed timelike).

**Assumptions** (explicit hypotheses): every leg is future causal (respectively future timelike).
The legs are given as a `List`, so any finite number of corners is allowed; the empty list (no
motion) is included and gives `0 ≤ 0`.

**Results.**
* `isFutureCausalVec_add`, `isFutureCausalVec_list_sum`: the future causal cone is closed under
  sums, so the stay-at-home displacement `Σ vᵢ` is future causal.
* `minkowskiProperTime_add_le`: the two-leg reverse triangle inequality.
* `minkowskiProperTime_list_sum_le`: `Σ τ(vᵢ) ≤ τ(Σ vᵢ)` for future-causal legs.
* `twin_paradox_polygonal`: the same for future-timelike legs (the twin-paradox form).

**Proof sketch.** With `a = u⁰, b = v⁰, p = |u⃗|, q = |v⃗|`, `p ≤ a`, `q ≤ b`:
`(a² - p²)(b² - q²) = (ab - pq)² - (aq - pb)² ≤ (ab - pq)²`, so
`√(a² - p²) √(b² - q²) ≤ ab - pq`; squaring the left side of the claim and using
`|u⃗ + v⃗| ≤ p + q` gives `(τ(u) + τ(v))² ≤ (a + b)² - |u⃗ + v⃗|² = τ(u + v)²`. The polygonal case
follows by induction on the list.

**Not covered.** The equality case (all legs positive multiples of one vector), strictness for
non-collinear timelike legs, smooth worldlines (see SR-20), curved spacetime, and any coordinate
formula `τ = t / γ` (see SR-18). Nothing here depends on Physlib or other Atlas modules.

Catalogue: extension of SR-03 (several corners). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

/-- Proper time `√(t² - ‖x‖²)` of the straight segment with displacement `v = (t, x)`, `c = 1`. -/
noncomputable def minkowskiProperTime {d : ℕ} (v : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (v.1 ^ 2 - ‖v.2‖ ^ 2)

/-- Future-directed causal displacement (or zero): `‖x‖ ≤ t`. -/
def IsFutureCausalVec {d : ℕ} (v : ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖v.2‖ ≤ v.1

/-- Future-directed timelike displacement: `‖x‖ < t`. -/
def IsFutureTimelikeVec {d : ℕ} (v : ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖v.2‖ < v.1

/-- The future causal cone is closed under addition. -/
theorem isFutureCausalVec_add {d : ℕ} (u v : ℝ × EuclideanSpace ℝ (Fin d))
    (hu : IsFutureCausalVec u) (hv : IsFutureCausalVec v) : IsFutureCausalVec (u + v) := by
  sorry

/-- The sum of finitely many future-causal displacements is future causal. -/
theorem isFutureCausalVec_list_sum {d : ℕ} (vs : List (ℝ × EuclideanSpace ℝ (Fin d)))
    (hvs : ∀ v ∈ vs, IsFutureCausalVec v) : IsFutureCausalVec vs.sum := by
  sorry

/-- Reverse triangle inequality for two future-causal displacements:
`τ(u) + τ(v) ≤ τ(u + v)`. -/
theorem minkowskiProperTime_add_le {d : ℕ} (u v : ℝ × EuclideanSpace ℝ (Fin d))
    (hu : IsFutureCausalVec u) (hv : IsFutureCausalVec v) :
    minkowskiProperTime u + minkowskiProperTime v ≤ minkowskiProperTime (u + v) := by
  sorry

/-- Polygonal twin paradox, causal form: for finitely many future-causal legs,
`Σ τ(vᵢ) ≤ τ(Σ vᵢ)`. -/
theorem minkowskiProperTime_list_sum_le {d : ℕ} (vs : List (ℝ × EuclideanSpace ℝ (Fin d)))
    (hvs : ∀ v ∈ vs, IsFutureCausalVec v) :
    (vs.map minkowskiProperTime).sum ≤ minkowskiProperTime vs.sum := by
  sorry

/-- Twin paradox for polygonal worldlines: a traveller whose worldline has finitely many
future-timelike straight legs `vᵢ` ages `Σ τ(vᵢ)`, at most the proper time `τ(Σ vᵢ)` of the
inertial twin between the same two events. -/
theorem twin_paradox_polygonal {d : ℕ} (vs : List (ℝ × EuclideanSpace ℝ (Fin d)))
    (hvs : ∀ v ∈ vs, IsFutureTimelikeVec v) :
    (vs.map minkowskiProperTime).sum ≤ minkowskiProperTime vs.sum := by
  sorry

end Coelestis.SpecialRelativity
