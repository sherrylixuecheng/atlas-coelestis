import Lightlike.Spacetime.Minkowski
import Mathlib.Tactic

/-!
# Inertial worldlines maximize proper time between fixed endpoints (SR-03 extension)

**Theory.** In Minkowski spacetime, among all future-directed timelike worldlines joining two
events, the straight (inertial) one has the largest proper time. This is the general form of the
twin paradox; the imported Physlib results cover only one instantaneous turn and SR-18 only
compares clocks through coordinate-speed bounds.

**Setting.** Flat spacetime `ℝ^{d+1} = Fin (d + 1) → ℝ`, units `c = 1`, metric
`η = diag(-1, 1, …, 1)`, and Lightlike's definitions: `properTime γ a b = ∫ₐᵇ √(-η(γ', γ')) dt`,
`tau v = √(-η(v, v))` (the proper time of the straight segment with displacement `v`), and
`IsFutureTimelike v` (`η(v, v) < 0` and `v⁰ > 0`).

**Assumptions** (explicit hypotheses): `a < b`; the worldline `γ` is `C¹` (`ContDiff ℝ 1 γ`) for an
arbitrary parameter, not necessarily proper or coordinate time; its tangent `γ'(t)` is
future-directed timelike for every `t ∈ [a, b]`.

**Results.**
* `displacement_isFutureTimelike`: the chord `γ b - γ a` is then future-directed timelike.
* `properTime_le_tau_displacement`: `properTime γ a b ≤ tau (γ b - γ a)`, the proper time of the
  inertial worldline with the same endpoints.
* `properTime_eq_tau_displacement_iff`: equality holds iff every tangent `γ'(t)`, `t ∈ [a, b]`, is a
  positive multiple of the chord, that is iff `γ` traverses the straight segment monotonically.
* Coordinate-time form (`γ'(t)⁰ = 1`, spatial speed `|x'(t)|² < 1`):
  `properTime_le_coordinate`: `∫ₐᵇ √(1 - |x'|²) dt ≤ √((b - a)² - |x(b) - x(a)|²)`, and
  `properTime_eq_coordinate_iff`: equality iff `γ'(t) = (γ b - γ a) / (b - a)` on `[a, b]`, that is
  iff the velocity `x'` is constant.

**Proof sketch.** Integrate the tangent: `∫ γ' = γ b - γ a` (fundamental theorem of calculus).
Pairing with a suitable linear functional and the strict Euclidean Cauchy–Schwarz inequality on the
spatial part shows that the chord is future timelike. Then integrate Lightlike's reverse
Cauchy–Schwarz inequality `τ(V) τ(γ') ≤ -η(V, γ')` with `V = γ b - γ a`, giving
`τ(V) · properTime ≤ -η(V, V) = τ(V)²`. Equality forces equality in the reverse Cauchy–Schwarz
inequality at every `t` (continuity), and that equality forces `γ'(t) ∥ V`.

**Not covered.** Merely causal (lightlike) tangents or piecewise-`C¹` worldlines with corners,
curved spacetimes (maximality of geodesics, conjugate points), and the variational
(Euler–Lagrange) derivation.

Catalogue: extension of SR-03 (after SR-18); proposed local entry SR-20.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike
open scoped ContDiff

/-- The chord of a `C¹` worldline with future-directed timelike tangents is future-directed
timelike. -/
theorem displacement_isFutureTimelike {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    IsFutureTimelike (γ b - γ a) := by
  sorry

/-- **Maximal proper time.** A `C¹` future-timelike worldline from `γ a` to `γ b` has proper time at
most that of the inertial worldline between the same events. -/
theorem properTime_le_tau_displacement {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    properTime γ a b ≤ tau (γ b - γ a) := by
  sorry

/-- **Equality case.** The bound is attained iff every tangent vector is a positive multiple of the
chord, i.e. the worldline is the straight segment traversed monotonically. -/
theorem properTime_eq_tau_displacement_iff {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    properTime γ a b = tau (γ b - γ a) ↔
      ∀ t ∈ Icc a b, ∃ k : ℝ, 0 < k ∧ deriv γ t = k • (γ b - γ a) := by
  sorry

/-- **Coordinate-time form.** For a worldline parametrized by inertial time with subluminal speed,
`∫ₐᵇ √(1 - |x'|²) dt ≤ √((b - a)² - |x(b) - x(a)|²)`. -/
theorem properTime_le_coordinate {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSub : ∀ t ∈ Icc a b, spatialSq (deriv γ t) < 1) :
    properTime γ a b ≤ Real.sqrt ((b - a) ^ 2 - spatialSq (γ b - γ a)) := by
  sorry

/-- **Coordinate-time equality case.** The bound is attained iff the four-velocity
`γ'(t) = (1, x'(t))` is constant, equal to the chord divided by `b - a`. -/
theorem properTime_eq_coordinate_iff {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSub : ∀ t ∈ Icc a b, spatialSq (deriv γ t) < 1) :
    properTime γ a b = Real.sqrt ((b - a) ^ 2 - spatialSq (γ b - γ a)) ↔
      ∀ t ∈ Icc a b, deriv γ t = (b - a)⁻¹ • (γ b - γ a) := by
  sorry

end Coelestis.SpecialRelativity
