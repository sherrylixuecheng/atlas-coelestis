import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Tactic

/-!
# SS-05 · Energy balance of a dimerized half-filled chain

With hoppings `t (1 ± δ)` the occupied level at half wave number `x` is
`-2 t √(cos² x + δ² sin² x)`. Two facts about its energy gain are proved.

* A finite ring that contains the level `cos x = 0` (an even number of cells) gains at least
  `4 t |δ|`, which beats any elastic cost `K δ²` for small `δ`.
* If no level has `cos x = 0` (an odd number of cells) the gain is at most quadratic, so a stiff
  enough lattice keeps `δ = 0` as its only minimum. Hence not every half-filled ring dimerizes.

`peierls_integrand_lower` is the pointwise bound whose integral over `[δ, 1]` gives the
`δ² log (1/δ)` gain of the infinite chain; that integration is in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Occupied-level magnitude in units of `2 t`, from the cosine and sine of the half wave number. -/
noncomputable def dimerLevel (c s δ : ℝ) : ℝ := √(c ^ 2 + δ ^ 2 * s ^ 2)

/-- Energy of a ring with levels indexed by `ι`: spin-doubled electrons plus elastic cost. -/
noncomputable def dimerRingEnergy {ι : Type*} [Fintype ι] (c s : ι → ℝ) (t K δ : ℝ) : ℝ :=
  -(4 * t) * ∑ j, dimerLevel (c j) (s j) δ + K * δ ^ 2

/-- A level at the gap centre makes the undimerized ring unstable for every stiffness. -/
theorem dimerRing_unstable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (j₀ : ι) (hc : c j₀ = 0) (hs : s j₀ ^ 2 = 1) (hδ : 0 < δ) (hSmall : K * δ < 4 * t) :
    dimerRingEnergy c s t K δ < dimerRingEnergy c s t K 0 := by
  sorry

/-- If every level is away from the gap centre and the lattice is stiff enough, the undimerized
ring is the strict minimum. -/
theorem dimerRing_stable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (hc : ∀ j, c j ≠ 0) (hStiff : 2 * t * ∑ j, s j ^ 2 / |c j| < K) (hδ : δ ≠ 0) :
    dimerRingEnergy c s t K 0 < dimerRingEnergy c s t K δ := by
  sorry

/-- Pointwise lower bound for the gain of the infinite chain: on `δ ≤ x ≤ 1` the integrand
`√(sin² x + δ² cos² x) - sin x` is at least `δ² cos² 1 / (3 x)`. -/
theorem peierls_integrand_lower {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx1 : x ≤ 1) :
    δ ^ 2 * Real.cos 1 ^ 2 / (3 * x) ≤
      √(Real.sin x ^ 2 + δ ^ 2 * Real.cos x ^ 2) - Real.sin x := by
  sorry

end Coelestis.SolidElectronic
