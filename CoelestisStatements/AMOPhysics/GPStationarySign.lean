import CoelestisStatements.AMOPhysics.GPPositiveStationaryMinimum

import CoelestisStatements.AMOPhysics.GPHarmonicLinearGround

import Mathlib.Topology.Algebra.Field

import Mathlib.Tactic

/-!
# AM-47 · What the sign condition on the competitor does

`gp_positive_stationary_minimal_unique` compares a positive stationary profile `u` of the
one-dimensional repulsive Gross–Pitaevskii functional with a competitor `v ≥ 0` of equal mass.

* `gp_stationary_minimal_unique_up_to_sign`: without `v ≥ 0` the energy excess is still
  nonnegative, and it vanishes only for `v = u` or `v = −u`.
* `gp_sign_flip_equal_energy`: `v = −u` does occur with zero excess, so the conclusion `v = u`
  needs the sign condition. The witness is the normalized Gaussian in a compensated trap, for
  every coupling `g`.

Assumptions: those of the original theorem (a differentiable logarithmic derivative `w`, equal
masses, integrability and vanishing boundary terms).

Proof sketch: zero excess forces `∫ (v² − u²)² = 0`, hence `v² = u²` by continuity; since `u` has
no zero on the connected line the sign of `v/u` is constant.

Catalogue id: AM-47. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Coelestis.AMOPhysics

/-- Minimality, and uniqueness up to a global sign, without a sign condition on `v`. -/
theorem gp_stationary_minimal_unique_up_to_sign
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ) (hg : 0 < g) (huPos : ∀ x, 0 < u x)
    (hLog : ∀ x, du x = w x * u x)
    (hRic : ∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hw : ∀ x, HasDerivAt w (dw x) x)
    (he : Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)))
    (hm : Integrable (fun x => v x ^ 2 - u x ^ 2))
    (hmass : (∫ x, v x ^ 2 - u x ^ 2) = 0)
    (hk : Integrable (fun x => (dv x - w x * v x) ^ 2))
    (hp : Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2))
    (hLeft : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0))
    (hRight : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0)) :
    0 ≤ (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) ∧
      ((∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) = 0 → v = u ∨ v = -u) := by
  sorry

/-- Counterexample to `v = u` when `v ≥ 0` is dropped: every other hypothesis holds, the energy
excess is zero and `v ≠ u`. -/
theorem gp_sign_flip_equal_energy (g : ℝ) :
    ∃ (u du v dv w dw V : ℝ → ℝ) (μ : ℝ),
      (∀ x, 0 < u x) ∧ (∀ x, du x = w x * u x) ∧
      (∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2) ∧
      (∀ x, HasDerivAt u (du x) x) ∧ (∀ x, HasDerivAt v (dv x) x) ∧
      (∀ x, HasDerivAt w (dw x) x) ∧
      Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) ∧
      Integrable (fun x => v x ^ 2 - u x ^ 2) ∧ (∫ x, v x ^ 2 - u x ^ 2) = 0 ∧
      Integrable (fun x => (dv x - w x * v x) ^ 2) ∧
      Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) ∧
      Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0) ∧
      Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0) ∧
      (∫ x, u x ^ 2) = 1 ∧
      (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) = 0 ∧ v ≠ u := by
  sorry

end Coelestis.AMOPhysics
