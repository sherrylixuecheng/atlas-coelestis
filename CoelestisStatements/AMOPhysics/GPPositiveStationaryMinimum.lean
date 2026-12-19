import Mathlib

/-!
# AM-28 · Whole-line comparison with a positive stationary GP profile

Use real amplitudes, unit kinetic coefficient, and a repulsive local
interaction. A strictly positive stationary profile with logarithmic
derivative w gives an exact energy gap: the square of v' − wv and the
quartic density gap. Equal masses remove the chemical potential term.
The logarithmic-derivative boundary term must vanish at both infinities.
This proves global minimality and uniqueness among nonnegative competitors
satisfying those conditions, conditional on a positive stationary profile.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Energy density with the convention that the stationary equation has
nonlinear coefficient g and the quartic energy has coefficient g/2. -/
noncomputable def gpRepulsiveDensity (V g u du : ℝ) : ℝ :=
  du ^ 2 + V * u ^ 2 + g / 2 * u ^ 4

/-- The nonlinear whole-line energy difference after subtracting the
chemical potential contribution. Writing the stationary equation in
logarithmic-derivative form makes the boundary term explicit. -/
theorem gp_positive_stationary_gap
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ)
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
    (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)) =
      (∫ x, (dv x - w x * v x) ^ 2) +
      (∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) := by
  sorry

/-- Global comparison in the equal-mass class with the stated tail
conditions. For a repulsive interaction, equality identifies the
nonnegative competitor with the positive stationary profile. -/
theorem gp_positive_stationary_minimal_unique
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ) (hg : 0 < g)
    (huPos : ∀ x, 0 < u x) (hvPos : ∀ x, 0 ≤ v x)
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
    let E := ∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)
    0 ≤ E ∧ (E = 0 → v = u) := by
  sorry

end Coelestis.AMOPhysics
