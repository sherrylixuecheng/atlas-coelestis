import Coelestis.Plasma.PenroseSeparatedPDE

/-!
# PL-13 · Separated PDE threshold assembly

The normalized Penrose threshold is exposed directly as existence of an
integrable separated plane-wave perturbation solving both the transport and
Poisson equations.
-/

set_option autoImplicit false
namespace Coelestis.Plasma
open MeasureTheory

theorem penrose_separated_integrable_mode_exists_of_threshold
    (g : ℝ → ℝ) (hg : Integrable g) (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) (hthreshold : k ^ 2 < ∫ v, g v) :
    ∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave k z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
          deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave k z t)) x =
          ∫ v, penrosePlaneWave k z t x * f v) := by
  exact (penrose_separated_pde_threshold g hg heven c hsign k hk).mpr hthreshold

end Coelestis.Plasma
