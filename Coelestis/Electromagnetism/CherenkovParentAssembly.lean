import Coelestis.Electromagnetism.CherenkovPowerLimit
open Filter Topology

/-!
# EL-45 · Frank--Tamm parent assembly

This assembly combines the prescribed Green-field sphere-power limit with the
long-track radiation-zone limit.  It follows Frank and Tamm's finite-track
sinc-squared argument, https://doi.org/10.1103/PhysRev.34.600.  Maxwell
field construction and endpoint conservation remain outside this statement.
-/
set_option autoImplicit false
namespace Coelestis.Electromagnetism

/-- The finite-track Green-field power limit and its Frank--Tamm long-track
limit, under the explicit positive-parameter assumptions. -/
theorem cherenkov_parent_frank_tamm
    (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) :=
  frankTamm_of_green_sphere_power q μ ω v c n hμ hω hv hc hn

end Coelestis.Electromagnetism
