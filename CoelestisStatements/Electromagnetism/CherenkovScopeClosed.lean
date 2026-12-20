import CoelestisStatements.Electromagnetism.CherenkovParentAssembly

/-!
# EL-45 · Scope-closed prescribed-track energy spectrum

This child records the smallest closed result assembled from the prescribed
finite straight-track Green field and its radiation-zone long-track limit.
The medium, track speed, charge, permeability, frequency and light speed are
explicit real inputs.  Maxwell reconstruction, the full Frank–Tamm derivation,
and any joint or infinite-track field limit are outside the statement. Endpoint conservation is a separate identity and is not used here.
-/

set_option autoImplicit false
namespace Coelestis.Electromagnetism

/-- For the prescribed finite track, the far-field energy spectrum per path
length has a radius limit, followed by the long-track Frank–Tamm limit. -/
theorem cherenkov_scope_closed_energy_spectrum
    (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R /
        (2 * v * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  sorry

end Coelestis.Electromagnetism
