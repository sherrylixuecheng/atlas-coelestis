import Coelestis.Electromagnetism.CherenkovParentAssembly
open Filter Topology

/-!
# EL-45 · Scope-closed prescribed-track energy spectrum

The theorem is an assembly of the already proved finite-radius Green-field
limit and prescribed radiation-zone long-track limit.  The field is an input
model for a finite straight track in a homogeneous lossless medium. Endpoint conservation
is not used in this prescribed-field assembly.
-/

set_option autoImplicit false
namespace Coelestis.Electromagnetism

theorem cherenkov_scope_closed_energy_spectrum
    (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R /
        (2 * v * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  exact cherenkov_parent_frank_tamm q μ ω v c n hμ hω hv hc hn

end Coelestis.Electromagnetism
