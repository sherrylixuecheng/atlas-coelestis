import Coelestis.Spectroscopy.DipoleSpectrumNonnegative
namespace Coelestis.Spectroscopy
example (f : ℝ → ℂ) (hf : Integrable f) (ν : ℝ) :
    0 ≤ (𝓕 (dipoleAutocorrelation f) ν).re :=
  (dipoleAutocorrelation_spectrum_nonnegative hf ν).1
end Coelestis.Spectroscopy
