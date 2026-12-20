import Coelestis.MaterialsResponse.ShockleyQueisserFluxDiodeBridge

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

example (source cell cutoff gain emission g : ℝ)
    (hGain : 0 < gain) (hEmission : 0 < emission)
    (hSourceFlux : 0 < ∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)
    (hCellFlux : 0 < ∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e) :
    ∃ v : ℝ, 0 < v ∧
      (1 + v) * Real.exp v = 1 +
        (gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)) /
          (emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e)) := by
  obtain ⟨v, hv, _, hs, _, _⟩ := finiteWindow_flux_to_diode source cell cutoff gain emission g
    hGain hEmission hSourceFlux hCellFlux
  exact ⟨v, hv, hs⟩

end Coelestis.MaterialsResponse
