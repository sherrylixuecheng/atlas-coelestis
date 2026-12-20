import Coelestis.MaterialsResponse.ShockleyQueisserDiode
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


/-!
# MR-15 · finite photon-flux to diode bridge

Shockley--Queisser detailed balance (J. Appl. Phys. 32 (1961), 510,
doi:10.1063/1.1736034) reduces a fixed-gap finite spectral window to a
diode with generation and dark prefactors equal to the corresponding photon
fluxes.  This file records that bridge with the flux positivity assumptions
explicit.  It does not evaluate the Planck integrals or take spectral limits.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

noncomputable def finiteWindowPlanckSpectrum (temperature energy : ℝ) : ℝ :=
  energy^2 / (Real.exp (energy / temperature) - 1)


noncomputable def finiteWindowDiodePower (source cell cutoff gain emission g v : ℝ) : ℝ :=
  v * (gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e) -
    emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e) * (Real.exp v - 1))

/-- Finite photon fluxes furnish the generation and dark prefactors of the
reduced radiative diode, and hence an interior maximum-power voltage. -/
theorem finiteWindow_flux_to_diode
    (source cell cutoff gain emission g : ℝ)
    (hGain : 0 < gain) (hEmission : 0 < emission)
    (hSourceFlux : 0 < ∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)
    (hCellFlux : 0 < ∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e) :
    ∃ v : ℝ, 0 < v ∧
      v < Real.log (1 +
        (gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)) /
          (emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e))) ∧
      (1 + v) * Real.exp v = 1 +
        (gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)) /
          (emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e)) ∧
      finiteWindowDiodePower source cell cutoff gain emission g v =
        (emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e)) *
          Real.exp v * v^2 ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ v →
        finiteWindowDiodePower source cell cutoff gain emission g u <
          finiteWindowDiodePower source cell cutoff gain emission g v := by
  let G := gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e)
  let D := emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e)
  have hG : 0 < G := mul_pos hGain hSourceFlux
  have hD : 0 < D := mul_pos hEmission hCellFlux
  obtain ⟨v, hv, hlog, hstat, hpow, hmax⟩ := radiative_diode_optimum G D hG hD
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · simpa [G, D] using hlog
  · simpa [G, D] using hstat
  · simpa [finiteWindowDiodePower, G, D] using hpow
  · intro u hu huv
    simpa [finiteWindowDiodePower, G, D] using hmax u hu huv

end Coelestis.MaterialsResponse
