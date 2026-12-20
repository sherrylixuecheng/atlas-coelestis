import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite photon-flux to diode bridge for Shockley--Queisser (1961). -/
set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse
noncomputable def finiteWindowPlanckSpectrum (temperature energy : ℝ) : ℝ :=
  energy^2 / (Real.exp (energy / temperature) - 1)
noncomputable def finiteWindowDiodePower (source cell cutoff gain emission g v : ℝ) : ℝ :=
  v * (gain * (∫ e in g..cutoff, finiteWindowPlanckSpectrum source e) -
    emission * (∫ e in g..cutoff, finiteWindowPlanckSpectrum cell e) * (Real.exp v - 1))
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
  sorry
end Coelestis.MaterialsResponse
