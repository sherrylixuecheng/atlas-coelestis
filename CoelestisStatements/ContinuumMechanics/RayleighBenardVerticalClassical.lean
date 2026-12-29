import CoelestisStatements.ContinuumMechanics.RayleighBenardVerticalReconstruction

/-!
# FL-20 · Classical vertical evolution at positive time

For a fixed horizontal wavenumber, arbitrary square-integrable initial data
define a strongly continuous odd-extension trajectory. At positive time the
trajectory has real representatives that satisfy the pressure-eliminated
Boussinesq equations and the free isothermal conditions. The weighted narrow
time-strip bounds justify spatial and temporal differentiation of the modal
series. Horizontal Fourier synthesis is a separate step.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

/-- The fixed-horizontal strong initial-value solution is classical at positive time
and attains the prescribed initial profiles in the (L²) norm of their odd extensions. -/
theorem rayleigh_benard_vertical_classical_ivp (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₀ θ₀ : ℝ → ℝ)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioc 0 1)))
    (hθ₀ : MemLp θ₀ 2 (volume.restrict (Ioc 0 1))) :
    ∃ (w θ : ℝ → ℝ → ℝ) (U V : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))),
      Continuous U ∧ Continuous V ∧
      U 0 = oddIntervalL2 w₀ hw₀ ∧ V 0 = oddIntervalL2 θ₀ hθ₀ ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        ∃ F G : C(AddCircle (2 : ℝ), ℂ),
          ContinuousMap.toLp 2 haarAddCircle ℂ F = U t ∧
          ContinuousMap.toLp 2 haarAddCircle ℂ G = V t ∧
          ∀ z : ℝ, F (z : AddCircle (2 : ℝ)) = (w t z : ℂ) ∧
            G (z : AddCircle (2 : ℝ)) = (θ t z : ℂ)) ∧
      ∀ t > 0,
        w t 0 = 0 ∧ w t 1 = 0 ∧ θ t 0 = 0 ∧ θ t 1 = 0 ∧
        rayleighBenardVertical k (w t) 0 = 0 ∧ rayleighBenardVertical k (w t) 1 = 0 ∧
        (∀ z, DifferentiableAt ℝ (w t) z ∧ DifferentiableAt ℝ (deriv (w t)) z ∧
          DifferentiableAt ℝ (θ t) z ∧ DifferentiableAt ℝ (deriv (θ t)) z ∧
          DifferentiableAt ℝ (rayleighBenardVertical k (w t)) z ∧
          DifferentiableAt ℝ (deriv (rayleighBenardVertical k (w t))) z ∧
          HasDerivAt (fun s => rayleighBenardVertical k (w s) z)
            (Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z -
              Pr * Ra * k ^ 2 * θ t z) t ∧
          HasDerivAt (fun s => θ s z) (rayleighBenardVertical k (θ t) z + w t z) t) := by
  sorry

end Coelestis.ContinuumMechanics
