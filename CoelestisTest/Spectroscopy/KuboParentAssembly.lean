import CoelestisStatements.Spectroscopy.KuboParentAssembly

/-! SP-13 smoke test for the window-bound Kubo parent assembly. -/

set_option autoImplicit false
namespace Coelestis.Spectroscopy

#check kubo_parent_line_shape_of_window_bounds
#check kubo_gaussian_covariance_integrable
#check kubo_parent_gaussian_line_shape
#check kubo_gaussian_covariance_at_zero

example : True := by
  trivial

end Coelestis.Spectroscopy

namespace Coelestis.Spectroscopy
#check kubo_parent_gaussian_line_shape_from_process
end Coelestis.Spectroscopy

namespace Coelestis.Spectroscopy
#check kubo_parent_gaussian_spectrum_nonnegative_from_process
#check kubo_parent_gaussian_process_line_shape_and_spectrum
#check kubo_parent_weak_drive_absorption_rate

end Coelestis.Spectroscopy

namespace Coelestis.Spectroscopy

/-- The explicit Kubo covariance is normalized at zero lag. -/
example (ω₀ Δ τ : ℝ) :
    kuboCovarianceKernel ω₀ Δ τ 0 = (1 : ℂ) := by
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

end Coelestis.Spectroscopy
