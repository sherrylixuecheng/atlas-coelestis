import Coelestis.Spectroscopy.KuboCovarianceIntegrability

/-! Known-answer check for the exponential Kubo envelope prerequisite. -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Spectroscopy

example : Integrable (fun u : ℝ => Real.exp (-((1 : ℝ) * |u|))) := by
  simpa using kubo_covariance_envelope_integrable 1 (by norm_num)

end Coelestis.Spectroscopy
