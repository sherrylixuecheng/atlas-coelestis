import Coelestis.QuantumFieldTheory.SpacelikeAnalyticContinuation
open Set
namespace Coelestis.QuantumFieldTheory
/-- Human reference: the Jost analytic-continuation argument is presented in
Streater--Wightman, *PCT, Spin and Statistics, and All That*,
https://doi.org/10.1007/978-3-662-12915-6.  This assembly retains only the
explicit connected-domain hypothesis formalized below. -/
theorem qf08_spacelike_parent {U : Set ℂ} {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U) (hc : IsPreconnected U) (h : (-1 : ℂ) ∈ U) (he : ∀ r : ℝ, 0 < r → F (-(r : ℂ)^2) = G (-(r : ℂ)^2)) : EqOn F G U := equal_time_scalar_continuation hf hg hc h he
end Coelestis.QuantumFieldTheory
