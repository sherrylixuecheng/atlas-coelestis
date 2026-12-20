import CoelestisStatements.QuantumFieldTheory.SpacelikeAnalyticContinuation
import Mathlib
set_option autoImplicit false
open Set
namespace Coelestis.QuantumFieldTheory
theorem qf08_spacelike_parent {U : Set ℂ} {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U) (hc : IsPreconnected U) (h : (-1 : ℂ) ∈ U) (he : ∀ r : ℝ, 0 < r → F (-(r : ℂ)^2) = G (-(r : ℂ)^2)) : EqOn F G U := by
  exact equal_time_scalar_continuation hf hg hc h he
end Coelestis.QuantumFieldTheory
