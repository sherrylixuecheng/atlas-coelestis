import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# DD-09 · Quasi-steady Fisher grain-boundary profile

At fixed observation time, the frozen lateral leakage approximation gives
`c'' = k² c` with positive inverse penetration length `k`. For example, in the
absence of segregation the coefficient is `k² = 2√D/(δ D_b √(πt))`.
Use a differentiable extension to the real line for the depth profile and
impose the physical conditions `c(0)=c₀` and `c → 0` at positive infinite
depth. Integrating factors diagonalize the constant-coefficient equation.
Decay eliminates the growing branch and the logarithm of the resulting
positive profile is affine in depth. The time-dependent coupled slab–bulk
diffusion equations and the accuracy of the leakage approximation are outside
this result.
-/
set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Filter
open scoped Topology

/-- The unique decaying classical profile with prescribed surface concentration has affine log. -/
theorem fisher_quasisteady_profile (k c₀ : ℝ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (c dc : ℝ → ℝ) (hfirst : ∀ x, HasDerivAt c (dc x) x)
    (hsecond : ∀ x, HasDerivAt dc (k ^ 2 * c x) x)
    (hsurface : c 0 = c₀) (hdecay : Tendsto c atTop (𝓝 0)) :
    ∀ x, c x = c₀ * Real.exp (-k * x) ∧ Real.log (c x) = Real.log c₀ - k * x := by
  sorry

end Coelestis.DefectsDiffusion
