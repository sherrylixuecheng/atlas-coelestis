import Mathlib

/-!
# QF-08 · Continuation of the scalar two-point function

Given a common connected domain of holomorphy in the invariant z = t²−r²
containing −1, equality at equal times for all positive radii forces the
same analytic representative and the same limits from a common side.
This assumes scalar invariant dependence and analyticity, without deriving
the Wightman tube theorem, distributional boundary values or freeness.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

/-- Accumulation along the negative real ray suffices. -/
theorem equal_time_scalar_continuation {U : Set ℂ} {F G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U)
    (hc : IsPreconnected U) (h : (-1 : ℂ) ∈ U)
    (he : ∀ r : ℝ, 0 < r → F (-(r : ℂ)^2) = G (-(r : ℂ)^2)) :
    EqOn F G U := by
  sorry

/-- Take a common approach inside the domain. -/
theorem scalar_continuation_boundary {U : Set ℂ} {F G : ℂ → ℂ}
    (he : EqOn F G U) {z : ℕ → ℂ} (hz : ∀ᶠ n in atTop, z n ∈ U)
    {a b : ℂ} (ha : Tendsto (fun n => F (z n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => G (z n)) atTop (𝓝 b)) : a = b := by
  sorry

end Coelestis.QuantumFieldTheory
