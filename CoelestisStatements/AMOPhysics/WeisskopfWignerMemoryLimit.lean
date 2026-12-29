import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic

/-!
# AM-07 · Local limit of a causal memory term

For an integrable complex kernel K on positive lags, consider the compressed kernel
λ K(λs), where λ tends to infinity. At fixed t > 0 the convolution on (0,t] with
a bounded continuous amplitude c tends to the kernel mass times c(t). This limit
acts on a fixed amplitude. It does not give convergence of solutions of a family of
Volterra equations or derive K from a continuum of modes. At t = 0 the integral
vanishes for every λ, so a nonzero local term there requires a separate argument.

Rescale the lag, extend by zero outside the causal window and apply dominated
convergence with majorant M ‖K‖. Writer GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace Coelestis.AMOPhysics

/-- Compression of a causal integrable memory kernel at a fixed positive time. -/
theorem weisskopfWigner_memory_limit (K c : ℝ → ℂ) (t M : ℝ)
    (ht : 0 < t) (hK : IntegrableOn K (Ioi 0)) (hc : Continuous c)
    (hBound : ∀ x, ‖c x‖ ≤ M) :
    Tendsto (fun l : ℝ => ∫ s in Ioc (0 : ℝ) t, l • K (l * s) * c (t - s))
      atTop (𝓝 ((∫ u in Ioi (0 : ℝ), K u) * c t)) := by
  sorry
