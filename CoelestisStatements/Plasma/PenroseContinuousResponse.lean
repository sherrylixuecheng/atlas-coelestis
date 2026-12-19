import Mathlib

/-!
# PL-13 · Growing-axis response for an integrable continuous-profile quotient

On the imaginary phase-speed axis the real susceptibility has the
factor v²/(v²+s²) multiplying the equilibrium derivative quotient
g(v)=f₀′(v)/v. For integrable g, dominated convergence gives a continuous
response with zero-speed value ∫g and limit zero at large s. Thus a
positive wavenumber squared below ∫g is attained at some s>0.
For even equilibria the imaginary part cancels by parity; the formal
result here concerns the real susceptibility. General complex phase
speeds, necessity, and the full Penrose criterion remain separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Filter MeasureTheory Set
open scoped Topology

/-- Real velocity susceptibility at an imaginary phase speed. -/
noncomputable def penroseImaginaryResponse (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v : ℝ, g v * (v ^ 2 / (v ^ 2 + s ^ 2))

/-- Integral response is continuous, agrees with the threshold at zero, and decays. -/
theorem penrose_imaginary_response_limits (g : ℝ → ℝ) (hg : Integrable g) :
    Continuous (penroseImaginaryResponse g) ∧
      penroseImaginaryResponse g 0 = (∫ v, g v) ∧
      Tendsto (penroseImaginaryResponse g) atTop (𝓝 0) := by
  sorry

/-- Any strictly positive wavenumber below the threshold has a growing-axis susceptibility root. -/
theorem penrose_continuous_imaginary_root (g : ℝ → ℝ) (hg : Integrable g)
    (k : ℝ) (hk : 0 < k) (hTh : k ^ 2 < ∫ v, g v) :
    ∃ s : ℝ, 0 < s ∧ penroseImaginaryResponse g s = k ^ 2 := by
  sorry

end Coelestis.Plasma
