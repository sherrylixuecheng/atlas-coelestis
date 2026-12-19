import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Mass-dependent Callan–Symanzik transport (QF-13 supplement)

The trajectory follows logarithmic scale, coupling and a running mass.
Multiplicative field renormalization gives the usual anomalous-dimension
term. The chain rule supplies the mass derivative with coefficient
(m gamma_m) when (gamma_m) is defined as the logarithmic derivative
of the mass. Along a global trajectory the equation is equivalent to
invariance of the weighted bare correlator. The one-loop beta function and
operator mixing remain separate.
-/

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Callan–Symanzik transport is equivalent to vanishing derivative of
the multiplicatively renormalized bare quantity at the reference scale. -/
theorem massive_callan_symanzik_deriv_iff (n : ℕ) (t β κ γ : ℝ)
    (g m z : ℝ → ℝ) (G : ℝ × ℝ × ℝ → ℝ) (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hg : HasDerivAt g β t) (hm : HasDerivAt m (m t * κ) t)
    (hz : HasDerivAt z γ t) (hG : HasFDerivAt G D (t, g t, m t)) :
    HasDerivAt (fun s => Real.exp ((n : ℝ) * z s) * G (s, g s, m s)) 0 t ↔
      D (1, 0, 0) + β * D (0, 1, 0) + m t * κ * D (0, 0, 1) +
        (n : ℝ) * γ * G (t, g t, m t) = 0 := by
  sorry

/-- A solution of the massive transport equation has a conserved bare
correlator along its scale trajectory. -/
theorem massive_callan_symanzik_fixed_bare (n : ℕ)
    (g m z β κ γ : ℝ → ℝ) (G : ℝ × ℝ × ℝ → ℝ)
    (D : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hg : ∀ t, HasDerivAt g (β t) t)
    (hm : ∀ t, HasDerivAt m (m t * κ t) t)
    (hz : ∀ t, HasDerivAt z (γ t) t)
    (hG : ∀ t, HasFDerivAt G (D t) (t, g t, m t))
    (hEquation : ∀ t, D t (1, 0, 0) + β t * D t (0, 1, 0) +
      m t * κ t * D t (0, 0, 1) + (n : ℝ) * γ t * G (t, g t, m t) = 0) :
    ∀ s t, Real.exp ((n : ℝ) * z s) * G (s, g s, m s) =
      Real.exp ((n : ℝ) * z t) * G (t, g t, m t) := by
  sorry

end Coelestis.QuantumFieldTheory
