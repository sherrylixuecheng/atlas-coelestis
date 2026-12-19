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
  have ht : HasDerivAt (fun s => (s, g s, m s)) (1, β, m t * κ) t :=
    (hasDerivAt_id t).prodMk (hg.prodMk hm)
  have hSplit : ((1, β, m t * κ) : ℝ × ℝ × ℝ) =
      (1, 0, 0) + β • (0, 1, 0) + (m t * κ) • (0, 0, 1) := by
    simp
  have hWeighted := ((hz.const_mul (n : ℝ)).exp).mul (hG.comp_hasDerivAt t ht)
  have hFormula : HasDerivAt (fun s => Real.exp ((n : ℝ) * z s) * G (s, g s, m s))
      (Real.exp ((n : ℝ) * z t) *
        (D (1, 0, 0) + β * D (0, 1, 0) + m t * κ * D (0, 0, 1) +
          (n : ℝ) * γ * G (t, g t, m t))) t := by
    apply hWeighted.congr_deriv
    rw [hSplit, map_add, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, Function.comp_apply]
    ring
  constructor
  · intro h
    exact (mul_eq_zero.mp (hFormula.unique h)).resolve_left (Real.exp_ne_zero _)
  · intro h
    simpa only [h, mul_zero] using hFormula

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
  have h (t : ℝ) := (massive_callan_symanzik_deriv_iff n t (β t) (κ t) (γ t)
    g m z G (D t) (hg t) (hm t) (hz t) (hG t)).mpr (hEquation t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv)
end Coelestis.QuantumFieldTheory
