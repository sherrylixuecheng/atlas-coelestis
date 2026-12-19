import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# QF-60 · Smooth local U(1) covariance of the matter covariant derivative

Along a real coordinate, let Dψ = ψ′ + iq Aψ. For a differentiable real
gauge parameter χ, transform ψ to exp(−iqχ)ψ and A to A+χ′. The
differentiated phase cancels the added inhomogeneous term, leaving the
same phase multiplying Dψ. This concerns the matter term at a point and
does not assume a formal jet or a spacetime integral.
-/

namespace Coelestis.QuantumFieldTheory

/-- The derivative of the gauge-transformed matter field has the U(1) covariant shift. -/
theorem qed_smooth_matter_covariance (q A : ℝ) (χ : ℝ → ℝ) (ψ : ℝ → ℂ)
    {t χdot : ℝ} {ψdot : ℂ} (hχ : HasDerivAt χ χdot t) (hψ : HasDerivAt ψ ψdot t) :
    deriv (fun x => Complex.exp (-(Complex.I * q) * (χ x : ℂ)) * ψ x) t +
      Complex.I * q * (A + χdot : ℝ) *
        (Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * ψ t) =
      Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * (ψdot + Complex.I * q * A * ψ t) := by
  have hχC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hχ
  have hPhase := (hχC.const_mul (-(Complex.I * q))).cexp
  have hProd := hPhase.fun_mul hψ
  have hExpr :
      deriv (fun x => Complex.exp (-(Complex.I * q) * (χ x : ℂ)) * ψ x) t =
        Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * (-(Complex.I * q) * χdot) * ψ t +
          Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * ψdot := by
    simpa using hProd.deriv
  rw [hExpr]
  push_cast
  ring

end Coelestis.QuantumFieldTheory
