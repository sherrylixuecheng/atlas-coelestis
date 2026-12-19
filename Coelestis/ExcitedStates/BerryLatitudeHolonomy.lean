import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# ES-12 · Berry holonomy from a normalized two-level loop

For fixed amplitudes c and s with c²+s²=1, take the loop
ψ(t)=(c,s exp(it)) for t from 0 to 2π. The connection is
−Im(⟨ψ,ψ′⟩) in the given gauge. Differentiation makes the connection
constant, so the phase integral is −2πs² and the resulting U(1) factor
is exp(−2πis²). This computes the geometry of a prescribed state loop.
-/

namespace Coelestis.ExcitedStates

open MeasureTheory
open scoped ComplexConjugate

/-- Varying component of the closed latitude loop. -/
noncomputable def berryLatitudeComponent (s t : ℝ) : ℂ :=
  (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- The Berry connection in the gauge with constant first component. -/
noncomputable def berryLatitudeConnection (s t : ℝ) : ℝ :=
  -((star (berryLatitudeComponent s t)) * deriv (berryLatitudeComponent s) t).im

/-- The prescribed loop is normalized, closes after one turn and has the stated holonomy. -/
theorem berry_latitude_holonomy {c s : ℝ} (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∀ t : ℝ, Complex.normSq (c : ℂ) + Complex.normSq (berryLatitudeComponent s t) = 1) ∧
    berryLatitudeComponent s (2 * Real.pi) = berryLatitudeComponent s 0 ∧
    Complex.exp (((∫ t in 0..(2 * Real.pi), berryLatitudeConnection s t) : ℝ) * Complex.I) =
      Complex.exp (((-(2 * Real.pi * s ^ 2) : ℝ) : ℂ) * Complex.I) := by
  have hNorm (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hDeriv (t : ℝ) : HasDerivAt (berryLatitudeComponent s)
      (berryLatitudeComponent s t * Complex.I) t := by
    change HasDerivAt (fun x : ℝ => (s : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
      (berryLatitudeComponent s t * Complex.I) t
    simpa [berryLatitudeComponent, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.const_mul (s : ℂ))
  have hSq (t : ℝ) : Complex.normSq (berryLatitudeComponent s t) = s ^ 2 := by
    rw [berryLatitudeComponent, Complex.normSq_mul, ← Complex.sq_norm (Complex.exp _), hNorm]
    simp [pow_two]
  have hConnection : berryLatitudeConnection s = fun _ => -s ^ 2 := by
    funext t
    unfold berryLatitudeConnection
    rw [(hDeriv t).deriv, ← mul_assoc]
    change -(conj (berryLatitudeComponent s t) * berryLatitudeComponent s t * Complex.I).im = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm, hSq]
    simp [Complex.mul_im, pow_two, Complex.mul_re]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simpa [hSq, pow_two] using hUnit
  · simp [berryLatitudeComponent]
  · rw [hConnection, intervalIntegral.integral_const]
    simp [smul_eq_mul]

end Coelestis.ExcitedStates
