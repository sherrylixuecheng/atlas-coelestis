import Coelestis.QuantumDynamics.MagnusAntipodalLength

/-! QD-11 · A half-circle in the complex plane attains the bound. -/

set_option autoImplicit false
open Set
open scoped InnerProductSpace ComplexConjugate

namespace Coelestis.QuantumDynamics

example : Real.pi ≤ ∫ t in (0 : ℝ)..Real.pi, (1 : ℝ) := by
  let q : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  let dq : ℝ → ℂ := fun t => Complex.I * q t
  have hUnit (t : ℝ) : ‖q t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hD (t : ℝ) : HasDerivAt q (dq t) t := by
    simpa [q, dq, mul_comm] using (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)
  have hTan (t : ℝ) : ⟪q t, dq t⟫_ℝ = 0 := by
    rw [Complex.inner]
    change (Complex.I * q t * conj (q t)).re = 0
    rw [mul_assoc, Complex.mul_conj', hUnit]
    simp
  have hCont : Continuous dq := by dsimp [dq, q]; fun_prop
  have hOpp : q Real.pi = -q 0 := by simp [q, Complex.exp_pi_mul_I]
  have h := magnus_antipodal_path_length q dq Real.pi Real.pi_pos.le
    (fun t _ => hD t) (fun t _ => hUnit t) (fun t _ => hTan t) hCont.continuousOn hOpp
  simpa [dq, norm_mul, hUnit] using h

end Coelestis.QuantumDynamics
