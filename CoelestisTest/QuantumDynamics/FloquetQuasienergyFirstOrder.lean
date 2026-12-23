import Coelestis.QuantumDynamics.FloquetQuasienergyFirstOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
QD-40 · Tests for `Coelestis.QuantumDynamics.FloquetQuasienergyFirstOrder`.

Witness: on `E = ℂ` with period `T = 2`, take `H(t) = 1`, `V(t) = 2` (as scalar operators),
the constant mode `u g t = 1` and quasienergy `ε g = 1 + 2 g`. Every hypothesis holds for all
couplings. This is a scalar (one-level) system with time-independent operators: it checks that
the hypotheses are jointly satisfiable and that the formula carries the `T⁻¹` normalization
(the time integral is `4`, the derivative is `2`), not a nontrivially driven Floquet system.
-/

open Coelestis.QuantumDynamics

/-- Known answer: the one-period time average of `⟨1, V 1⟩` for `V = 2` and `T = 2` is `2`. -/
private theorem floquet_scalar_time_average :
    (2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..2,
      inner ℂ (1 : ℂ) (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (1 : ℂ))).re = 2 := by
  have h : inner ℂ (1 : ℂ) (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (1 : ℂ)) = 2 := by
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_one]
    norm_num
  rw [h, intervalIntegral.integral_const, sub_zero]
  norm_num [Complex.real_smul]

/-- Non-vacuity: all hypotheses hold for the scalar witness, and the theorem returns the
exact derivative `2` of `ε g = 1 + 2 g`. -/
private theorem floquet_scalar_witness : HasDerivAt (fun g : ℝ => 1 + 2 * g) 2 0 := by
  have h := floquet_quasienergy_hasDerivAt (E := ℂ) (T := 2) two_pos
    (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    continuous_const (fun _ => by intro x y; simp) (fun g => 1 + 2 * g) (fun _ _ => (1 : ℂ))
    (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℂ))
    (Filter.Eventually.of_forall fun g =>
      ⟨fun t => (hasDerivAt_const t (1 : ℂ)).congr_deriv (by
        simp only [ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
        push_cast
        ring), rfl⟩)
    (fun _ => norm_one)
  convert h using 1
  exact floquet_scalar_time_average.symm

/-! Driven scalar witness: `H(t) = 1`, `V(t) = 1 + cos(π t)` (time-dependent), period `T = 2`.
The Floquet mode `u_g(t) = exp(-i g sin(π t)/π)` is periodic and has quasienergy
`ε(g) = 1 + g`; the theorem must return the time average of `V`, which is `1` (the
oscillating part `cos(π t)` averages to zero). -/

private noncomputable def drivenV (t : ℝ) : ℂ →L[ℂ] ℂ :=
  ((1 + Real.cos (Real.pi * t) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

private noncomputable def drivenMode (g t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (g : ℂ) * ((Real.sin (Real.pi * t) / Real.pi : ℝ) : ℂ)))

private theorem drivenMode_deriv (g t : ℝ) :
    HasDerivAt (drivenMode g)
      (-(Complex.I • (ContinuousLinearMap.id ℂ ℂ (drivenMode g t) +
        (g : ℂ) • drivenV t (drivenMode g t) - ((1 + g : ℝ) : ℂ) • drivenMode g t))) t := by
  have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t) / Real.pi)
      (Real.cos (Real.pi * t) * (Real.pi * 1) / Real.pi) t :=
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).div_const
      Real.pi
  have hc := ((hs.ofReal_comp).const_mul (Complex.I * (g : ℂ))).neg.cexp
  refine hc.congr_deriv ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [drivenV, drivenMode, Pi.neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- Known answer: the one-period average of `⟨1, V(t) 1⟩` with `V(t) = 1 + cos(π t)` is `1`. -/
private theorem driven_time_average :
    (2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..2,
      inner ℂ (drivenMode 0 t) (drivenV t (drivenMode 0 t))).re = 1 := by
  have hpt : ∀ t : ℝ, inner ℂ (drivenMode 0 t) (drivenV t (drivenMode 0 t)) =
      ((1 + Real.cos (Real.pi * t) : ℝ) : ℂ) := by
    intro t
    simp [drivenMode, drivenV]
  simp_rw [hpt]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (Real.pi * t)).intervalIntegrable 0 2),
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) Real.pi_ne_zero, integral_cos]
  have h2 : Real.sin (Real.pi * 2) = 0 := by rw [mul_comm]; exact Real.sin_two_pi
  simp [h2]

/-- The theorem applied to the driven witness: `ε'(0) = 1`, the average of `V`. -/
private theorem floquet_driven_witness : HasDerivAt (fun g : ℝ => 1 + g) 1 0 := by
  have h := floquet_quasienergy_hasDerivAt (E := ℂ) (T := 2) two_pos
    (fun _ => ContinuousLinearMap.id ℂ ℂ) drivenV (by unfold drivenV; fun_prop)
    (fun _ => by intro x y; simp) (fun g => 1 + g) drivenMode
    (by unfold drivenMode; fun_prop)
    (Filter.Eventually.of_forall fun g =>
      ⟨fun t => drivenMode_deriv g t, by
        have h2 : Real.sin (Real.pi * 2) = 0 := by rw [mul_comm]; exact Real.sin_two_pi
        simp [drivenMode, h2]⟩)
    (fun t => by simp [drivenMode])
  convert h using 1
  exact driven_time_average.symm
