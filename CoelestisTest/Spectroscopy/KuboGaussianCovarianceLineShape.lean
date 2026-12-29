import Coelestis.Spectroscopy.KuboGaussianCovarianceLineShape
import Coelestis.Spectroscopy.KuboOrnsteinUhlenbeckLineShape

/-!
# SP-13 · Tests for Kubo's general Gaussian dephasing formula

Known answers: the phase exponent vanishes at zero lag and equals `L²/2` for the constant
covariance `1`; the general kernel is `1` at zero lag; for the exponential covariance it
equals `kuboCovarianceKernel`. Witnesses: `C(r) = e^{-|r|}` meets the hypotheses of the
linear-growth theorem; the stationary Ornstein–Uhlenbeck process (`Δ = τ = 1`) meets all
hypotheses of the general line-shape and weak-drive theorems, whose conclusions then agree
with the exponential-covariance results.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform NNReal

/-- Known answer: zero exponent at zero lag. -/
example (C : ℝ → ℝ) : kuboGaussianPhaseExponent C 0 = 0 := by
  simp [kuboGaussianPhaseExponent]

/-- Known answer: constant covariance `1` (static Gaussian disorder) gives `L²/2`. -/
example (L : ℝ) : kuboGaussianPhaseExponent (fun _ => 1) L = L ^ 2 / 2 := by
  simp only [kuboGaussianPhaseExponent, mul_one]
  have hRefl : (∫ r in (0 : ℝ)..L, (L - r)) = ∫ r in (0 : ℝ)..L, r := by
    simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) L (a := 0) (b := L)
  rw [hRefl, integral_id]
  ring

/-- Known answer: the general kernel is `1` at zero lag. -/
example (ω₀ : ℝ) (C : ℝ → ℝ) : kuboGaussianCovarianceKernel ω₀ C 0 = 1 := by
  simp [kuboGaussianCovarianceKernel, kuboGaussianPhaseExponent]

/-- Known answer: the general Kubo exponent for `Δ² e^{-|r|/τ}` at `Δ = τ = 1`. -/
example (L : ℝ) (hL : 0 ≤ L) :
    kuboGaussianPhaseExponent (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) L =
      Real.exp (-L) + L - 1 := by
  rw [kuboGaussianPhaseExponent_exponential 1 one_pos hL]
  simp

/-- Witness: `C(r) = e^{-|r|}` satisfies the finite-correlation-time hypotheses, so the
linear-growth theorem is not vacuous. -/
example : ∃ γ b : ℝ, 0 < γ ∧ ∀ L, 0 ≤ L → γ * L - b ≤
    kuboGaussianPhaseExponent (fun r => Real.exp (-|r|)) L := by
  have hEq : EqOn (fun r : ℝ => Real.exp (-r)) (fun r => Real.exp (-|r|)) (Ioi 0) :=
    fun r hr => by simp [abs_of_pos (mem_Ioi.mp hr)]
  have hInt : IntegrableOn (fun r : ℝ => Real.exp (-|r|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun hEq measurableSet_Ioi
  have hMom : IntegrableOn (fun r : ℝ => r * Real.exp (-|r|)) (Ioi 0) := by
    refine (Real.GammaIntegral_convergent (s := 2) two_pos).congr_fun (fun r hr => ?_)
      measurableSet_Ioi
    have hr' : 0 < r := hr
    simp only [abs_of_pos hr']
    norm_num [Real.rpow_one]
    ring
  have hPos : 0 < ∫ r in Ioi (0 : ℝ), Real.exp (-|r|) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hEq, integral_exp_neg_Ioi_zero]
    exact one_pos
  exact kubo_gaussian_phase_exponent_linear_growth _ (by fun_prop) hInt hMom hPos

private lemma ou_demodulated_continuous' (ω₀ ν : ℝ) (ω : ℝ≥0 → ℝ) :
    Continuous (demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω) := by
  have hX := (kubo_ou_process_hypotheses 1 one_pos).2.1 ω
  have hPrim : Continuous (fun t => ∫ u in (0 : ℝ)..t, kuboOUProcess 1 1 ω u) :=
    intervalIntegral.continuous_primitive (fun a b => hX.intervalIntegrable a b) 0
  have hD : Continuous (kuboPhaseDipole (kuboOUProcess 1 1) ω₀ ω) := by
    unfold kuboPhaseDipole
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add hPrim)))
  unfold demodulatedDipole dipolePeriodogramPhase
  exact (by fun_prop : Continuous fun t : ℝ =>
    Complex.exp (↑(-2 * Real.pi * t * ν) * Complex.I)).mul hD

/-- Witness: the Ornstein–Uhlenbeck process with `Δ = τ = 1` satisfies every hypothesis of
the general line-shape theorem; the limit is the exponential-covariance Kubo spectrum. -/
example (ω₀ ν : ℝ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t‖ ^ 2) : ℂ)
          ∂gaussianLimit))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ 1 1) ν)) := by
  obtain ⟨hX, hCont, hMeas, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  have h := (kubo_gaussian_line_shape_and_spectrum gaussianLimit (kuboOUProcess 1 1) ω₀ ν
    (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) (by fun_prop)
    (γ := 1 ^ 2 * 1) (b := 1 ^ 2 * 1 ^ 2) (by norm_num)
    (kubo_exponential_phase_exponent_growth 1 one_pos) hX hCont hMeas hCenter hCov).1
  rwa [kuboGaussianCovarianceKernel_exponential ω₀ 1 one_pos] at h

/-- Witness: the weak-drive theorem applies to the Ornstein–Uhlenbeck process with the
integrated demodulated dipole as amplitude. -/
example (ω₀ ν : ℝ) (g : ℂ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖g * ∫ t in (0 : ℝ)..((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t‖ ^ 2) : ℂ)
          ∂gaussianLimit))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) *
        𝓕 (kuboGaussianCovarianceKernel ω₀ (fun r => 1 ^ 2 * Real.exp (-|r| / 1))) ν)) := by
  obtain ⟨hX, hCont, hMeas, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  exact kubo_gaussian_weak_drive_absorption gaussianLimit (kuboOUProcess 1 1) ω₀ ν
    (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) (by fun_prop)
    (γ := 1 ^ 2 * 1) (b := 1 ^ 2 * 1 ^ 2) (by norm_num)
    (kubo_exponential_phase_exponent_growth 1 one_pos) hX hCont hMeas hCenter hCov
    (fun ω T => g * ∫ t in (0 : ℝ)..T,
      demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t) g
    (fun ω => by simp)
    (fun ω t =>
      ((ou_demodulated_continuous' ω₀ ν ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul g)

end CoelestisTest.Spectroscopy
