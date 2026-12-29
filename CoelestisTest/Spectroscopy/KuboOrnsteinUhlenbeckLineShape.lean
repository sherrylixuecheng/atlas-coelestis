import Coelestis.Spectroscopy.KuboOrnsteinUhlenbeckLineShape

/-!
# SP-13 · Tests for the Ornstein–Uhlenbeck Kubo line shape

Known answers: the process at time zero is `Δ` times Brownian motion at time one; its
variance at every time is `Δ²`, so for `Δ = 1` it is not the zero process; the dipole
correlation at equal times is one. Witness: the integrated demodulated dipole solves the
first-order amplitude equation with zero initial amplitude, so the hypotheses of the
weak-drive theorem hold together for a nondegenerate process.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform NNReal

/-- Known answer: at time zero the process is `Δ B(1)`. -/
example (Δ τ : ℝ) (ω : ℝ≥0 → ℝ) : kuboOUProcess Δ τ ω 0 = Δ * brownian 1 ω := by
  simp [kuboOUProcess]

/-- Known answer: the variance at every time is `Δ²`; for `Δ = 1` it is one. -/
example (u : ℝ) :
    (∫ ω, kuboOUProcess 1 1 ω u * kuboOUProcess 1 1 ω u ∂gaussianLimit) = 1 := by
  rw [(kubo_ou_process_hypotheses 1 one_pos).2.2.2.2 u u]
  simp

/-- Known answer: the dipole correlation at equal times is one. -/
example (ω₀ t : ℝ) :
    (∫ ω, kuboPhaseDipole (kuboOUProcess 1 1) ω₀ ω t *
        conj (kuboPhaseDipole (kuboOUProcess 1 1) ω₀ ω t) ∂gaussianLimit) = 1 := by
  rw [kubo_ou_dipole_correlation ω₀ 1 one_pos t t, sub_self]
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

private lemma ou_demodulated_continuous (ω₀ ν : ℝ) (ω : ℝ≥0 → ℝ) :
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

/-- Witness: with `Δ = τ = 1`, the integrated demodulated dipole satisfies the amplitude
equation and initial condition, so the weak-drive theorem applies to it. -/
example (ω₀ ν : ℝ) (g : ℂ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖g * ∫ t in (0 : ℝ)..((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t‖ ^ 2) : ℂ)
          ∂gaussianLimit))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboCovarianceKernel ω₀ 1 1) ν)) :=
  kubo_ou_weak_drive_absorption ω₀ ν 1 1 one_ne_zero one_pos
    (fun ω T => g * ∫ t in (0 : ℝ)..T,
      demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t) g
    (fun ω => by simp)
    (fun ω t => ((ou_demodulated_continuous ω₀ ν ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul g)

end CoelestisTest.Spectroscopy
