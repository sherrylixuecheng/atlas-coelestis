import Coelestis.QuantumFieldTheory.QEDRadialPolarizationSubtraction

/-! QF-144 · The finite cutoff has a nonzero logarithmic and rational term, and the
massive cutoff limit applies at positive mass with equal or distinct momenta. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

example : qedRadialPolarization 1 1 = Real.log 2 - 1 / 2 := by
  rw [qed_radial_polarization_eval zero_lt_one zero_le_one]
  simp only [one_add_one_eq_two, Real.log_one, sub_zero]
  ring

/-- Known answer: at equal momenta the subtracted massive coefficient tends to zero. -/
example (Q : ℝ) :
    Tendsto (fun Λ : ℝ => (1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        (qedRadialPolarization (1 ^ 2 + x * (1 - x) * Q ^ 2) Λ -
          qedRadialPolarization (1 ^ 2 + x * (1 - x) * Q ^ 2) Λ)) atTop (𝓝 0) := by
  have h := qed_massive_polarization_cutoff_limit zero_lt_one Q Q
  have hZero : ∀ x : ℝ, x * (1 - x) *
      Real.log ((1 ^ 2 + x * (1 - x) * Q ^ 2) / (1 ^ 2 + x * (1 - x) * Q ^ 2)) = 0 := by
    intro x
    rcases eq_or_ne ((1 : ℝ) ^ 2 + x * (1 - x) * Q ^ 2) 0 with hD | hD
    · rw [hD]
      simp
    · rw [div_self hD, Real.log_one, mul_zero]
  simp only [hZero, intervalIntegral.integral_zero, mul_zero] at h
  exact h

-- ==== appended: R-QF144 (Claude Opus 5.5 medium, 2026-12-25) ====

open Coelestis.ParticlePhysics

/-- A spatial momentum with both off-diagonal projections equal to one. -/
private noncomputable def qf144TestMomentum : Lorentz.Vector :=
  Lorentz.Vector.basis (Sum.inr 0) + Lorentz.Vector.basis (Sum.inr 1)

private theorem qf144TestMomentum_offDiagonal :
    qf144TestMomentum (Sum.inr 0) * qf144TestMomentum (Sum.inr 1) = 1 := by
  simp [qf144TestMomentum, Lorentz.Vector.basis_apply]

/-- Witness: a positive mass and two distinct spatial indices with nonzero momentum
projections satisfy the hypotheses of the massive off-diagonal results together. -/
example : ∃ (m : ℝ) (q : Lorentz.Vector), (0 : Fin 3) ≠ 1 ∧ 0 < m ∧
    q (Sum.inr 0) * q (Sum.inr 1) ≠ 0 :=
  ⟨1, qf144TestMomentum, by decide, one_pos, by rw [qf144TestMomentum_offDiagonal]; norm_num⟩

/-- Known answer: at zero loop and external momentum with both currents along the time
axis, the massive even numerator is the mass term `4 m² ⟪e₀, e₀⟫ = 4 m²`. -/
example (x m : ℝ) :
    (qedMassiveShiftedPolarizationTrace (partonSlash 0) (partonSlash 0)
        (partonSlash (Lorentz.Vector.basis (Sum.inl 0)))
        (partonSlash (Lorentz.Vector.basis (Sum.inl 0))) x m +
      qedMassiveShiftedPolarizationTrace (-partonSlash 0) (partonSlash 0)
        (partonSlash (Lorentz.Vector.basis (Sum.inl 0)))
        (partonSlash (Lorentz.Vector.basis (Sum.inl 0))) x m) / 2 = 4 * (m : ℂ) ^ 2 := by
  rw [qed_massive_polarization_dirac_trace]
  simp [Lorentz.Vector.minkowskiProduct_basis_left, Lorentz.Vector.basis_apply]

/-- Known answer: at unit denominator and unit squared cutoff the off-diagonal massive
coefficient is `x(1-x)(log 2 - 1/2)/(2π²)`. -/
example (x m : ℝ) :
    qedMassiveEuclideanOffDiagonalScalar 0 1 qf144TestMomentum x m 1 1 =
      (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * (Real.log 2 - 1 / 2)) := by
  rw [qed_massive_euclidean_offDiagonal_scalar (by decide) qf144TestMomentum
    (by rw [qf144TestMomentum_offDiagonal]; norm_num) x m one_pos zero_le_one,
    qed_radial_polarization_eval one_pos zero_le_one]
  have hEval : Real.log (1 + 1) - Real.log 1 + 1 / (1 + 1) - 1 = Real.log 2 - 1 / 2 := by
    norm_num
    ring
  rw [hEval]

end Coelestis.QuantumFieldTheory
