import Coelestis.QuantumInformation.PhaseKickbackExact

/-!
# Tests for phase kickback and exact dyadic phase-estimation readout (QI-141, extension of QI-140)

Non-vacuity: the scalar matrix `U = −1` on a one-dimensional system has eigenvector `v = 1` with
eigenvalue `−1 = e^{2πi·1/2}`, so `t = 1`, `k = 1` satisfies every hypothesis (`hk`, `hEig`,
`hv`, and `hKick` with `ψ = phaseColumn 2 1`). Known answers: `e^{2πi·1/2} = −1`, the Fourier
column entry `phaseColumn 2 1 1 = −1/√2`, `U¹ v = −v` read off from the kickback identity, and
the readout of phase `1/2` on one counting qubit is `1` with probability `1`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation QuantumInfo
open scoped Matrix

/-- Known answer: `e^{2πi·1/2} = −1`. -/
private lemma phase_half :
    Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1) = -1 := by
  have h : (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1 : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma hk11 : (1 : ℕ) < 2 ^ 1 := by norm_num

/-- The eigen-equation for `U = −1`, `v = 1` with eigenvalue `e^{2πi·1/2}`. -/
private lemma eig_neg_one :
    (-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ (fun _ => (1 : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1)
          • (fun _ => (1 : ℂ)) := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, phase_half, neg_one_smul]

/-- Known answer: the Fourier column entry `phaseColumn 2 1 1 = −1/√2`. -/
example : phaseColumn (2 ^ 1) ⟨1, hk11⟩ ⟨1, hk11⟩
    = (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ)⁻¹ * (-1) := by
  rw [phaseColumn_apply]
  congr 1
  show qftω (2 ^ 1) ^ 1 = -1
  rw [← exp_phase_eq_qftω_pow 1 1, phase_half]

/-- Known answer through the kickback identity: `√2 · phaseColumn 2 1 1 = −1`, matching
`U¹ v = −v`. -/
example : ((Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ) * phaseColumn (2 ^ 1) ⟨1, hk11⟩ ⟨1, hk11⟩)
      • (fun _ : Fin 1 => (1 : ℂ))
    = (-1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 1 *ᵥ (fun _ => (1 : ℂ)) :=
  (kickback_eq_phaseColumn hk11 eig_neg_one ⟨1, hk11⟩).symm

/-- Non-vacuity witness for `kickback_register_readout`: all hypotheses hold together for
`U = −1`, `v = 1`, `t = k = 1`, `ψ = phaseColumn 2 1`; the readout is `1` with certainty. -/
example : prob (applyQFTinv (2 ^ 1) (phaseColumn (2 ^ 1) ⟨1, hk11⟩)) ⟨1, hk11⟩ = 1 :=
  (kickback_register_readout hk11 eig_neg_one
    (fun h => one_ne_zero (congrFun h 0)) (phaseColumn (2 ^ 1) ⟨1, hk11⟩)
    (kickback_eq_phaseColumn hk11 eig_neg_one)).2

/-- Known answer: phase `1/2` on one counting qubit is read as `1` with probability `1`. -/
example : prob (applyQFTinv (2 ^ 1) (phaseStateR (2 ^ 1) (((1 : ℕ) : ℝ) / 2 ^ 1))) ⟨1, hk11⟩
    = 1 :=
  phase_estimation_exact_dyadic hk11

end Coelestis.QuantumInformation.Test
