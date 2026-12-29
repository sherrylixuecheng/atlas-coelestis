import Coelestis.Spectroscopy.QuantumDipoleKMSDyson

/-!
# SP-13 · Time-domain KMS condition and the first-order Dyson term (tests)

Two-level witness: `H = diag(0, ω₀)` (so `U = 1`, `E = (0, ω₀)` diagonalizes it) with the
transition dipole `μ = σₓ` for KMS, and with the identity dipole `μ = 1` for the Dyson estimate.
For `μ = 1` the driven Schrödinger equation is solved explicitly by the diagonal propagator
`U(t)_aa = exp(-i(t E_a + Φ(t)))`, `Φ(t) = ∫₀ᵗ F e^{-iωs} ds`, so the hypotheses of `interactionPropagator_hasDerivAt`, `dysonRemainder_le`, `dysonRemainder_le_sq`
hold together for every drive amplitude `F`, frequency `ω` and time `T ≥ 0`.
Known answers: `C(-iβ) = Σ_a p_a = 1` for `σₓ` (KMS at `z = 0`), and the driven Hamiltonian of the
witness is `diag(E_a + F e^{-iωt})`.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.Spectroscopy.QuantumDipoleKMSDysonTest

open Coelestis.Spectroscopy

/-- Two-level energies `0` and `ω₀`. -/
noncomputable def twoLevelE (ω₀ : ℝ) : Fin 2 → ℝ := ![0, ω₀]

/-- Two-level Hamiltonian, diagonal in the computational basis. -/
noncomputable def twoLevelH (ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun a => ((twoLevelE ω₀ a : ℝ) : ℂ)

/-- Transition dipole `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma twoLevelH_diag (ω₀ : ℝ) :
    twoLevelH ω₀ = 1 * Matrix.diagonal (fun a => ((twoLevelE ω₀ a : ℝ) : ℂ)) * 1ᴴ := by
  simp [twoLevelH]

lemma twoLevelH_hermitian (ω₀ : ℝ) : (twoLevelH ω₀).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH, twoLevelE]

lemma sigmaX_hermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

/-! ## KMS (SP-13.21) -/

example (β ω₀ : ℝ) (z : ℂ) :
    thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX (z - β * Complex.I) =
      thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX (-z) :=
  thermalDipoleCorrelationComplex_kms β _ _ z

example (β ω₀ t : ℝ) :
    thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX (t - β * Complex.I) =
      thermalDipoleCorrelation β (twoLevelH ω₀) sigmaX (-t) :=
  thermalDipoleCorrelation_kms β _ _ t

example (β ω₀ : ℝ) : Differentiable ℂ (thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX) :=
  (thermalDipoleCorrelationComplex_entire β _ _).1

example (β ω₀ : ℝ) (z : ℂ) :
    thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX z =
      ∑ a, ∑ b, ((boltzmannWeight β (twoLevelE ω₀) a *
          ‖(((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sigmaX * 1 : Matrix (Fin 2) (Fin 2) ℂ)) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(z * ((twoLevelE ω₀ b - twoLevelE ω₀ a : ℝ) : ℂ) * Complex.I)) :=
  thermalDipoleCorrelationComplex_eq_sum β _ sigmaX 1 (one_mem _) _ (twoLevelH_diag ω₀)
    sigmaX_hermitian z

lemma boltzmann_sum (β ω₀ : ℝ) :
    boltzmannWeight β (twoLevelE ω₀) 0 + boltzmannWeight β (twoLevelE ω₀) 1 = 1 := by
  unfold boltzmannWeight
  rw [← add_div, Fin.sum_univ_two, div_self (by positivity)]

/-- Known answer: `C(-iβ) = C(0) = Tr ρ σₓ² = 1` for the two-level witness. -/
lemma kms_known_answer (β ω₀ : ℝ) :
    thermalDipoleCorrelationComplex β (twoLevelH ω₀) sigmaX (0 - β * Complex.I) = 1 := by
  rw [thermalDipoleCorrelationComplex_kms, neg_zero,
    thermalDipoleCorrelationComplex_eq_sum β _ sigmaX 1 (one_mem _) _ (twoLevelH_diag ω₀)
      sigmaX_hermitian 0]
  simp [Fin.sum_univ_two, sigmaX]
  exact_mod_cast boltzmann_sum β ω₀

/-! ## Dyson (`interactionPropagator_hasDerivAt`, `dysonRemainder_le`, `dysonRemainder_le_sq`) -/

/-- Phase `Φ(t) = ∫₀ᵗ F e^{-iωs} ds` of the scalar drive. -/
noncomputable def drivePhase (F : ℂ) (ω t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, F * Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ)))

/-- Exact propagator of the two-level witness with `μ = 1`. -/
noncomputable def witnessU (ω₀ : ℝ) (F : ℂ) (ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun a =>
    Complex.exp (-(Complex.I * ((t : ℂ) * (twoLevelE ω₀ a : ℂ) + drivePhase F ω t)))

lemma drivePhase_hasDerivAt (F : ℂ) (ω t : ℝ) :
    HasDerivAt (drivePhase F ω) (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))) t :=
  ((by fun_prop : Continuous fun s : ℝ =>
      F * Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ)))).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Known answer: the driven Hamiltonian of the witness is `diag(E_a + F e^{-iωt})`. -/
lemma rwa_witness (ω₀ : ℝ) (F : ℂ) (ω t : ℝ) :
    rwaDrivenHamiltonian (twoLevelH ω₀) 1 F ω t = Matrix.diagonal fun a =>
      (twoLevelE ω₀ a : ℂ) + F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))) := by
  ext a b
  by_cases h : a = b
  · subst h; simp [rwaDrivenHamiltonian, twoLevelH]
  · simp [rwaDrivenHamiltonian, twoLevelH, h, Matrix.one_apply_ne h]

lemma witnessU_zero (ω₀ : ℝ) (F : ℂ) (ω : ℝ) : witnessU ω₀ F ω 0 = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [witnessU, drivePhase]
  · simp [witnessU, h, Matrix.one_apply_ne h]

lemma witnessU_ode (ω₀ : ℝ) (F : ℂ) (ω t : ℝ) :
    HasDerivAt (witnessU ω₀ F ω)
      ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) 1 F ω t * witnessU ω₀ F ω t)) t := by
  rw [rwa_witness]
  unfold witnessU
  rw [Matrix.diagonal_mul_diagonal]
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    have hin : HasDerivAt
        (fun s : ℝ => -(Complex.I * ((s : ℂ) * (twoLevelE ω₀ i : ℂ) + drivePhase F ω s)))
        (-(Complex.I * ((1 : ℂ) * (twoLevelE ω₀ i : ℂ) +
          F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa using HasDerivAt.ofReal_comp (hasDerivAt_id t)
      exact HasDerivAt.neg (HasDerivAt.const_mul Complex.I
        (HasDerivAt.add (HasDerivAt.mul_const h1 _) (drivePhase_hasDerivAt F ω t)))
    convert HasDerivAt.cexp hin using 1
    ring
  · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, smul_zero]
    exact hasDerivAt_const _ _

example (ω₀ : ℝ) (F : ℂ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • twoLevelH ω₀) *
        witnessU ω₀ F ω s)
      (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
        heisenbergDipole (twoLevelH ω₀) 1 t *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • twoLevelH ω₀) * witnessU ω₀ F ω t)) t :=
  interactionPropagator_hasDerivAt _ _ F ω _ t (witnessU_ode ω₀ F ω t)

/-- Known answer: the operator norm of the identity on `ℂ²` is `1`. -/
lemma matrixOpNorm_one : matrixOpNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [matrixOpNorm, map_one]
  exact ContinuousLinearMap.norm_id

example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) (hT : 0 ≤ T) :
    matrixOpNorm (dysonRemainder (twoLevelH ω₀) 1 F ω (witnessU ω₀ F ω) T) ≤
      Real.exp (‖F‖ * T) - 1 - ‖F‖ * T := by
  have h := dysonRemainder_le (twoLevelH ω₀) 1 (twoLevelH_hermitian ω₀) F ω _
    (witnessU_zero ω₀ F ω) hT (fun t _ => witnessU_ode ω₀ F ω t)
  rwa [matrixOpNorm_one, mul_one] at h

example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) (hT : 0 ≤ T) :
    matrixOpNorm (dysonRemainder (twoLevelH ω₀) 1 F ω (witnessU ω₀ F ω) T) ≤
      (‖F‖ * T) ^ 2 / 2 * Real.exp (‖F‖ * T) := by
  have h := dysonRemainder_le_sq (twoLevelH ω₀) 1 (twoLevelH_hermitian ω₀) F ω _
    (witnessU_zero ω₀ F ω) hT (fun t _ => witnessU_ode ω₀ F ω t)
  rwa [matrixOpNorm_one, mul_one] at h

end Coelestis.Spectroscopy.QuantumDipoleKMSDysonTest
