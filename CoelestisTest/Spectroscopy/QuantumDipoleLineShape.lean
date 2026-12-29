import Coelestis.Spectroscopy.QuantumDipoleLineShape

/-!
# SP-13 · Quantum dipole line shape (tests)

Two-level witness: `H = diag(0, ω₀)` (so `U = 1`, `E = (0, ω₀)`) and the transition dipole
`μ = σₓ`. The hypotheses of SP-13.15–SP-13.20 hold together for it (all theorems are applied
below). Known answers: the ground-state Boltzmann weight is `1/(1 + e^{-βω₀})`; the absorption
line at `+ω₀` carries that weight and the emission line at `-ω₀` carries `e^{-βω₀}/(1 + e^{-βω₀})`.
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix

namespace Coelestis.Spectroscopy.QuantumDipoleTest

open Coelestis.Spectroscopy

/-- Two-level energies `0` and `ω₀`. -/
noncomputable def twoLevelE (ω₀ : ℝ) : Fin 2 → ℝ := ![0, ω₀]

/-- Two-level Hamiltonian, diagonal in the computational basis. -/
noncomputable def twoLevelH (ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun a => ((twoLevelE ω₀ a : ℝ) : ℂ)

/-- Transition dipole `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma one_mem_unitary : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  one_mem _

lemma twoLevelH_diag (ω₀ : ℝ) :
    twoLevelH ω₀ = 1 * Matrix.diagonal (fun a => ((twoLevelE ω₀ a : ℝ) : ℂ)) * 1ᴴ := by
  simp [twoLevelH]

lemma sigmaX_hermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

lemma dipole_in_eigenbasis : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sigmaX * 1 = sigmaX := by
  simp

/-- Known answer: Boltzmann weight of the ground state. -/
lemma ground_weight (β ω₀ : ℝ) :
    boltzmannWeight β (twoLevelE ω₀) 0 = 1 / (1 + Real.exp (-β * ω₀)) := by
  simp [boltzmannWeight, twoLevelE, Fin.sum_univ_two]

/-- Known answer: the absorption line at `+ω₀` carries the ground-state population. -/
lemma absorption_line (β ω₀ : ℝ) (hω : ω₀ ≠ 0) :
    dipoleLineWeight β (twoLevelE ω₀) sigmaX ω₀ = 1 / (1 + Real.exp (-β * ω₀)) := by
  rw [← ground_weight β ω₀]
  have h10 : ¬ (-ω₀ = ω₀) := fun h => hω (by linarith)
  simp [dipoleLineWeight, twoLevelE, Fin.sum_univ_two, sigmaX, h10]

/-- Known answer: the emission line at `−ω₀` carries the excited-state population. -/
lemma emission_line (β ω₀ : ℝ) (hω : ω₀ ≠ 0) :
    dipoleLineWeight β (twoLevelE ω₀) sigmaX (-ω₀) =
      Real.exp (-β * ω₀) / (1 + Real.exp (-β * ω₀)) := by
  rw [dipoleLineWeight_kms β _ sigmaX sigmaX_hermitian ω₀, absorption_line β ω₀ hω]
  ring

/-- Bohr-line form of the thermal correlation of the two-level witness. -/
example (β ω₀ t : ℝ) := thermalDipoleCorrelation_eq_sum β _ sigmaX 1 one_mem_unitary _
  (twoLevelH_diag ω₀) sigmaX_hermitian t

/-- KMS on the witness. -/
example (β ω₀ : ℝ) :
    dipoleSpectralMeasure β (twoLevelE ω₀) sigmaX {-ω₀} =
      ENNReal.ofReal (Real.exp (-β * ω₀)) * dipoleSpectralMeasure β (twoLevelE ω₀) sigmaX {ω₀} :=
  dipoleSpectralMeasure_kms β _ sigmaX sigmaX_hermitian ω₀

/-- Spectral measure, uniqueness and window average on the witness. -/
example (β ω₀ : ℝ) := thermalDipoleCorrelation_spectralMeasure β _ sigmaX 1 one_mem_unitary _
  (twoLevelH_diag ω₀) sigmaX_hermitian

example (β ω₀ : ℝ) := thermalDipoleCorrelation_windowAverage β _ sigmaX 1 one_mem_unitary _
  (twoLevelH_diag ω₀) sigmaX_hermitian ω₀

/-- Golden rule on the witness with a Gaussian probe profile. -/
example (β ω₀ : ℝ) (F : ℂ) :=
  thermalAbsorption_goldenRule β _ sigmaX 1 one_mem_unitary _ (twoLevelH_diag ω₀)
    sigmaX_hermitian F (fun x => Real.exp (-1 * x ^ 2)) (integrable_exp_neg_mul_sq one_pos)
    (by fun_prop) (fun x => (Real.exp_pos _).le)

end Coelestis.Spectroscopy.QuantumDipoleTest
