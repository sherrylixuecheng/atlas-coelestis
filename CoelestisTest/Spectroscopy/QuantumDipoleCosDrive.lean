import Coelestis.Spectroscopy.QuantumDipoleCosDrive

/-!
# SP-13 · The physical Hermitian dipole drive `H + F cos(ωt) μ` (tests)

Two-level witness with a drive that does not commute with the Hamiltonian: `H = diag(0, ω₀)`
(so `U = 1`, `E = (0, ω₀)`) and `μ = σₓ`. SP-13.22–SP-13.24 are applied to it for every real
amplitude `F`, frequency `ω` and time `T ≥ 0`; the golden rule uses the Gaussian probe `e^{-x²}`.

Known answers:
- the propagator of `cosPropagator_exists` is unitary on `[0, T]` (`cosPropagator_unitary`), in contrast to the rotating-wave
  propagator of `rwaPropagator_exists`;
- `‖σₓ‖ = 1`, so the Dyson remainder is at most `(|F| T)² e^{|F| T} / 2`;
- for the two-level witness the spectral sum of SP-13.24 is temperature independent:
  `∫ φ dS + ∫ φ(-ν) dS(ν) = φ(ω₀) + φ(-ω₀)` for every `β`, so the probe-averaged cosine-drive rate
  tends to `(π F² / 2)(φ(ω₀) + φ(-ω₀))` (absorption and stimulated emission have equal Einstein
  coefficients; only their sum is seen by a classical field acting on a thermal state).
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix Set
open scoped Topology

namespace Coelestis.Spectroscopy.QuantumDipoleCosDriveTest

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

lemma twoLevelH_hermitian (ω₀ : ℝ) : (twoLevelH ω₀).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH, twoLevelE]

lemma sigmaX_hermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

/-- The drive does not commute with the Hamiltonian. -/
lemma twoLevelH_sigmaX_noncomm (ω₀ : ℝ) (hω₀ : ω₀ ≠ 0) :
    twoLevelH ω₀ * sigmaX ≠ sigmaX * twoLevelH ω₀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [twoLevelH, twoLevelE, sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact hω₀ (by exact_mod_cast h01.symm)

/-- Known answer: `‖σₓ‖ = 1` (σₓ is unitary on `ℂ²`). -/
lemma matrixOpNorm_sigmaX : matrixOpNorm sigmaX = 1 := by
  have hss : sigmaX * sigmaX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two]
  have hstar : star sigmaX = sigmaX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX, Matrix.star_apply]
  have hu : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) sigmaX ∈
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, hstar, hss, map_one, and_self]
  rw [matrixOpNorm]
  exact CStarRing.norm_of_mem_unitary hu

/-! ## `cosPropagator_exists`, `cosPropagator_unique`, `cosPropagator_unitary`: existence, uniqueness and unitarity on the witness -/

/-- Known answer: the cosine-drive propagator exists and is unitary on `[0, T]`. -/
lemma propagator_exists_unitary (ω₀ F ω T : ℝ) :
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U
        ((-Complex.I) • (cosDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t) ∧
      ∀ t ∈ Icc 0 T, U t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨U, hU0, hU⟩ := cosPropagator_exists (twoLevelH ω₀) sigmaX F ω T
  refine ⟨U, hU0, hU, fun t ht => ?_⟩
  obtain ⟨h1, -⟩ := cosPropagator_unitary _ _ (twoLevelH_hermitian ω₀) sigmaX_hermitian F ω U hU0
    hU t ht
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using h1

example (ω₀ F ω T : ℝ) (hT : 0 ≤ T) (U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U
      ((-Complex.I) • (cosDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V
      ((-Complex.I) • (cosDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * V t)) t) :
    U T = V T :=
  cosPropagator_unique _ _ F ω U V (hU0.trans hV0.symm) hU hV T ⟨hT, le_rfl⟩

/-! ## `cosDysonRemainder_le`, `cosDysonRemainder_le_sq`, `cosDysonOperator_eq_add`: Dyson term and remainder on the witness -/

/-- With `‖σₓ‖ = 1`: the propagator exists and its Dyson remainder is at most
`e^{|F|T} - 1 - |F|T` and `(|F| T)² e^{|F| T} / 2`. -/
lemma dyson_bound_witness (ω₀ F ω T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U
        ((-Complex.I) • (cosDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t) ∧
      matrixOpNorm (cosDysonRemainder (twoLevelH ω₀) sigmaX F ω U T) ≤
        Real.exp (|F| * T) - 1 - |F| * T ∧
      matrixOpNorm (cosDysonRemainder (twoLevelH ω₀) sigmaX F ω U T) ≤
        (|F| * T) ^ 2 / 2 * Real.exp (|F| * T) := by
  obtain ⟨U, hU0, hU⟩ := cosPropagator_exists (twoLevelH ω₀) sigmaX F ω T
  have h1 := cosDysonRemainder_le _ _ (twoLevelH_hermitian ω₀) F ω U hU0 hT hU
  have h2 := cosDysonRemainder_le_sq _ _ (twoLevelH_hermitian ω₀) F ω U hU0 hT hU
  rw [matrixOpNorm_sigmaX, mul_one] at h1 h2
  exact ⟨U, hU0, hU, h1, h2⟩

example (ω₀ F ω T : ℝ) :
    cosDysonOperator (twoLevelH ω₀) sigmaX F ω T =
      firstOrderDysonOperator (twoLevelH ω₀) sigmaX ((F : ℂ) / 2) ω T +
        firstOrderDysonOperator (twoLevelH ω₀) sigmaX ((F : ℂ) / 2) (-ω) T :=
  cosDysonOperator_eq_add _ _ F ω T

/-! ## SP-13.22–SP-13.24: transition probability and golden rule on the witness -/

example (β ω₀ F ω T : ℝ) :=
  cosTransitionProbability_eq_sum β _ sigmaX 1 one_mem_unitary _ (twoLevelH_diag ω₀) F ω T

example (V : ℂ) (Δ : ℝ) :=
  cosLine_interference_vanishes (fun x => Real.exp (-1 * x ^ 2))
    (integrable_exp_neg_mul_sq one_pos) (by fun_prop) (fun x => (Real.exp_pos _).le) V Δ

/-- Integral of a profile against the two-level spectral measure. -/
lemma integral_spectral_twoLevel (β ω₀ : ℝ) (φ : ℝ → ℝ) :
    ∫ ν, φ ν ∂(dipoleSpectralMeasure β (twoLevelE ω₀) sigmaX) =
      boltzmannWeight β (twoLevelE ω₀) 0 * φ ω₀ +
        boltzmannWeight β (twoLevelE ω₀) 1 * φ (-ω₀) := by
  have hw : ∀ a, 0 ≤ boltzmannWeight β (twoLevelE ω₀) a := fun a =>
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hint : ∀ (c : NNReal) (x : ℝ), Integrable φ (c • Measure.dirac x) :=
    fun c x => (integrable_dirac eNorm_lt_top).smul_measure_nnreal
  simp only [dipoleSpectralMeasure, Fin.sum_univ_two]
  rw [integral_add_measure ((hint _ _).add_measure (hint _ _))
      ((hint _ _).add_measure (hint _ _)),
    integral_add_measure (hint _ _) (hint _ _), integral_add_measure (hint _ _) (hint _ _)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def]
  have h0 := hw 0
  have h1 := hw 1
  simp only [twoLevelE] at h0 h1
  simp [sigmaX, twoLevelE, max_eq_left h0, max_eq_left h1]

/-- Known answer: the two Boltzmann weights add to one. -/
lemma weights_sum (β ω₀ : ℝ) :
    boltzmannWeight β (twoLevelE ω₀) 0 + boltzmannWeight β (twoLevelE ω₀) 1 = 1 := by
  have hpos : 0 < Real.exp (-β * 0) + Real.exp (-β * ω₀) := by positivity
  simp only [boltzmannWeight, Fin.sum_univ_two, twoLevelE, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← add_div, div_self hpos.ne']

/-- Known answer: the spectral sum in SP-13.24 is temperature independent for the two-level
witness, `∫ φ dS + ∫ φ(-ν) dS(ν) = φ(ω₀) + φ(-ω₀)`. -/
lemma spectral_sum_twoLevel (β ω₀ : ℝ) (φ : ℝ → ℝ) :
    (∫ ν, φ ν ∂(dipoleSpectralMeasure β (twoLevelE ω₀) sigmaX)) +
      ∫ ν, φ (-ν) ∂(dipoleSpectralMeasure β (twoLevelE ω₀) sigmaX) = φ ω₀ + φ (-ω₀) := by
  rw [integral_spectral_twoLevel, integral_spectral_twoLevel β ω₀ (fun ν => φ (-ν)), neg_neg]
  have h := weights_sum β ω₀
  linear_combination (φ ω₀ + φ (-ω₀)) * h

/-- Golden rule on the witness with the Gaussian probe: the cosine-drive rate tends to
`(π F² / 2)(φ(ω₀) + φ(-ω₀))` at every temperature. -/
example (β ω₀ F : ℝ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, Real.exp (-1 * ω ^ 2) *
        cosTransitionProbability β (twoLevelH ω₀) sigmaX F ω T)
      atTop (𝓝 (Real.pi * F ^ 2 / 2 *
        (Real.exp (-1 * ω₀ ^ 2) + Real.exp (-1 * (-ω₀) ^ 2)))) := by
  have h := cosTransition_goldenRule β _ sigmaX 1 one_mem_unitary _ (twoLevelH_diag ω₀)
    sigmaX_hermitian F (fun x => Real.exp (-1 * x ^ 2)) (integrable_exp_neg_mul_sq one_pos)
    (by fun_prop) (fun x => (Real.exp_pos _).le)
  have hM : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sigmaX * 1 = sigmaX := by simp
  rw [hM, spectral_sum_twoLevel β ω₀ (fun x => Real.exp (-1 * x ^ 2))] at h
  exact h

end Coelestis.Spectroscopy.QuantumDipoleCosDriveTest
