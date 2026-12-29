import Coelestis.Spectroscopy.QuantumDipolePropagator

/-!
# SP-13 · Existence and uniqueness of the rotating-wave driven propagator (tests)

Two-level witness with a drive that does not commute with the Hamiltonian: `H = diag(0, ω₀)` and
`μ = σₓ`, with `H σₓ ≠ σₓ H` whenever `ω₀ ≠ 0`. `rwaPropagator_exists`, `rwaPropagator_unique`, `exists_propagator_dysonRemainder_le`, `exists_propagator_dysonRemainder_le_sq` apply for every amplitude `F`,
frequency `ω` and time `T ≥ 0`; with the known answer `‖σₓ‖ = 1` the Dyson bound becomes
`(|F| T)² e^{|F| T} / 2`.

Known answer for existence and uniqueness: for `n = 1`, `H = 0`, `μ = 1`, `F = i`, `ω = 0` the
equation is `U' = U`, so by `rwaPropagator_unique` every propagator is `U(t) = eᵗ` on `[0, T]`. In particular
`U(1) = e` is not unitary although `H` and `μ` are Hermitian, which is why no unitarity is
claimed for the rotating-wave drive.
-/

set_option autoImplicit false

open Matrix Set

namespace Coelestis.Spectroscopy.QuantumDipolePropagatorTest

open Coelestis.Spectroscopy

/-- Two-level Hamiltonian `diag(0, ω₀)`. -/
noncomputable def twoLevelH (ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![0, (ω₀ : ℂ)]

/-- Transition dipole `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma twoLevelH_hermitian (ω₀ : ℝ) : (twoLevelH ω₀).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH]

/-- The drive does not commute with the Hamiltonian. -/
lemma twoLevelH_sigmaX_noncomm (ω₀ : ℝ) (hω₀ : ω₀ ≠ 0) :
    twoLevelH ω₀ * sigmaX ≠ sigmaX * twoLevelH ω₀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [twoLevelH, sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h01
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

/-! ## `rwaPropagator_exists`, `rwaPropagator_unique`, `exists_propagator_dysonRemainder_le`, `exists_propagator_dysonRemainder_le_sq` for the non-commuting two-level drive -/

example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) :
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, U 0 = 1 ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t :=
  rwaPropagator_exists _ _ F ω T

example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) (hT : 0 ≤ T) (U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t)
    (hV : ∀ t ∈ Icc 0 T,
      HasDerivAt V ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * V t)) t) :
    U T = V T :=
  rwaPropagator_unique _ _ F ω U V (hU0.trans hV0.symm) hU hV T ⟨hT, le_rfl⟩

/-- Corollary with the known answer `‖σₓ‖ = 1`: the propagator exists and its Dyson remainder is
at most `e^{|F|T} - 1 - |F|T`. -/
example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U
        ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t) ∧
      matrixOpNorm (dysonRemainder (twoLevelH ω₀) sigmaX F ω U T) ≤
        Real.exp (‖F‖ * T) - 1 - ‖F‖ * T := by
  have h := exists_propagator_dysonRemainder_le (twoLevelH ω₀) sigmaX (twoLevelH_hermitian ω₀)
    F ω hT
  rwa [matrixOpNorm_sigmaX, mul_one] at h

example (ω₀ : ℝ) (F : ℂ) (ω T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U
        ((-Complex.I) • (rwaDrivenHamiltonian (twoLevelH ω₀) sigmaX F ω t * U t)) t) ∧
      matrixOpNorm (dysonRemainder (twoLevelH ω₀) sigmaX F ω U T) ≤
        (‖F‖ * T) ^ 2 / 2 * Real.exp (‖F‖ * T) := by
  have h := exists_propagator_dysonRemainder_le_sq (twoLevelH ω₀) sigmaX
    (twoLevelH_hermitian ω₀) F ω hT
  rwa [matrixOpNorm_sigmaX, mul_one] at h

/-! ## Known answer: `U' = U` in one dimension, and failure of unitarity -/

/-- Explicit solution `U(t) = eᵗ` of the one-dimensional equation with `H = 0`, `μ = 1`,
`F = i`, `ω = 0`. -/
noncomputable def expU (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := ((Real.exp t : ℝ) : ℂ) • 1

lemma expU_ode (t : ℝ) :
    HasDerivAt expU ((-Complex.I) • (rwaDrivenHamiltonian 0 1 Complex.I 0 t * expU t)) t := by
  have hval : (-Complex.I) • (rwaDrivenHamiltonian 0 1 Complex.I 0 t * expU t) = expU t := by
    ext i j
    fin_cases i; fin_cases j
    simp [rwaDrivenHamiltonian, expU]
    ring_nf
    simp [Complex.I_sq]
  rw [hval]
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i; fin_cases j
  simpa [expU] using (Real.hasDerivAt_exp t).ofReal_comp

/-- Known answer: every propagator of `U' = U`, `U(0) = 1` equals `eᵗ` on `[0, T]` (`rwaPropagator_exists`
gives one, `rwaPropagator_unique` makes it unique). -/
lemma propagator_eq_expU (T : ℝ) (U : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian 0 1 Complex.I 0 t * U t)) t) :
    ∀ t ∈ Icc 0 T, U t = expU t :=
  rwaPropagator_unique 0 1 Complex.I 0 U expU (by rw [hU0]; simp [expU]) hU
    (fun t _ => expU_ode t)

/-- The driven propagator need not be unitary even for Hermitian `H` and `μ`: here
`H = 0`, `μ = 1`, and `U(1) = e`. -/
lemma propagator_not_unitary (U : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 1,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian 0 1 Complex.I 0 t * U t)) t) :
    U 1 ∉ unitary (Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [propagator_eq_expU 1 U hU0 hU 1 ⟨zero_le_one, le_rfl⟩]
  intro hmem
  have h00 := congrFun (congrFun (Unitary.mem_iff.1 hmem).1 0) 0
  simp [expU, Matrix.mul_apply] at h00
  have hc : (starRingEnd ℂ) (Complex.exp 1) = Complex.exp 1 := by
    rw [← Complex.exp_conj, map_one]
  rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_exp] at h00
  have hR : Real.exp 1 * Real.exp 1 = 1 := by exact_mod_cast h00
  have h2 : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
  nlinarith

example : ∃ U : ℝ → Matrix (Fin 1) (Fin 1) ℂ, U 0 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian 0 1 Complex.I 0 t * U t)) t) ∧
      U 1 ∉ unitary (Matrix (Fin 1) (Fin 1) ℂ) := by
  obtain ⟨U, hU0, hU⟩ := rwaPropagator_exists (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 Complex.I 0 1
  exact ⟨U, hU0, hU, propagator_not_unitary U hU0 hU⟩

end Coelestis.Spectroscopy.QuantumDipolePropagatorTest
