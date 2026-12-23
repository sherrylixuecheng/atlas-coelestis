import Coelestis.Response.Hyperpolarizability

/-!
# Tests for RS-10 · Static hyperpolarizability

1. **Known answer (sum over states).** For a two-level system with gap `Δ`, one field direction
   and the real dipole matrix `μ = [[p, q], [q, r]]`, the Orr–Ward formula gives
   `β = 6 q² (r − p) / Δ²` (only `m = n = 1` contributes, with `μ̄₁₁ = r − p`) and RS-02 gives
   `α = 2 q² / Δ`. The third-order energy is `E⁽³⁾(F) = −q² (r − p) F³ / Δ²`.
2. **The branch hypothesis can hold (non-vacuity), with an exact eigenvalue.** For `Δ = 1`,
   `p = 0`, `q = r = 1`, `H(t) = [[0, −t], [−t, 1 − t]]` has the exact lower eigenvalue
   `E(t) = (1 − t − s(t)) / 2`, `s(t) = √((1 − t)² + 4t²)`, with the eigenvector
   `ψ(t) = (1, 2t / (s(t) + 1 − t))` in intermediate normalization, smooth for all `t`.
   Expanding by hand, `s = 1 − t + 2t² + 2t³ + O(t⁴)`, so `E(t) = −t² − t³ + O(t⁴)`: `E(0) = 0`,
   `E'(0) = 0 = −μ₀₀`, `E''(0) = −2 = −α`, `E'''(0) = −6 = −β`. The theorems of RS-10 reproduce
   these values from the branch hypothesis and the known answers of test 1.
-/

namespace Coelestis.Response.HyperpolTest

open Matrix Filter
open scoped Topology

/-- Two levels with energies `0` and `Δ`. -/
private def energies (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- One field direction; real dipole matrix `[[p, q], [q, r]]`. -/
private noncomputable def dipole (p q r : ℝ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![(p : ℂ), q; q, r]

private theorem dipole_hermitian (p q r : ℝ) (a : Fin 1) : (dipole p q r a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dipole, conjTranspose_apply]

private theorem energies_ground {Δ : ℝ} (hΔ : 0 < Δ) : IsSimpleGround (energies Δ) 0 := by
  intro n hn
  fin_cases n
  · exact absurd rfl hn
  · simpa [energies] using hΔ

private lemma univ_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

/-- Test 1a: the two-level Orr–Ward first hyperpolarizability `β = 6 q² (r − p) / Δ²`. -/
private theorem twoLevel_beta (Δ p q r : ℝ) (a b c : Fin 1) :
    sosHyperpolarizability (energies Δ) (dipole p q r) 0 a b c = 6 * q ^ 2 * (r - p) / Δ ^ 2 := by
  simp only [sosHyperpolarizability, orrWardTerm, univ_erase_zero, Finset.sum_singleton,
    dipole, energies]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, ite_true, sub_zero]
  norm_num
  rw [show ((q : ℂ) * ((r : ℂ) - p) * q / ((Δ : ℂ) * Δ)) = ((q * (r - p) * q / (Δ * Δ) : ℝ) : ℂ)
    by push_cast; ring, Complex.ofReal_re]
  ring

/-- Test 1b: the two-level polarizability `α = 2 q² / Δ`. -/
private theorem twoLevel_alpha (Δ p q r : ℝ) (a b : Fin 1) :
    sosPolarizability (energies Δ) (dipole p q r) 0 a b = 2 * q ^ 2 / Δ := by
  simp only [sosPolarizability, of_apply, univ_erase_zero, Finset.sum_singleton, dipole,
    energies]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, sub_zero]
  rw [show ((q : ℂ) * q) = ((q * q : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

/-- Test 1c: the third-order energy `E⁽³⁾(F) = −q² (r − p) F³ / Δ²` (via RS-10.1). -/
example (Δ p q r : ℝ) (F : Fin 1 → ℝ) :
    thirdOrderFieldEnergy (energies Δ) (dipole p q r) 0 F =
      ((-(q ^ 2 * (r - p) * F 0 ^ 3 / Δ ^ 2) : ℝ) : ℂ) := by
  rw [thirdOrderFieldEnergy_eq _ _ _ (dipole_hermitian p q r)]
  simp only [Fin.sum_univ_one, twoLevel_beta]
  congr 1
  ring

/-! ### Test 2: an exact eigenvalue branch -/

/-- `s(t) = √((1 − t)² + 4t²)`. -/
private noncomputable def sq (t : ℝ) : ℝ := Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2)

/-- The exact lower eigenvalue `E(t) = (1 − t − s(t)) / 2` of `[[0, −t], [−t, 1 − t]]`. -/
private noncomputable def exactE (t : ℝ) : ℝ := (1 - t - sq t) / 2

/-- Excited-state amplitude of the intermediate-normalized eigenvector. -/
private noncomputable def amp (t : ℝ) : ℝ := 2 * t / (sq t + 1 - t)

/-- The intermediate-normalized eigenvector `(1, 2t / (s + 1 − t))`. -/
private noncomputable def exactψ (t : ℝ) : Fin 2 → ℂ := ![1, (amp t : ℂ)]

private lemma radicand_pos (t : ℝ) : 0 < (1 - t) ^ 2 + 4 * t ^ 2 := by
  nlinarith [sq_nonneg (5 * t - 1)]

private lemma sq_sq (t : ℝ) : sq t ^ 2 = (1 - t) ^ 2 + 4 * t ^ 2 :=
  Real.sq_sqrt (radicand_pos t).le

private lemma denom_pos (t : ℝ) : 0 < sq t + 1 - t := by
  by_cases ht : t = 0
  · subst ht; simp [sq]
  · have h1 : |1 - t| < sq t := by
      rw [sq, Real.lt_sqrt (abs_nonneg _), sq_abs]
      have : 0 < t ^ 2 := by positivity
      linarith
    have h2 : t - 1 ≤ |1 - t| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

private lemma contDiff_sq : ContDiff ℝ 3 sq :=
  ContDiff.sqrt (by fun_prop) fun t => (radicand_pos t).ne'

private lemma contDiff_amp : ContDiff ℝ 3 amp :=
  (contDiff_const.mul contDiff_id).div ((contDiff_sq.add contDiff_const).sub contDiff_id)
    fun t => (denom_pos t).ne'

private lemma contDiff_exactψ : ContDiff ℝ 3 exactψ := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa [exactψ] using (contDiff_const : ContDiff ℝ 3 fun _ : ℝ => (1 : ℂ))
  · show ContDiff ℝ 3 fun t => ((amp t : ℝ) : ℂ)
    exact Complex.ofRealCLM.contDiff.comp contDiff_amp

private lemma row0 (t : ℝ) : -t * amp t = exactE t := by
  have hD := (denom_pos t).ne'
  unfold amp exactE
  field_simp
  linear_combination sq_sq t

private lemma row1 (t : ℝ) : -t + (1 - t) * amp t = exactE t * amp t := by
  have hD := (denom_pos t).ne'
  unfold amp exactE
  field_simp
  ring

/-- Test 2a (non-vacuity): the exact eigenpair is an intermediate-normalized smooth branch for
`H₀ = diag(0, 1)`, `μ = [[0, 1], [1, 1]]`, field direction `u = 1`. -/
private theorem exact_branch :
    IsFieldEigenBranch (energies 1) (dipole 0 1 1) 0 (fun _ => 1) exactE exactψ := by
  refine ⟨contDiff_exactψ, Filter.Eventually.of_forall fun t => ⟨?_, by simp [exactψ]⟩⟩
  ext i
  fin_cases i
  · simp [fieldHamiltonian, dipoleCoupling, mulVec, dotProduct, Fin.sum_univ_two, energies,
      dipole, exactψ, diagonal]
    exact_mod_cast (by linarith [row0 t] : -(t * amp t) = exactE t)
  · simp [fieldHamiltonian, dipoleCoupling, mulVec, dotProduct, Fin.sum_univ_two, energies,
      dipole, exactψ, diagonal]
    have := row1 t
    exact_mod_cast (by linear_combination this : -t + (1 - t) * amp t = exactE t * amp t)

/-- Test 2b (known answer): the RS-10 theorems give, for the exact branch, `E(0) = 0`,
`E'(0) = 0`, `E''(0) = −α = −2` and `E'''(0) = −β = −6`, matching the hand expansion
`E(t) = −t² − t³ + O(t⁴)`. -/
example : exactE 0 = 0 ∧ deriv exactE 0 = 0 ∧ iteratedDeriv 2 exactE 0 = -2 ∧
    iteratedDeriv 3 exactE 0 = -6 := by
  have hg := energies_ground (Δ := 1) one_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [branchEnergy_zero _ _ _ _ _ _ exact_branch]; simp [energies]
  · rw [deriv_branchEnergy _ _ _ _ _ _ hg exact_branch]
    simp [permanentDipole, dipole, dotProduct]
  · rw [iteratedDeriv_two_branchEnergy _ _ _ _ _ _ hg exact_branch]
    simp only [dotProduct, mulVec, Fin.sum_univ_one, twoLevel_alpha]
    norm_num
  · rw [iteratedDeriv_three_branchEnergy _ _ _ _ _ _ hg exact_branch]
    simp only [Fin.sum_univ_one, twoLevel_beta]
    norm_num

end Coelestis.Response.HyperpolTest
