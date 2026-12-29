import Coelestis.Spectroscopy.TRKManyElectron
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tests for SP-06 · many-electron TRK sum rule

Model: two independent particles (`N = 2`), each the phase-rotated three-level oscillator
truncation of the `TRKLocalPotential` tests (`m = ω = 1`, `ħ = 2`), on the product basis
`Fin 3 × Fin 3` through Kronecker products: `X₁ = X ⊗ 1`, `X₂ = 1 ⊗ X`, `P₁ = P ⊗ 1`, `P₂ = 1 ⊗ P`,
one-body potential `U = V ⊗ 1 + 1 ⊗ V` with `V = X²/2`, no interaction (`W = 0`), and
`H = diag(e) ⊗ 1 + 1 ⊗ diag(e)` with `e = (1, 3, 2)`. Reference level `(0, 0)`.

1. **The hypotheses of `trk_sum_rule_many_electron` hold together** (non-vacuity): Hermiticity,
   both potentials commuting with both positions, the Hamiltonian identity, and the commutators
   `[X_k, P_j] = 2i δ_kj` on `|00⟩`, `X₁|00⟩ = |10⟩` and `X₂|00⟩ = |01⟩` (the cross commutators
   vanish identically).
2. **Known answers**: the sum over `n ≠ (0, 0)` is `N = 2`, and the single strength to `|10⟩` is
   `f = (2m/ħ²)(4 − 2)|⟨10|D|00⟩|² = 1` computed from the definitions.
3. The nonlocal counterexample is `trk_sum_rule_fails_nonlocal` in the module.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy.Test
open Matrix Coelestis.Response
open scoped Kronecker

/-! ### One-particle data (copied from the `TRKLocalPotential` tests, where they are private) -/

private def oX : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1 - Complex.I; 0, 1 + Complex.I, 0]

private def oP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 0, -1 - Complex.I; 0, -1 + Complex.I, 0]

private noncomputable def oV : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (oX * oX)

private def oE : Fin 3 → ℝ := ![1, 3, 2]

private theorem oX_herm : oX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oX, conjTranspose_apply, Complex.ext_iff]

private theorem oP_herm : oP.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oP, conjTranspose_apply, Complex.ext_iff]

private theorem oV_local : oV * oX = oX * oV := by
  simp only [oV, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]

private theorem oHam : diagonal (fun n => (oE n : ℂ)) =
    ((1 / (2 * 1) : ℝ) : ℂ) • (oP * oP) + oV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oV, oP, oX, oE, diagonal, Complex.ext_iff] <;>
    norm_num

private theorem oComm : ⁅oX, oP⁆ = diagonal ![2 * Complex.I, 2 * Complex.I, -4 * Complex.I] := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oP, oX, diagonal, Complex.ext_iff] <;> norm_num

private theorem oCCR : ∀ i, ⁅oX, oP⁆ i 0 =
    (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0 := by
  intro i; rw [oComm, Matrix.one_apply]; fin_cases i <;> simp [diagonal, mul_comm]

private theorem oCCRx : ∀ i, (⁅oX, oP⁆ * oX) i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * oX i 0 := by
  intro i; rw [oComm]
  fin_cases i <;> simp [oX, diagonal, Matrix.mul_apply, mul_comm]

/-! ### Two-particle data -/

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

private theorem sub_kron (A B C : M3) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [kronecker_apply, Matrix.sub_apply, sub_mul]

private theorem kron_sub (A B C : M3) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [kronecker_apply, Matrix.sub_apply, mul_sub]

private def X2 : Fin 2 → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ![oX ⊗ₖ (1 : M3), (1 : M3) ⊗ₖ oX]

private def P2 : Fin 2 → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ![oP ⊗ₖ (1 : M3), (1 : M3) ⊗ₖ oP]

private noncomputable def U2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  oV ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ oV

private def E2 : Fin 3 × Fin 3 → ℝ := fun p => oE p.1 + oE p.2

private theorem X2_zero : X2 0 = oX ⊗ₖ (1 : M3) := rfl
private theorem X2_one : X2 1 = (1 : M3) ⊗ₖ oX := rfl
private theorem P2_zero : P2 0 = oP ⊗ₖ (1 : M3) := rfl
private theorem P2_one : P2 1 = (1 : M3) ⊗ₖ oP := rfl

private theorem kron_herm (A : M3) (hA : A.IsHermitian) :
    (A ⊗ₖ (1 : M3)).IsHermitian ∧ ((1 : M3) ⊗ₖ A).IsHermitian := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hA.eq, conjTranspose_one]
  · rw [IsHermitian, conjTranspose_kronecker, hA.eq, conjTranspose_one]

private theorem hX2 : ∀ k, (X2 k).IsHermitian := by
  rw [Fin.forall_fin_two, X2_zero, X2_one]; exact kron_herm oX oX_herm

private theorem hP2 : ∀ k, (P2 k).IsHermitian := by
  rw [Fin.forall_fin_two, P2_zero, P2_one]; exact kron_herm oP oP_herm

private theorem hU2 : ∀ k, U2 * X2 k = X2 k * U2 := by
  rw [Fin.forall_fin_two, X2_zero, X2_one]
  constructor <;>
    simp only [U2, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, oV_local]

private theorem hW2 : ∀ k, (0 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) * X2 k = X2 k * 0 := by
  intro k; simp

private theorem hHam2 : diagonal (fun n => (E2 n : ℂ)) =
    ∑ k, ((1 / (2 * 1) : ℝ) : ℂ) • (P2 k * P2 k) + U2 + 0 := by
  have hdiag : diagonal (fun n => (E2 n : ℂ)) =
      diagonal (fun n => (oE n : ℂ)) ⊗ₖ (1 : M3) + (1 : M3) ⊗ₖ diagonal (fun n => (oE n : ℂ)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases hac : a = c <;> by_cases hbd : b = d <;>
      simp [E2, hac, hbd]
  rw [hdiag, oHam, Fin.sum_univ_two, P2_zero, P2_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one (1 : M3), add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, add_zero]
  simp only [U2]
  abel

/-- The commutators of the two-particle coordinates and momenta. -/
private theorem comm00 : ⁅X2 0, P2 0⁆ = ⁅oX, oP⁆ ⊗ₖ (1 : M3) := by
  rw [X2_zero, P2_zero, Ring.lie_def, Ring.lie_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one (1 : M3), sub_kron]

private theorem comm11 : ⁅X2 1, P2 1⁆ = (1 : M3) ⊗ₖ ⁅oX, oP⁆ := by
  rw [X2_one, P2_one, Ring.lie_def, Ring.lie_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one (1 : M3), kron_sub]

private theorem comm01 : ⁅X2 0, P2 1⁆ = 0 := by
  rw [X2_zero, P2_one, Ring.lie_def, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [mul_one, one_mul, sub_self]

private theorem comm10 : ⁅X2 1, P2 0⁆ = 0 := by
  rw [X2_one, P2_zero, Ring.lie_def, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [mul_one, one_mul, sub_self]

private theorem one2_apply (a b : Fin 3) :
    (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (a, b) (0, 0) = (1 : M3) a 0 * (1 : M3) b 0 := by
  rw [← one_kronecker_one, kronecker_apply]

private theorem hCCR2 : ∀ k j i, ⁅X2 k, P2 j⁆ i (0, 0) =
    (if k = j then Complex.I * ((2 : ℝ) : ℂ) else 0) *
      (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) i (0, 0) := by
  intro k j i
  obtain ⟨a, b⟩ := i
  revert k j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · rw [comm00, kronecker_apply, oCCR a, one2_apply, ite_eq_left rfl]; ring
  · rw [comm01, ite_eq_right (by decide)]; simp
  · rw [comm10, ite_eq_right (by decide)]; simp
  · rw [comm11, kronecker_apply, oCCR b, one2_apply, ite_eq_left rfl]; ring

private theorem hCCRx2 : ∀ k j l i, (⁅X2 k, P2 j⁆ * X2 l) i (0, 0) =
    (if k = j then Complex.I * ((2 : ℝ) : ℂ) else 0) * X2 l i (0, 0) := by
  intro k j l i
  obtain ⟨a, b⟩ := i
  revert k j l
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
    rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  -- (k, j, l) = (0, 0, 0): (C ⊗ 1)(X ⊗ 1) = CX ⊗ 1.
  · rw [comm00, X2_zero, ← mul_kronecker_mul, ite_eq_left rfl]
    simp only [mul_one, kronecker_apply]
    rw [oCCRx a]; ring
  -- (0, 0, 1): (C ⊗ 1)(1 ⊗ X) = C ⊗ X.
  · rw [comm00, X2_one, ← mul_kronecker_mul, ite_eq_left rfl]
    simp only [mul_one, one_mul, kronecker_apply]
    rw [oCCR a]; ring
  · rw [comm01, ite_eq_right (by decide)]; simp
  · rw [comm01, ite_eq_right (by decide)]; simp
  · rw [comm10, ite_eq_right (by decide)]; simp
  · rw [comm10, ite_eq_right (by decide)]; simp
  -- (1, 1, 0): (1 ⊗ C)(X ⊗ 1) = X ⊗ C.
  · rw [comm11, X2_zero, ← mul_kronecker_mul, ite_eq_left rfl]
    simp only [mul_one, one_mul, kronecker_apply]
    rw [oCCR b]; ring
  -- (1, 1, 1): (1 ⊗ C)(1 ⊗ X) = 1 ⊗ CX.
  · rw [comm11, X2_one, ← mul_kronecker_mul, ite_eq_left rfl]
    simp only [one_mul, kronecker_apply]
    rw [oCCRx b]; ring

/-- Test 1 (non-vacuity): all hypotheses of `trk_sum_rule_many_electron` hold together for two
independent particles at the reference level `(0, 0)`. -/
example : (∀ k, (X2 k).IsHermitian) ∧ (∀ k, (P2 k).IsHermitian) ∧
    (∀ k, U2 * X2 k = X2 k * U2) ∧
    diagonal (fun n => (E2 n : ℂ)) = ∑ k, ((1 / (2 * 1) : ℝ) : ℂ) • (P2 k * P2 k) + U2 + 0 :=
  ⟨hX2, hP2, hU2, hHam2⟩

/-- Test 2a: the sum rule gives `N = 2` for the total dipole `X₁ + X₂`. -/
example : ∑ n ∈ Finset.univ.erase ((0, 0) : Fin 3 × Fin 3),
    oscillatorStrength 1 2 E2 (∑ k, X2 k) (0, 0) n = 2 := by
  rw [trk_sum_rule_many_electron 1 2 one_ne_zero two_ne_zero E2 X2 P2 U2 0 hX2 hP2 hU2 hW2
    hHam2 (0, 0) hCCR2 hCCRx2]
  simp

/-- Test 2b: known answer from the definitions, `f_{(1,0)} = 1` (`⟨10|D|00⟩ = 1`, excitation
energy `2`). -/
example : oscillatorStrength 1 2 E2 (∑ k, X2 k) (0, 0) (1, 0) = 1 := by
  rw [Fin.sum_univ_two, X2_zero, X2_one]
  simp [oscillatorStrength, E2, oE, oX, Complex.normSq_apply]
  norm_num

end Coelestis.Spectroscopy.Test
