import Coelestis.ParticlePhysics.Seesaw

/-!
# Tests for PP-21 · Type-I seesaw

1. **The hypotheses can hold together** (the statements are not vacuous): one generation with
   `m_D = 1`, `M = 4` satisfies `Mᵀ = M`, `det M ≠ 0` and `‖m_D‖_F ‖M⁻¹‖_F = 1/4 ≤ 1/4`, as needed by
   `seesaw_takagi_block`; and `m = 1`, `M_R = 4` satisfies the hypotheses of
   `seesaw_one_generation`.
2. **Known answers**:
   * one generation: `m_ν = -m_D²/M`, e.g. `m_D = 2`, `M = 8` gives `m_ν = -1/2`;
   * two decoupled generations, `m_D = diag(1, 2)`, `M = diag(2, 4)`: `m_ν = diag(-1/2, -1)`;
   * `det [[0, m], [m, M]] = -m²` (PP-21.2 with `det M · (-m²/M)`);
   * the Frobenius norm of the row `(3, 4)` is `5`.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics Matrix

/-- Test 1: the hypotheses of `seesaw_takagi_block` are satisfiable (one generation, `ε = 1/4`). -/
example : ∃ (mD : Matrix Unit Unit ℂ) (M : Matrix Unit Unit ℂ),
    Mᵀ = M ∧ IsUnit M.det ∧ frobNorm mD * frobNorm M⁻¹ ≤ 1 / 4 := by
  refine ⟨of fun _ _ => 1, of fun _ _ => 4, by ext; simp, by simp [det_unique], ?_⟩
  have hInv : (of fun _ _ => (4 : ℂ) : Matrix Unit Unit ℂ)⁻¹ = of fun _ _ => 4⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp [Matrix.mul_apply]
  rw [hInv, frobNorm_unit, frobNorm_unit]; norm_num

/-- Test 1: the hypotheses of `seesaw_one_generation` are satisfiable. -/
example : ∃ m Mh : ℂ, Mh ≠ 0 ∧ ‖m‖ ≤ ‖Mh‖ / 4 :=
  ⟨1, 4, by norm_num, by norm_num⟩

/-- Test 2: one generation, `m_ν = -m_D²/M = -2²/8 = -1/2`. -/
example : seesawLightMass (of fun _ _ => (2 : ℂ) : Matrix Unit Unit ℂ) (of fun _ _ => 8) =
    of fun _ _ => -1 / 2 := by
  have hInv : (of fun _ _ => (8 : ℂ) : Matrix Unit Unit ℂ)⁻¹ = of fun _ _ => 8⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp [Matrix.mul_apply]
  ext i j; simp only [seesawLightMass, hInv]; simp [Matrix.mul_apply, Function.swap]; norm_num

/-- Test 2: two decoupled generations, `m_D = diag(1, 2)`, `M = diag(2, 4)`:
`m_ν = diag(-1²/2, -2²/4) = diag(-1/2, -1)`. -/
example : seesawLightMass (diagonal ![(1 : ℂ), 2]) (diagonal ![(2 : ℂ), 4]) =
    diagonal ![-1 / 2, -1] := by
  have hInv : (diagonal ![(2 : ℂ), 4])⁻¹ = diagonal ![2⁻¹, 4⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
    ext i; fin_cases i <;> simp
  rw [seesawLightMass, hInv, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    diagonal_neg]
  congr 1; ext i; fin_cases i <;> norm_num

/-- Test 2: `det [[0, m], [m, M]] = -m²` for `M ≠ 0`, via PP-21.2. -/
example (m Mh : ℂ) (hM : Mh ≠ 0) :
    (seesawMassMatrix (of fun _ _ => m : Matrix Unit Unit ℂ) (of fun _ _ => Mh)).det = -m ^ 2 := by
  have hInv : (of fun _ _ => Mh : Matrix Unit Unit ℂ)⁻¹ = of fun _ _ => Mh⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp [Matrix.mul_apply, inv_mul_cancel₀ hM]
  rw [seesawMassMatrix_det _ _ (by simpa [det_unique] using hM), seesawLightMass, hInv]
  simp [det_unique, Matrix.mul_apply]
  field_simp

/-- Test 2: the Frobenius norm of the row `(3, 4)` is `5`. -/
example : frobNorm (of ![![(3 : ℂ), 4]] : Matrix (Fin 1) (Fin 2) ℂ) = 5 := by
  rw [frobNorm, show (∑ i : Fin 1, ∑ j : Fin 2, ‖(of ![![(3 : ℂ), 4]] : Matrix (Fin 1) (Fin 2) ℂ) i j‖ ^ 2) = 5 ^ 2 by
    simp [Fin.sum_univ_two]; norm_num]
  exact Real.sqrt_sq (by norm_num)

end Coelestis.ParticlePhysics.Test
