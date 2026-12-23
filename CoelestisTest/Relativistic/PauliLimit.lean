import Coelestis.Relativistic.PauliLimit

/-!
# Tests for RQ-05 · Nonrelativistic limit: Pauli equation and electron g = 2

1. **Known answer**: `σ·a` for unit vectors is the Pauli matrix (`σ_x = [[0,1],[1,0]]`), and the
   Pauli identity with `A = ℂ` gives `σ_x σ_y = i σ_z`.
2. **The hypotheses can hold together, with `B ≠ 0`**: in `A = 2 × 2` complex matrices the
   spin-½ operators `πₖ = σₖ/2` satisfy `[πᵢ, πⱼ] = iħq Σₖ εᵢⱼₖ Bₖ` with `ħ = q = 1` and
   `B = π ≠ 0`. With `m = 1` the uniqueness theorem then forces `g = 2`.
3. **Commuting case**: in `A = ℂ` every `π` satisfies the commutation hypothesis with `B = 0`, and
   `(σ·π)² = π·π`.
4. **Known answer for `g = 2`**: for the electron (`q = −1`, `m = ħ = 1`) the Zeeman term is
   `+(1/2) σ·B`, i.e. `−μ·B` with `μ = −S`.
-/

namespace Coelestis.Relativistic.Test

open Matrix Complex Coelestis.Relativistic

/-- Unit vectors `x̂, ŷ, ẑ` with complex entries. -/
private def ex : Fin 3 → ℂ := ![1, 0, 0]
private def ey : Fin 3 → ℂ := ![0, 1, 0]
private def ez : Fin 3 → ℂ := ![0, 0, 1]

/-- Test 1a: `σ·x̂ = σ_x`, `σ·ŷ = σ_y`, `σ·ẑ = σ_z`. -/
example : pauliDot ex = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliDot, ex]
example : pauliDot ey = !![0, -I; I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliDot, ey]
example : pauliDot ez = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliDot, ez]

/-- Test 1b: `σ_x σ_y = i σ_z`, read off from the Pauli identity. -/
example : pauliDot ex * pauliDot ey = I • pauliDot ez := by
  rw [pauliDot_mul_pauliDot]
  have hdot : opDot ex ey = 0 := by simp [opDot, ex, ey, Fin.sum_univ_three]
  have hcross : opCross ex ey = ez := by
    ext k; fin_cases k <;> simp [opCross, ex, ey, ez]
  rw [hdot, hcross, map_zero, zero_add]

/-- Spin-½ operators `σₖ/2` as elements of `A = Matrix (Fin 2) (Fin 2) ℂ`. -/
private noncomputable def spinHalf : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1 / 2 : ℂ) • !![0, 1; 1, 0], (1 / 2 : ℂ) • !![0, -I; I, 0], (1 / 2 : ℂ) • !![1, 0; 0, -1]]

private theorem spinHalf_comm : ∀ k : Fin 3,
    spinHalf (k + 1) * spinHalf (k + 2) - spinHalf (k + 2) * spinHalf (k + 1)
      = (I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • spinHalf k := by
  intro k
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinHalf] <;> ring_nf <;> simp [I_sq] <;> ring

private theorem spinHalf_ne_zero : spinHalf ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h 2) 0) 0
  simp [spinHalf] at this

/-- Test 2: the hypotheses hold together with `B ≠ 0`, and they force `g = 2`. -/
example (φ : Matrix (Fin 2) (Fin 2) ℂ) (g : ℝ)
    (hH : pauliHamiltonian 1 1 spinHalf φ
      = scalar (Fin 2) ((2 * ((1 : ℝ) : ℂ))⁻¹ • opDot spinHalf spinHalf + ((1 : ℝ) : ℂ) • φ)
        + pauliZeeman g 1 1 1 spinHalf) : g = 2 :=
  (pauliHamiltonian_eq_zeeman_iff 1 1 1 g spinHalf spinHalf φ one_ne_zero one_ne_zero
    one_ne_zero spinHalf_ne_zero spinHalf_comm).1 hH

/-- Test 3: in a commutative `A = ℂ`, any `π` satisfies the hypothesis with `B = 0`. -/
example (π : Fin 3 → ℂ) (ħ q : ℝ) :
    pauliDot π * pauliDot π = scalar (Fin 2) (opDot π π) := by
  have hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (I * ħ * q) • (0 : Fin 3 → ℂ) k := by
    intro k; simp [mul_comm]
  rw [pauliDot_mul_self_of_comm ħ q π 0 hComm]
  have h0 : pauliDot (0 : Fin 3 → ℂ) = 0 := (pauliDot_eq_zero_iff 0).2 rfl
  rw [h0, smul_zero, sub_zero]

/-- Test 4: electron (`q = −1`, `m = ħ = 1`), `g = 2`: the Zeeman term is `+(1/2) σ·B`. -/
example (B : Fin 3 → ℂ) : pauliZeeman 2 (-1) 1 1 B = (1 / 2 : ℂ) • pauliDot B := by
  rw [pauliZeeman_two]; congr 1; push_cast; ring

/-- Test 5: at zero charge the Zeeman term vanishes for any `g`, even when `B ≠ 0`.
This shows why the uniqueness theorem assumes `q ≠ 0`. -/
example (B : Fin 3 → ℂ) (_hB : B ≠ 0) (g : ℝ) :
    pauliZeeman g 0 1 1 B = pauliZeeman 2 0 1 1 B := by
  simp [pauliZeeman, pauliSpinDot]

/-- RQ-05.4 with nonzero large and small components and momentum along the third axis.
The block eigenvalue is 5 and the small-component denominator is 8. -/
example :
    let π : Fin 3 → ℂ := ![0, 0, 4]
    let ψ : Fin 2 → ℂ := ![2, 0]
    let χ : Fin 2 → ℂ := ![1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℂ := (1 / 8 : ℂ) • 1
    ψ ≠ 0 ∧ χ ≠ 0 ∧ pauliDot π ≠ 0 ∧
      χ = (R * pauliDot π) *ᵥ ψ ∧
      (2 : ℂ) • ψ = (pauliDot π * R * pauliDot π) *ᵥ ψ := by
  dsimp only
  have hEig : diracPauliBlock 3 1 0 ![0, 0, (4 : ℂ)] 0 *ᵥ
      Sum.elim ![2, 0] ![1, 0] =
      ((3 : ℂ) * (1 : ℂ)^2 + 2) • Sum.elim ![2, 0] ![1, 0] := by
    rw [diracPauliBlock, fromBlocks_mulVec]
    ext (i | i) <;> fin_cases i <;>
      norm_num [pauliDot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
        smul_eq_mul, Matrix.smul_apply, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  have hInv : ((1 / 8 : ℂ) • 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      scalar (Fin 2) (((2 : ℂ) + 2 * (3 * (1 : ℂ)^2)) • 1 - (0 : ℂ) • 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul]
  have h := diracPauliBlock_largeComponent (A := ℂ) 3 1 0 2 ![0, 0, 4] 0 ![2, 0] ![1, 0]
    ((1 / 8 : ℂ) • 1) (by simpa using hEig) (by simpa using hInv)
  refine ⟨?_, ?_, (pauliDot_eq_zero_iff _).not.mpr ?_, ?_⟩
  · intro hZero
    simpa using congrFun hZero 0
  · intro hZero
    simpa using congrFun hZero 0
  · intro hZero
    simpa using congrFun hZero 2
  · refine ⟨by simpa using h.1, ?_⟩
    have hScalar : scalar (Fin 2) (2 : ℂ) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, smul_eq_mul]
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, smul_eq_mul, mul_one,
      zero_mul, sub_zero, hScalar, smul_mulVec, one_mulVec, one_pow, one_smul] using h.2

/-- At `ε = −6` with the same mass and speed, the denominator has no left inverse. -/
example : ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
    R * scalar (Fin 2) (((-6 : ℂ) + 2 * (3 * (1 : ℂ)^2)) • 1 - (0 : ℂ) • 0) = 1 := by
  rintro ⟨R, h⟩
  norm_num at h

end Coelestis.Relativistic.Test
