import Coelestis.Relativistic.DouglasKrollHess
import CoelestisTest.Relativistic.X2CDecoupling

/-!
# Tests for RQ-09 · Douglas–Kroll–Hess decoupling, second order

1. **The hypotheses of the DKH2 theorem can hold together**, with a nonzero coupling: the
   `2 × 2` real model `β = diag(1, −1)`, `E = 1`, `E₁ = 0`, `O₁ = [[0, 1], [1, 0]]` (so
   `βE + t O₁` has exact eigenvalues `±√(1 + t²)`). The first-order generator from
   `dkhGenerator` is `W₁ = [[0, ½], [−½, 0]]`; `U₁ = exp(t W₁)`, `U₂ = 1`, `W₂ = 0`.
2. **Known answer** for this model: `H_DKH2 = diag(3/2, −3/2)`, i.e. `±(1 + t²/2)` at `t = 1`, the
   second-order Taylor polynomial of the exact `±√(1 + t²)`; the exact two-component (X2C)
   answer `±√2` differs at fourth order, which is the sense in which DKH approximates X2C.
3. **Known answers** for parametrizations: the exponential coefficients satisfy
   `a₀ = a₁ = 1`, `a₂ = ½`, so `exp` is unitary at order `t²` for the model generator; the
   square-root hypotheses hold for `W = 0`, `S = 1`.
4. **The X2C link applies to the X2C unitary itself**: for `D = [[0, 1], [1, 0]]` and `X = 1`
   (RQ-10 tests), `U = (x2cUnitary X)ᴴ` satisfies `Uᴴ [1; 0] = [1; X] R`, so the electronic block of
   `U D Uᴴ` has spectrum `{1}`.
5. **Free step known answer**: `β` itself is even, so its odd part vanishes.
-/

namespace Coelestis.Relativistic.DKHTest

open Matrix

/-- `β = diag(1, −1)`. -/
private abbrev β₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
/-- `O₁ = [[0, 1], [1, 0]]`. -/
private abbrev O₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
/-- `E = diag(1, 1)`. -/
private abbrev E₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
/-- The first-order generator `W₁ = (β O₁)_{ij} / (e_i + e_j)`. -/
private noncomputable abbrev W₂ : Matrix (Fin 2) (Fin 2) ℝ := dkhGenerator ![1, 1] (β₂ * O₂)

private theorem s_pm : ∀ i, (![1, -1] : Fin 2 → ℝ) i = 1 ∨ (![1, -1] : Fin 2 → ℝ) i = -1 := by
  intro i; fin_cases i <;> simp

private theorem e_pos : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> simp

private theorem O₂_odd : IsBetaOdd β₂ O₂ := by
  unfold IsBetaOdd
  ext i j
  simp only [Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp

private theorem O₂_herm : O₂.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Known answer: `W₁ = [[0, ½], [−½, 0]]`. -/
private theorem W₂_eq : W₂ = !![0, 1 / 2; -1 / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W₂, dkhGenerator, β₂, O₂]

private theorem W₂_spec :
    IsBetaOdd β₂ W₂ ∧ star W₂ = -W₂ ∧ W₂ * (β₂ * E₂) - (β₂ * E₂) * W₂ = -O₂ := by
  have h := dkhGenerator_spec (𝕜 := ℝ) ![1, -1] ![1, 1] s_pm e_pos O₂
  have hβ : (diagonal fun i => ((![1, -1] : Fin 2 → ℝ) i : ℝ)) = β₂ := rfl
  have hE : (diagonal fun i => ((![1, 1] : Fin 2 → ℝ) i : ℝ)) = E₂ := rfl
  simp only [hβ, hE, RCLike.ofReal_real_eq_id, id] at h
  exact h O₂_odd O₂_herm

private theorem E₂_even : IsBetaEven β₂ E₂ := by
  unfold IsBetaEven; simp [E₂, β₂, diagonal_mul_diagonal, mul_comm]

/-- Test 1: all hypotheses of `dkh2_decoupling` hold for the `2 × 2` model. -/
private theorem dkh2_model :
    PowerSeries.coeff 0 ((1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) *
          (dkhExp W₂ * dkhStartHamiltonian β₂ E₂ 0 O₂ * psAdjoint (dkhExp W₂)) * psAdjoint 1) =
        β₂ * E₂ ∧
      PowerSeries.coeff 1 ((1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) *
          (dkhExp W₂ * dkhStartHamiltonian β₂ E₂ 0 O₂ * psAdjoint (dkhExp W₂)) * psAdjoint 1) =
        0 ∧
      PowerSeries.coeff 2 ((1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) *
          (dkhExp W₂ * dkhStartHamiltonian β₂ E₂ 0 O₂ * psAdjoint (dkhExp W₂)) * psAdjoint 1) =
        (1 / 2 : ℝ) • (W₂ * O₂ - O₂ * W₂) ∧
      IsBetaEven β₂ (β₂ * E₂) ∧ IsBetaEven β₂ 0 ∧
      IsBetaEven β₂ ((1 / 2 : ℝ) • (W₂ * O₂ - O₂ * W₂)) ∧
      β₂ * E₂ + 0 + (1 / 2 : ℝ) • (W₂ * O₂ - O₂ * W₂) = dkh2Hamiltonian β₂ E₂ 0 O₂ W₂ := by
  obtain ⟨hWodd, hWadj, hCond⟩ := W₂_spec
  obtain ⟨h0, h1, h2⟩ := dkhExp_coeff W₂
  refine dkh2_decoupling β₂ E₂ 0 O₂ W₂ 0 (dkhExp W₂) 1 E₂_even
    (by unfold IsBetaEven; simp) O₂_odd hWodd hWadj (by simp) h0 h1 h2
    PowerSeries.coeff_zero_one ?_ ?_ hCond (by simp)
  · rw [PowerSeries.coeff_one]; simp
  · rw [PowerSeries.coeff_one]; simp

/-- Test 2: known answer `H_DKH2 = diag(3/2, −3/2)` for the model (exact: `±√2`). -/
private theorem dkh2_model_value : dkh2Hamiltonian β₂ E₂ 0 O₂ W₂ = !![3 / 2, 0; 0, -3 / 2] := by
  rw [dkh2Hamiltonian, W₂_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [β₂, E₂, O₂]

/-- Test 3a: exponential coefficients `a₀ = a₁ = 1`, `a₂ = ½`. -/
example : ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ = 1 ∧ ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ = 1 ∧
    ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
  norm_num [Nat.factorial]

/-- Test 3b: by `dkhParam_unitary_coeff_two_iff`, the exponential satisfies unitarity at
order `t²` for the model generator (`W₁² = −¼ ≠ 0`). -/
example : PowerSeries.coeff 2 (dkhExp W₂ * psAdjoint (dkhExp W₂)) = 0 := by
  have hW2 : W₂ * W₂ ≠ 0 := by
    rw [W₂_eq]; intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  exact ((dkhParam_unitary_coeff_two_iff _ W₂ (by norm_num) (by norm_num) W₂_spec.2.1
    hW2).2.2).2 (by norm_num [Nat.factorial])

/-- Test 3c: the square-root hypotheses hold for `W = 0`, `S = 1`. -/
example : PowerSeries.coeff 0 (1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
    psAdjoint (1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
    Commute (1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) (PowerSeries.C 0) ∧
    (1 : PowerSeries (Matrix (Fin 2) (Fin 2) ℝ)) * 1 =
      1 + PowerSeries.C ((0 : Matrix (Fin 2) (Fin 2) ℝ) * 0) * PowerSeries.X ^ 2 := by
  refine ⟨PowerSeries.coeff_zero_one, ?_, Commute.one_left _, by simp⟩
  ext k : 1
  simp only [psAdjoint, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs <;> simp only [star_one, star_zero]

/-- `1 × 1` matrix `1`, as in the RQ-10 tests. -/
private abbrev one₁ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Test 4: the X2C unitary itself satisfies the hypothesis of the X2C link. -/
private theorem x2c_column : (x2cUnitary one₁)ᴴᴴ * fromRows 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) =
    fromRows 1 one₁ * x2cRenorm one₁ := by
  rw [conjTranspose_conjTranspose, x2cUnitary, fromBlocks_mul_fromRows]
  simp [fromRows_mul]

example : spectrum ℝ (toBlocks₁₁ ((x2cUnitary one₁)ᴴ *
      fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) one₁ one₁ᴴ 0 * (x2cUnitary one₁)ᴴᴴ)) = {1} := by
  have hU : (x2cUnitary one₁)ᴴ ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℝ :=
    Unitary.star_mem (x2cUnitary_mem_unitaryGroup one₁)
  rw [dkh_exact_spectrum_eq_x2c 0 one₁ 0 one₁ _ hU _ x2c_column,
    X2CTest.x2cUpper_example, ← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)),
    spectrum.scalar_eq]

/-- Test 5: `β` is even, so its odd part vanishes. -/
example : betaOddPart diracBeta diracBeta = 0 := by
  rw [betaOddPart, diracBeta_mul_self, Matrix.one_mul, sub_self, smul_zero]

end Coelestis.Relativistic.DKHTest
