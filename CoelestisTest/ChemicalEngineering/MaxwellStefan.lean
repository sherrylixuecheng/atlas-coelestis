import Coelestis.ChemicalEngineering.MaxwellStefan

/-!
# Tests for the Maxwell–Stefan module (proposed extension of CE-06)

1. **Non-vacuity**: the ternary data `x = (1/5, 3/10, 1/2)`, `c_t = 1`, `Đ₁₂ = 1`, `Đ₁₃ = 2`,
   `Đ₂₃ = 4` and `d = (13/100, −41/100, 7/25)` satisfy every hypothesis of
   `msOperator_existsUnique` at once.
2. **Known answer, ternary**: at these inputs the unique molar-average flux is
   `J = (−22/475, 949/950, −181/190) ≈ (−0.046316, 0.998947, −0.952632)`, the exact rational form
   of the floating-point answer in gap audit F §3.3. `L J = d` is checked by direct evaluation.
3. **Kernel**: `L x = 0` at the same data.
4. **Known answer, binary**: `x = (2/5, 3/5)`, `Đ₁₂ = 3`, `c_t = 1`, `d₁ = 1/4` gives
   `J₁ = −3/4 = −c_t Đ₁₂ d₁`.

Catalogue id: CE-?? (proposed extension of CE-06; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.MaxwellStefanTest

open Coelestis.ChemicalEngineering

/-- Ternary mole fractions `(1/5, 3/10, 1/2)`. -/
private noncomputable def x3 : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]

/-- Ternary Maxwell–Stefan diffusivities `Đ₁₂ = 1`, `Đ₁₃ = 2`, `Đ₂₃ = 4` (diagonal unused). -/
private noncomputable def D3 : Fin 3 → Fin 3 → ℝ := ![![1, 1, 2], ![1, 1, 4], ![2, 4, 1]]

/-- Ternary driving forces `(13/100, −41/100, 7/25)`, summing to zero. -/
private noncomputable def d3 : Fin 3 → ℝ := ![13 / 100, -41 / 100, 7 / 25]

/-- The exact ternary flux `(−22/475, 949/950, −181/190)`. -/
private noncomputable def J3 : Fin 3 → ℝ := ![-22 / 475, 949 / 950, -181 / 190]

private lemma x3_pos : ∀ i, 0 < x3 i := by
  intro i; fin_cases i <;> norm_num [x3]

private lemma x3_sum : ∑ i, x3 i = 1 := by
  norm_num [x3, Fin.sum_univ_three]

private lemma D3_pos : ∀ i j, i ≠ j → 0 < D3 i j := by
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [D3]

private lemma D3_symm : ∀ i j, D3 i j = D3 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [D3]

private lemma d3_sum : ∑ i, d3 i = 0 := by
  norm_num [d3, Fin.sum_univ_three]

/-- Test 1 (non-vacuity): the hypotheses of `msOperator_existsUnique` hold together. -/
example : ∃! J : Fin 3 → ℝ, ∑ i, J i = 0 ∧ msOperator 1 D3 x3 J = d3 :=
  msOperator_existsUnique x3_pos x3_sum one_pos D3_pos D3_symm d3 d3_sum

/-- Test 2 (known answer): `J3` has zero sum and solves `L J3 = d3`. -/
private lemma J3_solves : ∑ i, J3 i = 0 ∧ msOperator 1 D3 x3 J3 = d3 := by
  refine ⟨?_, ?_⟩
  · norm_num [J3, Fin.sum_univ_three]
  · funext i
    rw [msOperator_apply_eq_sum]
    fin_cases i <;> norm_num [Fin.sum_univ_three, x3, D3, J3, d3]

/-- Test 2 (known answer, uniqueness): every molar-average solution at these inputs is `J3`. -/
example (J : Fin 3 → ℝ) (hJ : ∑ i, J i = 0 ∧ msOperator 1 D3 x3 J = d3) : J = J3 :=
  (msOperator_existsUnique x3_pos x3_sum one_pos D3_pos D3_symm d3 d3_sum).unique hJ J3_solves

/-- Test 2 (decimal check): the first component is `−0.046316` to six decimals. -/
example : |J3 0 - (-0.046316)| < 1 / 1000000 := by
  norm_num [J3, abs_lt]

/-- Test 3 (kernel): `L x = 0`. -/
example : msOperator 1 D3 x3 x3 = 0 :=
  (msOperator_eq_zero_iff x3_pos one_pos D3_pos D3_symm x3).mpr ⟨1, (one_smul ℝ x3).symm⟩

/-- Test 4 (binary known answer): `x = (2/5, 3/5)`, `Đ₁₂ = 3`, `d₁ = 1/4` give `J₁ = −3/4`. -/
example (J d : Fin 2 → ℝ) (hJ : ∑ i, J i = 0)
    (hMS : msOperator 1 (fun _ _ => 3) ![2 / 5, 3 / 5] J = d) (hd : d 0 = 1 / 4) :
    J 0 = -3 / 4 := by
  have h := msOperator_binary (D := fun _ _ => 3) one_pos (by norm_num)
    (by norm_num [Fin.sum_univ_two]) hJ hMS
  rw [h, hd]; norm_num

end Coelestis.ChemicalEngineering.MaxwellStefanTest
