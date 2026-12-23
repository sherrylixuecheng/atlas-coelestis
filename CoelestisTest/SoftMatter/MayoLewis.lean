import Coelestis.SoftMatter.MayoLewis
import Mathlib.Tactic.NormNum

/-!
# Tests for PS-18 · Mayo–Lewis copolymer composition equation

1. **The hypotheses can hold together** (the statements are not vacuous): `k₁₁ = 2`, `k₁₂ = 1`,
   `k₂₁ = 1`, `k₂₂ = 3`, `R₁ = 2`, `R₂ = 4`, `[M₁] = 1`, `[M₂] = 2` are positive and satisfy the
   steady state `k₁₂R₁[M₂] = 4 = k₂₁R₂[M₁]`; `r₁ = 1/5`, `r₂ = 3/5` (both below 1) and `r₁ = 2`,
   `r₂ = 3` (both above 1) satisfy the azeotrope hypotheses; `r₁ = 2`, `r₂ = 1/2` is ideal.
2. **Known answers**:
   * from the definitions, the consumption rates at that point are `8` and `28`, ratio `2/7`, and
     `mayoLewisRatio 2 3 1 2 = 1·4/(2·7) = 2/7`; the theorem PS-18.1 gives the same value;
   * copolymer fraction `8/36 = 2/9`, and `F₁(r₁ = 2, r₂ = 3; f₁ = 1/3) = (4/9)/(18/9) = 2/9`;
   * azeotropes: `(1 − 3/5)/(2 − 1/5 − 3/5) = 1/3` with `F₁(1/3) = (11/45)/(33/45) = 1/3`;
     `(1 − 3)/(2 − 2 − 3) = 2/3` with `F₁(2/3) = (10/9)/(15/9) = 2/3`;
   * ideal case: `mayoLewisRatio 2 (1/2) 1 1 = 3/(3/2) = 2 = r₁[M₁]/[M₂]`.
-/

namespace Coelestis.SoftMatter.MayoLewisTest

open Coelestis.SoftMatter

/-- Non-vacuity: the hypotheses of PS-18.1 and PS-18.2 hold together. -/
private theorem terminal_hypotheses_satisfiable : ∃ k11 k12 k21 k22 R1 R2 M1 M2 : ℝ,
    0 < k11 ∧ 0 < k12 ∧ 0 < k21 ∧ 0 < k22 ∧ 0 < R1 ∧ 0 < R2 ∧ 0 < M1 ∧ 0 < M2 ∧
      k12 * R1 * M2 = k21 * R2 * M1 :=
  ⟨2, 1, 1, 3, 2, 4, 1, 2, by norm_num⟩

/-- Known answer from the definitions: rates `8` and `28`, ratio `2/7`. -/
private theorem rate_ratio_example :
    monomer1ConsumptionRate 2 1 2 4 1 / monomer2ConsumptionRate 1 3 2 4 2 = 2 / 7 := by
  norm_num [monomer1ConsumptionRate, monomer2ConsumptionRate]

/-- Known answer: `mayoLewisRatio 2 3 1 2 = 2/7`. -/
private theorem mayoLewisRatio_example : mayoLewisRatio 2 3 1 2 = 2 / 7 := by
  norm_num [mayoLewisRatio]

/-- PS-18.1 applied at the witness point agrees with the direct computation. -/
private theorem composition_example :
    monomer1ConsumptionRate 2 1 2 4 1 / monomer2ConsumptionRate 1 3 2 4 2 = 2 / 7 := by
  rw [mayoLewis_composition (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [mayoLewisRatio]

/-- Known answer: `F₁(r₁ = 2, r₂ = 3; 1/3, 2/3) = 2/9`. -/
private theorem copolymerFraction_example : copolymerFraction 2 3 (1 / 3) (2 / 3) = 2 / 9 := by
  norm_num [copolymerFraction]

/-- PS-18.2 applied at the witness point: copolymer fraction `8/36 = 2/9`. -/
private theorem copolymerFraction_theorem_example :
    monomer1ConsumptionRate 2 1 2 4 1 /
        (monomer1ConsumptionRate 2 1 2 4 1 + monomer2ConsumptionRate 1 3 2 4 2) = 2 / 9 := by
  rw [mayoLewis_copolymerFraction (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [copolymerFraction]

/-- Known answer: azeotrope at `f₁ = 1/3` for `r₁ = 1/5`, `r₂ = 3/5`, and it is a fixed point. -/
private theorem azeotrope_below_one_example :
    azeotropeFraction (1 / 5) (3 / 5) = 1 / 3 ∧
      copolymerFraction (1 / 5) (3 / 5) (1 / 3) (2 / 3) = 1 / 3 := by
  constructor <;> norm_num [azeotropeFraction, copolymerFraction]

/-- Known answer: azeotrope at `f₁ = 2/3` for `r₁ = 2`, `r₂ = 3`, and it is a fixed point. -/
private theorem azeotrope_above_one_example :
    azeotropeFraction 2 3 = 2 / 3 ∧ copolymerFraction 2 3 (2 / 3) (1 / 3) = 2 / 3 := by
  constructor <;> norm_num [azeotropeFraction, copolymerFraction]

/-- Non-vacuity of PS-18.5: both hypothesis branches can hold. -/
private theorem azeotropeFraction_spec_instances :
    0 < azeotropeFraction (1 / 5) (3 / 5) ∧ 0 < azeotropeFraction 2 3 :=
  ⟨(azeotropeFraction_spec (by norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)).1,
    (azeotropeFraction_spec (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)).1⟩

/-- Non-vacuity of PS-18.4: `f₁ = 1/3` is the unique azeotrope for `r₁ = 1/5`, `r₂ = 3/5`. -/
private theorem azeotrope_iff_instance :
    copolymerFraction (1 / 5) (3 / 5) (1 / 3) (1 - 1 / 3) = 1 / 3 :=
  (copolymerFraction_eq_self_iff_azeotrope (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num [azeotropeFraction])

/-- Known answer, ideal case: `mayoLewisRatio 2 (1/2) 1 1 = 2`, matching PS-18.6. -/
private theorem ideal_example :
    mayoLewisRatio 2 (1 / 2) 1 1 = 2 ∧ mayoLewisRatio 2 (1 / 2) 1 1 = 2 * 1 / 1 :=
  ⟨by norm_num [mayoLewisRatio],
    mayoLewisRatio_ideal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Coelestis.SoftMatter.MayoLewisTest
