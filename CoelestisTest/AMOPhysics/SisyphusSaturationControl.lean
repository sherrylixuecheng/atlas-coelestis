import Coelestis.AMOPhysics.SisyphusSaturationControl

/-! AM-23 · Checks of the saturation-error control of the multilevel elimination:
a saturated witness (pure σ⁺ drive on the closed m = +1/2 → m' = +3/2 cycle with
Γ = 2, δ = 0, Ω = 2, so κ = 1) satisfying the exact stationary equations together,
the known exact excited population 1/2 (the lowest-order value would be κ = 1), and
known norms of the coupling. -/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex ComplexConjugate

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- κ = Ω² / (Γ² + 4δ²) = 1 at Γ = 2, δ = 0, Ω = 2. -/
example : sisyphusKappa 2 0 2 = 1 := by norm_num [sisyphusKappa]

/-- Known answer: `‖C₊‖² = 4/3`, so a pure σ⁺ coupling of unit amplitude has squared
Frobenius norm 4/3. -/
example : ‖sisyphusCoupling 1 0‖ ^ 2 = 4 / 3 := by
  rw [sisyphus_coupling_norm_sq]; simp

/-- Exact saturated coherence `ρ_eg = −i/2` on the cycling transition. -/
private noncomputable def satWitnessEg : Matrix (Fin 4) (Fin 2) ℂ := Matrix.single 0 0 (-I / 2)

/-- Exact saturated excited population `1/2` (the AM-43 lowest order value is `κ = 1`). -/
private noncomputable def satWitnessEe : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 0 (1 / 2)

private lemma satWitness_herm : satWitnessEeᴴ = satWitnessEe := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [satWitnessEe, conjTranspose_apply]

private lemma satWitness_coh :
    (((0 : ℝ) : ℂ) + I * ((2 : ℝ) / 2 : ℂ)) • satWitnessEg = (((2 : ℝ) : ℂ) / 2 : ℂ) •
      (sisyphusCoupling 1 0 * diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] -
        satWitnessEe * sisyphusCoupling 1 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, diagonal_apply] <;>
    simp [satWitnessEg, satWitnessEe, sisyphusCoupling, sisyphusCGPlus, sisyphusCGMinus]
  linear_combination (-1 / 2 : ℂ) * I_sq

private lemma satWitness_exc :
    ((2 : ℝ) : ℂ) • satWitnessEe = -(I * (((2 : ℝ) : ℂ) / 2 : ℂ)) •
      (sisyphusCoupling 1 0 * satWitnessEgᴴ - satWitnessEg * (sisyphusCoupling 1 0)ᴴ) := by
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, conjTranspose_apply] <;>
    simp [satWitnessEg, satWitnessEe, sisyphusCoupling, sisyphusCGPlus, sisyphusCGMinus, hw]
  linear_combination I_sq

/-- The exact stationary equations hold together for the saturated witness, so the
relative-error theorem applies to it. -/
example :
    ‖sisyphusGroundDrift 2 2 (sisyphusCoupling 1 0) satWitnessEg satWitnessEe -
        diagonal ![((sisyphusRateUp 2 0 2 1 * 0 - sisyphusRateDown 2 0 2 0 * 1 : ℝ) : ℂ),
          ((sisyphusRateDown 2 0 2 0 * 1 - sisyphusRateUp 2 0 2 1 * 0 : ℝ) : ℂ)]‖ ≤
      40 * sisyphusKappa 2 0 2 * (normSq 1 + normSq 0) *
        (sisyphusRateUp 2 0 2 1 + sisyphusRateDown 2 0 2 0) :=
  sisyphus_saturation_relative_error 2 0 2 (by norm_num) 1 0 1 0 (by norm_num) le_rfl
    (by norm_num) satWitnessEg satWitnessEe satWitness_herm satWitness_coh satWitness_exc

/-- The exact deviation of the witness from the lowest-order excited state
`κ V ρ Vᴴ = single 0 0 1` is `single 0 0 (−1/2)`, a saturation effect of order one at κ = 1. -/
example : satWitnessEe - ((sisyphusKappa 2 0 2 : ℝ) : ℂ) •
    (sisyphusCoupling 1 0 * diagonal ![(1 : ℂ), 0] * (sisyphusCoupling 1 0)ᴴ) =
      Matrix.single 0 0 (-1 / 2) := by
  have hκ : sisyphusKappa 2 0 2 = 1 := by norm_num [sisyphusKappa]
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  rw [hκ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, conjTranspose_apply, diagonal_apply] <;>
    simp [satWitnessEe, sisyphusCoupling, sisyphusCGPlus, sisyphusCGMinus, hw]
  norm_num

/-- The saturation-remainder bound applies to the same saturated witness. -/
example :
    ‖sisyphusSaturationRemainder 2 0 2 (sisyphusCoupling 1 0)
        (diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)]) satWitnessEe‖ ≤
      80 / 9 * 2 * sisyphusKappa 2 0 2 ^ 2 * (normSq 1 + normSq 0) ^ 2 *
        ‖(diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
  sisyphus_saturation_remainder_bound 2 0 2 (by norm_num) 1 0 1 0 satWitnessEg satWitnessEe
    satWitness_herm satWitness_coh satWitness_exc

/-- Known answer: without drive (`Ω = 0`, so `κ = 0`) and with an empty excited manifold the
saturation remainder vanishes. -/
example (V : Matrix (Fin 4) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    sisyphusSaturationRemainder 2 0 0 V ρ 0 = 0 := by
  simp [sisyphusSaturationRemainder, sisyphusKappa, sisyphusRecycle]

/-- Spontaneous-emission recycling is bounded by 4 in the Frobenius norm. -/
example (X : Matrix (Fin 4) (Fin 4) ℂ) : ‖sisyphusRecycle X‖ ≤ 4 * ‖X‖ :=
  sisyphus_recycle_norm_le X

end Coelestis.AMOPhysics
