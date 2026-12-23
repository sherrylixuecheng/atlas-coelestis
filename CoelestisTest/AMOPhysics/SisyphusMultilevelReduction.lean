import Coelestis.AMOPhysics.SisyphusMultilevelReduction

/-! AM-23 · Checks of the J = 1/2 → 3/2 coupling table and of the multilevel reduction:
branching and line-strength sum rules, a witness that the elimination hypotheses
hold together, and known rates, shifts and the stationary lin ⊥ lin polarization. -/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex ComplexConjugate

/-- Each excited sublevel decays with total branching ratio 1. -/
example (e : Fin 4) :
    trace (sisyphusRecycle (Matrix.single e e 1)) = 1 := by
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  have hpi : (starRingEnd ℂ) (sisyphusPiCG : ℂ) = sisyphusPiCG := conj_ofReal _
  fin_cases e <;>
    simp [sisyphusRecycle, trace, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
      sisyphusCGPlus, sisyphusCGMinus, sisyphusCGPi, hw, hpi, Matrix.single_apply] <;>
    linear_combination sisyphusWeakCG_sq + sisyphusPiCG_sq

/-- Total line strength of each ground sublevel is (2J_e + 1)/(2J_g + 1) = 2. -/
example :
    sisyphusCGPlusᴴ * sisyphusCGPlus + sisyphusCGMinusᴴ * sisyphusCGMinus +
      sisyphusCGPiᴴ * sisyphusCGPi = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  have hpi : (starRingEnd ℂ) (sisyphusPiCG : ℂ) = sisyphusPiCG := conj_ofReal _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
      sisyphusCGPlus, sisyphusCGMinus, sisyphusCGPi, hw, hpi] <;>
    linear_combination sisyphusWeakCG_sq + sisyphusPiCG_sq

/-- Non-vacuity: for any Hermitian ground state the eliminated coherence and excited
state satisfy both steady-state hypotheses together. -/
example (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix (Fin 4) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρᴴ = ρ) :
    let ρeg := ((Ω / 2 : ℂ) / ((δ : ℂ) + I * (Γ / 2 : ℂ))) • (V * ρ)
    let ρee := (sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)
    ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ) ∧
      (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ) := by
  intro ρeg ρee
  have hne : ((δ : ℂ) + I * (Γ / 2 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ) := by
    simp only [ρeg, smul_smul]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
  refine ⟨hCoh, ?_⟩
  obtain ⟨z, hρeg, hs, hsc⟩ := sisyphus_coherence_solution Γ δ Ω hΓ V ρ ρeg hCoh
  rw [hρeg, conjTranspose_smul, conjTranspose_mul, hρ, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, ← sub_smul, smul_smul]
  simp only [smul_smul]
  congr 1
  linear_combination I * hsc - I * hs + ((sisyphusKappa Γ δ Ω : ℂ) * Γ) * I_sq

/-- Known answer: on resonance with Γ = 2, Ω = 1, κ = 1/4 and a pure σ⁺ field gives
the rate 1/9 into m = +1/2 and none out of it. -/
example : sisyphusRateUp 2 0 1 1 = 1 / 9 ∧ sisyphusRateDown 2 0 1 0 = 0 := by
  norm_num [sisyphusRateUp, sisyphusRateDown, sisyphusKappa]

/-- Known answer: δ = −1, Γ = 2, Ω = 2 gives κ = 1/2; for a pure σ⁺ field the strong-line
shift is −1/2 and the weak-line shift is −1/6. -/
example : sisyphusShiftUp 2 (-1) 2 1 0 = -1 / 2 ∧ sisyphusShiftDown 2 (-1) 2 1 0 = -1 / 6 := by
  norm_num [sisyphusShiftUp, sisyphusShiftDown, sisyphusKappa]

/-- Known answer: in lin ⊥ lin the populations (1 ± cos θ)/2 make the rate law stationary,
so the local polarization is cos θ, as in `SisyphusPopulationLag`. -/
example (Γ δ Ω θ : ℝ) (a b : ℂ)
    (ha : normSq a = (1 + Real.cos θ) / 2) (hb : normSq b = (1 - Real.cos θ) / 2) :
    sisyphusRateUp Γ δ Ω a * ((1 - Real.cos θ) / 2) -
      sisyphusRateDown Γ δ Ω b * ((1 + Real.cos θ) / 2) = 0 := by
  obtain ⟨hu, hd, -⟩ := sisyphus_linperp_rates_shifts Γ δ Ω θ a b ha hb
  rw [hu, hd]; ring

end Coelestis.AMOPhysics
