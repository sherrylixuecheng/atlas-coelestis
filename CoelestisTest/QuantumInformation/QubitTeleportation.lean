import Coelestis.QuantumInformation.QubitTeleportation

/-!
# Tests for QI-23 · Quantum teleportation of a qubit

1. **The hypotheses can hold together** (the statements are not vacuous): `|0⟩` and
   `|+⟩ = (|0⟩ + |1⟩)/√2` satisfy the normalization `∑ i, ‖ψ i‖ ^ 2 = 1` used by
   `outcomeProb_eq` and `teleport_correction`.
2. **Known answers**:
   * the Bell convention: `β₀₀(0,0) = β₀₀(1,1) = 1/√2` (`Φ⁺`), and `β₁₁ = Ψ⁻` has
     `β₁₁(0,1) = 1/√2`, `β₁₁(1,0) = -1/√2`;
   * `ψ = |0⟩`, outcome `(1, 1)`: Bob's branch is `½ X Z |0⟩ = ½ |1⟩`, the outcome probability is
     `1/4`, and the corrected state is `|0⟩`;
   * `ψ = |+⟩`, outcome `(0, 1)`: Bob's normalized post-measurement state is
     `Z |+⟩ = |−⟩ = (1/√2, -1/√2)`.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

/-- The computational basis state `|0⟩`. -/
private def ket0 : Fin 2 → ℂ := ![1, 0]

/-- The state `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
private noncomputable def ketPlus : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

private lemma ket0_norm : ∑ i, ‖ket0 i‖ ^ 2 = 1 := by simp [ket0, Fin.sum_univ_two]

private lemma ketPlus_norm : ∑ i, ‖ketPlus i‖ ^ 2 = 1 := by
  have h : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [ketPlus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h]
  norm_num

/-- Test 1: the normalization hypothesis is satisfiable, by `|0⟩` and by `|+⟩`. -/
example : ∃ ψ ψ' : Fin 2 → ℂ, (∑ i, ‖ψ i‖ ^ 2 = 1) ∧ (∑ i, ‖ψ' i‖ ^ 2 = 1) ∧ ψ ≠ ψ' :=
  ⟨ket0, ketPlus, ket0_norm, ketPlus_norm, by
    intro h
    have h1 := congrFun h 1
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    simp [ket0, ketPlus] at h1
    exact h2 h1.symm⟩

/-- Known answer: `β₀₀ = Φ⁺` has amplitude `1/√2` on `|00⟩` and `|11⟩`. -/
example : bellState 0 0 (0, 0) = 1 / (Real.sqrt 2 : ℂ) ∧
    bellState 0 0 (1, 1) = 1 / (Real.sqrt 2 : ℂ) ∧ bellState 0 0 (0, 1) = 0 := by
  simp [bellState]

/-- Known answer: `β₁₁ = Ψ⁻ = (|01⟩ − |10⟩)/√2`. -/
example : bellState 1 1 (0, 1) = 1 / (Real.sqrt 2 : ℂ) ∧
    bellState 1 1 (1, 0) = -1 / (Real.sqrt 2 : ℂ) ∧ bellState 1 1 (0, 0) = 0 := by
  refine ⟨by simp [bellState], ?_, by simp [bellState]⟩
  simp [bellState]

/-- Known answer: for `ψ = |0⟩` and outcome `(1, 1)` Bob holds `½ X Z |0⟩ = ½ |1⟩`. -/
example : bobBranch ket0 1 1 = ![0, 1 / 2] := by
  rw [bobBranch_eq]
  funext b
  fin_cases b <;> simp [ket0, teleX, teleZ]

/-- Known answer: for `ψ = |0⟩` the outcome `(1, 1)` has probability `1/4` and the corrected
state is `|0⟩`. -/
example : outcomeProb ket0 1 1 = 1 / 4 ∧
    (teleZ ^ 1 * teleX ^ 1) *ᵥ bobPostState ket0 1 1 = ket0 :=
  ⟨outcomeProb_eq ket0 ket0_norm 1 1, (teleport_correction ket0 ket0_norm 1 1).2⟩

/-- Known answer: for `ψ = |+⟩` and outcome `(0, 1)` Bob's post-measurement state is
`Z |+⟩ = |−⟩`. -/
example : bobPostState ketPlus 0 1 = ![1 / (Real.sqrt 2 : ℂ), -1 / (Real.sqrt 2 : ℂ)] := by
  rw [(teleport_correction ketPlus ketPlus_norm 0 1).1]
  funext b
  fin_cases b <;> simp [ketPlus, teleX, teleZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, neg_div]

end Coelestis.QuantumInformation.Test
