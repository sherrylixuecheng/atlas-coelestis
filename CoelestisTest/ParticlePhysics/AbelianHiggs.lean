import Coelestis.ParticlePhysics.AbelianHiggs

/-!
# Tests for PP-08 · Higgs mechanism in the abelian Higgs model

1. **The hypotheses can hold together**: `λ = 1 > 0` and the vacuum point `φ = (v + 0)/√2` with
   `v = 2` satisfy the vacuum condition, so `higgsPotential_isMinOn_iff` gives a genuine minimum.
2. **Known answer (gauge boson)**: for `e = 3`, `v = 2` the gauge-boson mass is `m_A = 6`, and at the
   vacuum with `A = (1, 0, 0, 0)` the kinetic term `½ m_A² A·A` equals `18`.
3. **Known answer (Higgs)**: for `λ = 1/8`, `v = 2`, `m_h² = 1`; at `h = 2` the potential equals
   `λ ((v + h)²/2 − v²/2)² = (1/8)(8 − 2)² = 9/2`.
4. **Known answer (sign)**: `m_A` is `|e v|`, so `e = −3`, `v = 2` also gives `6`.
5. **Unitary gauge, hypotheses hold**: the nowhere-zero smooth field `φ = e^{i x⁰}` satisfies the
   hypotheses of `exists_unitaryGauge`.
6. **Known answer (momentum)**: for `∂_0 A_1 = 1` and all other `∂_μ A_ν = 0`, `F_{01} = 1`,
   `F^{01} = η^{00}η^{11}F_{01} = −1`, so `∂L/∂(∂_0 A_1) = 1`.
7. **Known answer (current)**: for `e = 3`, `v = 2`, `h = 0`, `A = (1, 0, 0, 0)`,
   `∂L/∂A_0 = e²v²A^0 = 36`.
8. **Known answer (Proca)**: a constant potential solves the massless equation; the constant
   `A = (1, 0, 0, 0)` does not solve the Proca equation with `m = 6`, nor the vacuum gauge-field
   equation with `e = 3`, `v = 2`.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics

/-- Test 1: λ > 0 and the unitary-gauge vacuum lies on the vacuum circle, so it minimizes `V`. -/
example : IsMinOn (higgsPotential 1 2) Set.univ (unitaryField 2 0) :=
  (higgsPotential_isMinOn_iff one_pos 2 _).2 (normSq_unitaryField_zero 2)

/-- Test 2: `m_A = e v = 6` for `e = 3`, `v = 2`. -/
example : gaugeBosonMass 3 2 = 6 := by
  rw [gaugeBosonMass_of_nonneg (by norm_num) (by norm_num)]; norm_num

/-- Test 2: at the vacuum with `A = (1, 0, 0, 0)` the kinetic term is `½ (e v)² = 18`. -/
example : kineticTerm 3 (unitaryField 2 0) (unitaryFieldDeriv 0)
    (fun μ => if μ = Sum.inl 0 then 1 else 0) = 18 := by
  rw [kineticTerm_unitary, minkowskiDot_expand, minkowskiDot_expand]
  norm_num

/-- Test 3: `m_h² = 2 λ v² = 1` for `λ = 1/8`, `v = 2`. -/
example : higgsMassSq (1 / 8) 2 = 1 := by norm_num [higgsMassSq]

/-- Test 3: `V((2 + 2)/√2) = 9/2` for `λ = 1/8`, `v = 2`, both from the definition and from the
expansion `λ v² h² + λ v h³ + λ h⁴/4 = 2 + 2 + 1/2`. -/
example : higgsPotential (1 / 8) 2 (unitaryField 2 2) = 9 / 2 := by
  rw [(higgsPotential_unitary _ _ _).1]; norm_num

example : higgsPotential (1 / 8) 2 (((4 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) = 9 / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [higgsPotential, Complex.normSq_ofReal, ← sq, div_pow, hs]; norm_num

/-- Test 4: the mass is `|e v|`, so a negative charge gives the same mass. -/
example : gaugeBosonMass (-3) 2 = 6 := by norm_num [gaugeBosonMass, abs_of_nonneg]

-- ==== appended: R-PP08 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Test 5: `φ = e^{i x⁰}` is smooth and nowhere zero, so the unitary gauge exists for it. -/
example : ∃ ρ θ : (Fin 1 ⊕ Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 ρ ∧ ContDiff ℝ 1 θ ∧ (∀ x, 0 < ρ x) ∧
    (∀ x, Complex.exp (x (Sum.inl 0) * Complex.I) =
      Complex.exp (θ x * Complex.I) * unitaryField 2 (ρ x - 2)) ∧
    ∀ x, kineticTerm 3 (Complex.exp (x (Sum.inl 0) * Complex.I))
        (spacetimePartial (fun y => Complex.exp (y (Sum.inl 0) * Complex.I)) x) 0 =
      kineticTerm 3 (unitaryField 2 (ρ x - 2)) (unitaryFieldDeriv (spacetimePartial ρ x))
        (fun μ => (0 : Fin 1 ⊕ Fin 3 → ℝ) μ - spacetimePartial θ x μ / 3) := by
  refine exists_unitaryGauge one_ne_zero (by norm_num) 2 ?_ (fun _ => Complex.exp_ne_zero _)
    (fun _ => 0)
  have h1 : ContDiff ℝ 1 (fun y : Fin 1 ⊕ Fin 3 → ℝ => ((y (Sum.inl 0) : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 3 => ℝ) (Sum.inl 0)).contDiff).mul contDiff_const
  exact Complex.contDiff_exp.comp h1

/-- Test 6: `∂L/∂(∂_0 A_1) = −F^{01} = 1` for `∂_0 A_1 = 1`. -/
example : lagrangianPartialDA 3 1 2 0 0 0
    (fun μ ν => if μ = Sum.inl 0 ∧ ν = Sum.inr 0 then 1 else 0) (Sum.inl 0) (Sum.inr 0) = 1 := by
  rw [lagrangianPartialDA_eq, raisedFieldStrength_eq]
  simp [fieldStrength]

/-- Test 7: `∂L/∂A_0 = e² v² A^0 = 36` for `e = 3`, `v = 2`, `h = 0`, `A = (1, 0, 0, 0)`. -/
example : lagrangianPartialA 3 1 2 (unitaryField 2 0) (unitaryFieldDeriv 0)
    (fun μ => if μ = Sum.inl 0 then 1 else 0) 0 (Sum.inl 0) = 36 := by
  rw [lagrangianPartialA_unitary, raiseIndex_eq]
  simp
  norm_num

/-- Test 8: a constant potential solves the massless (Maxwell) equation. -/
example (c : Fin 1 ⊕ Fin 3 → ℝ) : procaEquation 0 (fun _ => c) := by
  intro x ν
  simp [spacetimePartial, gaugeGradient, raisedFieldStrength, fieldStrength]

/-- Test 8: the constant `A = (1, 0, 0, 0)` is not a solution with mass `m = 6`, so the vacuum
gauge-field equation with `e = 3`, `v = 2` (`m_A = 6`) fails for it. -/
example : ¬ gaugeFieldEulerLagrange 3 1 2 (fun _ => 0)
    (fun _ μ => if μ = Sum.inl 0 then 1 else 0) := by
  rw [gaugeFieldEulerLagrange_vacuum_iff_proca]
  intro H
  have h := H 0 (Sum.inl 0)
  rw [raiseIndex_eq, gaugeBosonMass_of_nonneg (by norm_num) (by norm_num)] at h
  simp [spacetimePartial, gaugeGradient, raisedFieldStrength, fieldStrength,
    minkowskiMatrix.as_diagonal, Matrix.diagonal_apply] at h

end Coelestis.ParticlePhysics.Test
