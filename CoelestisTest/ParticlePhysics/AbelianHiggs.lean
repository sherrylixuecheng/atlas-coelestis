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

end Coelestis.ParticlePhysics.Test
