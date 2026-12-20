import Coelestis.SpecialRelativity.LorentzAlgebraCommutators

/-!
# Tests for the so(1,3) commutation relations (SR-08 extension)

* Known answers: values of the Levi-Civita symbol and single entries of `J_z` and `K_x` that
  fix the sign conventions.
* Specializations: `[K_x, K_y] = -J_z` (two boosts give a rotation, with the Lorentzian minus
  sign) and `[J_x, K_y] = K_z`.
* Non-vacuity of the spanning statement on a concrete algebra element.
-/

set_option autoImplicit false

open Matrix Coelestis.SpecialRelativity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Known answer: `ε_012 = 1`. -/
example : leviCivita3 0 1 2 = 1 := by simp [leviCivita3]

/-- Known answer: `ε_102 = -1`. -/
example : leviCivita3 1 0 2 = -1 := by simp [leviCivita3]

/-- Known answer: `ε` vanishes on a repeated index. -/
example : leviCivita3 0 0 2 = 0 := by simp [leviCivita3]

/-- Known answer: `(J_z)_{xy} = -1`, so `exp (θ J_z)` turns `x` towards `y`. -/
example : rotationGen 2 (Sum.inr 0) (Sum.inr 1) = -1 := by simp [rotationGen, leviCivita3]

/-- Known answer: `(K_x)_{tx} = 1`. -/
example : boostGen 0 (Sum.inl 0) (Sum.inr 0) = 1 := by simp [boostGen]

/-- Specialization: `[K_x, K_y] = -J_z`. -/
example : ⁅boost 0, boost 1⁆ = -rotation 2 := by
  rw [lie_boost_boost]
  simp [Fin.sum_univ_three, leviCivita3]

/-- Specialization: `[J_x, K_y] = K_z`. -/
example : ⁅rotation 0, boost 1⁆ = boost 2 := by
  rw [lie_rotation_boost]
  simp [Fin.sum_univ_three, leviCivita3]

/-- Non-vacuity of the spanning statement: it applies to the element `[K_x, K_y]`. -/
example : ∃ α β : Fin 3 → ℝ,
    ⁅boost 0, boost 1⁆ = ∑ i, α i • rotation i + ∑ i, β i • boost i :=
  exists_eq_sum_rotation_boost _
