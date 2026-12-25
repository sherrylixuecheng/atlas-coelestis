import Coelestis.CondensedMatter.LiebMattisSpinRepresentation

/-!
CD-22 · Checks of the spin-S representation.

Known answers: for spin one-half (`d = 2`) `S⁺` has the single entry `1` and `S^z` the top
entry `1/2`; for spin one (`d = 3`) the top raising entry is `√2`. The commutator at `d = 2`
evaluated at the top state gives `2 · S^z = 1`.
-/

set_option autoImplicit false
open Matrix Coelestis.CondensedMatter

example : spinPlus 2 0 1 = 1 := by
  simp [spinPlus]
  norm_num

example : spinZ 2 0 0 = 1 / 2 := by
  simp [spinZ]
  norm_num

example : spinPlus 3 0 1 = Real.sqrt 2 := by
  simp [spinPlus]
  norm_num

-- The su(2) commutator on spin one-half at the top state: `(S⁺S⁻ - S⁻S⁺)₀₀ = 2 · 1/2`.
example : (spinPlus 2 * spinMinus 2 - spinMinus 2 * spinPlus 2) 0 0 = 1 := by
  rw [spin_plus_minus_commutator, Matrix.smul_apply]
  simp [spinZ]
  norm_num

-- Casimir of spin one: `S(S + 1) = 2`.
example : (spinMinus 3 * spinPlus 3 + spinZ 3 * (spinZ 3 + 1)) 1 1 = 2 := by
  rw [spin_casimir, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  norm_num
