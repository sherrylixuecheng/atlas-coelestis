import Coelestis.CondensedMatter.SpinHalfSymmetricCasimir

open Coelestis.CondensedMatter

-- Unlike an all-up witness, this state is supported on the mixed-spin
-- fiber. Symmetry of the two one-down amplitudes gives spin one.
example :
    let v : Config 2 → ℂ := fun s => if s 0 = s 1 then 0 else 1
    totalSpinSq v = (2 : ℂ) • v := by
  intro v
  have h (i j : Fin 2) : swapOp i j v = v := by
    funext s
    fin_cases i <;> fin_cases j <;>
      simp [swapOp, v, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, eq_comm]
  convert spin_half_symmetric_casimir v h using 1 <;> norm_num
