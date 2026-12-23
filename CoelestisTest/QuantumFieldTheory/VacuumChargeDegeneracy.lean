import Coelestis.QuantumFieldTheory.VacuumChargeDegeneracy

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

example :
    ∃ j : Fin 2, j ≠ 0 ∧ (fun _ : Fin 2 => (0 : ℝ)) j = 0 := by
  refine goldstone_finite_charge_degeneracy (fun _ => 0)
    (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
    (fun i j => if i = 1 ∧ j = 0 then 1 else 0) 0 (by simp) ?_
  norm_num [Fin.sum_univ_two]

/-! Non-degenerate instance: energies `E = (0, 0, 1)` on three states with vacuum `o = 0`,
a charge `Q` acting as `σ_x` on the two-dimensional ground block (and zero on the excited
state), and an order parameter with `Φ 1 0 = 1`. The charge commutes with `H`, and
`⟨0|[Q, Φ]|0⟩ = Φ 1 0 - Φ 0 1 = 1 ≠ 0`. Known answer: the degenerate partner is state `1`,
since the excited state `2` has a different energy. -/

private def vcE : Fin 3 → ℝ := ![0, 0, 1]
private def vcQ (i j : Fin 3) : ℂ := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
private def vcΦ (i j : Fin 3) : ℂ := if i = 1 ∧ j = 0 then 1 else 0

example : ∃ j : Fin 3, j ≠ 0 ∧ vcE j = vcE 0 :=
  goldstone_finite_charge_degeneracy vcE vcQ vcΦ 0
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [vcE, vcQ])
    (by simp [vcQ, vcΦ])

-- The partner delivered by the theorem is necessarily state `1`.
example : ∃ j : Fin 3, j = 1 ∧ vcE j = vcE 0 := by
  obtain ⟨j, hj, hE⟩ := goldstone_finite_charge_degeneracy vcE vcQ vcΦ 0
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [vcE, vcQ])
    (by simp [vcQ, vcΦ])
  refine ⟨j, ?_, hE⟩
  fin_cases j <;> simp_all [vcE]

end Coelestis.QuantumFieldTheory
