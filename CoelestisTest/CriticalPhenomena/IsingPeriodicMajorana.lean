import Coelestis.CriticalPhenomena.IsingPeriodicMajorana

/-! # CP-05 · Even vacuum and the sign of the closing bond at length two -/

set_option autoImplicit false
open Fermionic Matrix Coelestis.CriticalPhenomena

example : ∃ v : FockIndex 2 → ℂ, v ≠ 0 ∧ parity *ᵥ v = v := by
  let v : FockIndex 2 → ℂ := fun s => if s = 0 then 1 else 0
  refine ⟨v, fun h => ?_, ?_⟩
  · simpa [v] using congrFun h 0
  · ext s
    by_cases hs : s = 0
    · subst s
      simp [parity, Matrix.mulVec, dotProduct, v, paritySign, bitSign]
    · simp [parity, Matrix.mulVec, dotProduct, v, hs]

example : (majorana (Sum.inr (1 : Fin 2)) * majorana (Sum.inl (0 : Fin 2)))
    (fun _ => 0) (fun _ => 1) = -Complex.I := by
  rw [majorana_eq_diagonal_mul, majorana_eq_diagonal_mul,
    diagonal_mul_pauliX_mul_diagonal_mul_pauliX]
  simp only [mode, Sum.elim_inl, Sum.elim_inr, id_eq, Matrix.diagonal_mul]
  have h : flip 0 (flip 1 (fun _ => 0 : FockIndex 2)) = fun _ => 1 := by
    funext j
    fin_cases j <;> rfl
  have hx : (pauliX (1 : Fin 2) * pauliX (0 : Fin 2)) (fun _ => 0) (fun _ => 1) = 1 := by
    rw [pauliX, pauliX, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    change (if flip 0 (flip 1 (fun _ => 0 : FockIndex 2)) = (fun _ => 1) then (1 : ℂ) else 0) = 1
    simp [h]
  rw [hx]
  simp [majoranaSign, stringSign, bitSign, Fin.prod_univ_two]
