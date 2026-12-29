import Coelestis.CriticalPhenomena.IsingWalshMajoranaBridge

/-! # CP-05 · The two-site vacuum and the occupied single-site character -/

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

example : isingWalshComplexBond 1 0 (fun _ => 1) (fun _ => 0) = 1 := by
  simp [isingWalshComplexBond, isingWalshBond, isingWalshFock, isingWalshToggle,
    funext_iff, Fin.forall_fin_two]
  change (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) = 1
  decide

example : (isingWalsh 0 (isingWalshFock 1 (fun _ => 1)) (isingRowFlip (fun _ => true)) : ℂ) =
    -1 := by
  rw [ising_walsh_flip_parity]
  simp [parity, paritySign, bitSign, isingWalsh, isingWalshFock,
    CondensedMatter.IsingModel.spin]
