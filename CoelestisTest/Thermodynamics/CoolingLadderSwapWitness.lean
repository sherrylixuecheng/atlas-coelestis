import Coelestis.Thermodynamics.CoolingLadderSwapWitness

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Round-12 tests: the swap ladder protocol of `mo_ladder_cooling_witness`. -/

/-- Known answer: the weight displacements of the swap protocol. -/
theorem r12_shift_values :
    moLadderCoolShift (1, 0) = -1 ∧ moLadderCoolShift (0, 1) = 1 ∧
      moLadderCoolShift (0, 0) = 0 ∧ moLadderCoolShift (1, 1) = 0 := by
  simp [moLadderCoolShift]

/-- Known answer: the swap raises the system–bath energy of `|1,0⟩` by exactly one weight rung. -/
theorem r12_swap_energy :
    moJointEnergy moLadderCoolEps moLadderCoolBath (moLadderCoolSwap (1, 0)) -
      moJointEnergy moLadderCoolEps moLadderCoolBath (1, 0) = 1 := by
  simpa [moLadderCoolShift] using mo_ladder_cool_energy (1, 0)

/-- Known answer: `V_{-1}` has the single entry `⟨0,1|V_{-1}|1,0⟩ = 1`. -/
theorem r12_block_entry :
    moPermLadder moLadderCoolSwap moLadderCoolShift (-1) (0, 1) (1, 0) = 1 ∧
      moPermLadder moLadderCoolSwap moLadderCoolShift (-1) (1, 0) (1, 0) = 0 := by
  simp [moPermLadder, moLadderCoolSwap, moLadderCoolShift, Equiv.symm_swap, Equiv.swap_apply_def]

/-- Known answer: the cooling ratio. Final over initial excited population is
`e^{-1}(1 + e^{-1})/(1 + e^{-2}) < 1`, and the floor is `2 e^{-1}/(1 + e^{-1})` times the final value. -/
theorem r12_floor_over_final :
    moExcitedFloor 1 moLadderCoolBath ({0} : Finset (Fin 2))
        (Real.exp (-1) / (1 + Real.exp (-1))) 1 1 2 =
      2 * (Real.exp (-1) / (1 + Real.exp (-1))) *
        moQuantumExcited ({0} : Finset (Fin 2)) (moPartialTrace
          (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
              moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)) *
            ((moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) ⊗ₖ
              (1 : Matrix Unit Unit ℂ)) *
            (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
              moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)))ᴴ)) := by
  rw [mo_ladder_cool_final, mo_ladder_cool_floor_value]

/-- Square root of the coherent weight state. -/
noncomputable def r12A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ => 1 / 2

/-- Coherent weight state `(|0⟩ + |1⟩)(⟨0| + ⟨1|)/2` on rungs `0, 1`. -/
noncomputable def r12Rho : Matrix (Fin 2) (Fin 2) ℂ := r12Aᴴ * r12A

/-- Weight positions `0, 1`. -/
def r12Pos : Fin 2 → ℤ := ![0, 1]

/-- Joint witness with a coherent weight: the swap ladder protocol with the weight in
`(|0⟩ + |1⟩)/√2` satisfies every hypothesis of the ladder floor (`mo_ladder_excited_population_floor`) on the window
`{−1, 0, 1, 2}` with `N = 4`, so the positive floor `2 λ_min e^{-2}/(1 + e^{-2})` bounds the final
excited population. -/
theorem r12_coherent_weight_floor :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moPartialTrace
        (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) ({-1, 0, 1, 2} : Finset ℤ) r12Pos *
          ((moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) ⊗ₖ r12Rho) *
          (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) ({-1, 0, 1, 2} : Finset ℤ) r12Pos)ᴴ)) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  have hρ : ∀ k k', r12Rho k k' = 1 / 2 := fun k k' => by
    simp [r12Rho, r12A, Matrix.mul_apply]
  rw [← mo_ladder_cool_floor_value]
  exact mo_ladder_excited_population_floor moLadderCoolEps moLadderCoolBath
    ({0} : Finset (Fin 2)) (moBathGibbs 1 moLadderCoolEps) moLadderCoolD
    (moPermLadder moLadderCoolSwap moLadderCoolShift) 1 ({-1, 0, 1, 2} : Finset ℤ) r12Pos
    r12Rho 4 (β := 1) (J := 1) (w := 1) (X := 2)
    (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner
    (mo_perm_ladder_unit _ _ _ mo_ladder_cool_shift_mem)
    (mo_perm_ladder_cons _ _ _ _ 1 mo_ladder_cool_energy)
    (fun d hd => by rcases hmem d hd with rfl | rfl | rfl <;> norm_num)
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [r12Pos])
    (Matrix.posSemidef_conjTranspose_mul_self _) (by simp [Matrix.trace, hρ])
    (fun k d hd => by
      rcases hmem d hd with rfl | rfl | rfl <;> fin_cases k <;> simp [r12Pos])
    (by norm_num)
    (fun k k' d hd d' hd' => by
      rcases hmem d hd with rfl | rfl | rfl <;> rcases hmem d' hd' with rfl | rfl | rfl <;>
        fin_cases k <;> fin_cases k' <;> simp [r12Pos])
    (fun k k' => by fin_cases k <;> fin_cases k' <;> simp [r12Pos])
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)

end Coelestis.Thermodynamics
