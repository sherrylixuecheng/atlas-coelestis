import Coelestis.Thermodynamics.CoolingUnitaryCoherentFloor

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Witness data: a qubit with ground `{0}` and excited energy `1`, a one-level bath at `β = 1`,
and the coherent state `ρ_S = (1/4) 1 + v v†`, `v = (1/2, 1/2)`, i.e. `[[1/2, 1/4], [1/4, 1/2]]`. -/

/-- Qubit energies. -/
noncomputable def r8Eps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- The coherent witness state. -/
noncomputable def r8Rho : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    Matrix.vecMulVec (fun _ => (1 / 2 : ℂ)) (star fun _ => (1 / 2 : ℂ))

/-! Known answers. -/

/-- The witness state is coherent: its off-diagonal entry is `1/4`. -/
example : r8Rho 0 1 = 1 / 4 := by
  simp [r8Rho, Matrix.vecMulVec_apply]
  norm_num

/-- `|U_yx|²` of the identity is the identity. -/
example : moUnitaryTransition (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (0, 0) (0, 0) = 1 ∧
    moUnitaryTransition (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (1, 0) (0, 0) = 0 := by
  simp [moUnitaryTransition]

/-- The counting floor of the witness at `X = 0`, `J = 1`, `w = 0`, `λ_min = 1/4` is `1/4`. -/
example : moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 4) 1 0 0 =
    1 / 4 := by
  simp [moExcitedFloor, moBathPartition, moBathCount]
  norm_num

/-! Joint witness: every hypothesis of `mo_unitary_excited_population_floor` holds for the
coherent state, with `λ_min = 1/4`, the identity unitary and work cap `0`. -/

theorem r8_loewner : ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ r8Rho := by
  rw [Matrix.le_iff, r8Rho, add_sub_cancel_left]
  exact Matrix.posSemidef_vecMulVec_self_star _

example : 1 / 4 ≤ moQuantumExcited ({0} : Finset (Fin 2))
    ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) *
      (r8Rho ⊗ₖ moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) *
      (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)ᴴ) := by
  have h := mo_unitary_excited_population_floor r8Eps (fun _ : Fin 1 => (0 : ℝ))
    ({0} : Finset (Fin 2)) r8Rho 1 (β := 1) (J := 1) (w := 0) (X := 0) (lamMin := 1 / 4)
    zero_le_one (by norm_num) r8_loewner (one_mem _)
    (fun s hs => by simp at hs; simp [r8Eps, hs])
    (fun s => by unfold r8Eps; split_ifs <;> norm_num)
    (fun y x hyx => by
      by_cases h : y = x
      · subst h; simp
      · exact absurd (Matrix.one_apply_ne h) hyx)
  have hval : moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 4) 1 0 0 =
      1 / 4 := by
    simp [moExcitedFloor, moBathPartition, moBathCount]
    norm_num
  rwa [hval] at h

/-! Pure-ancilla reset: the excited population of a qubit after the swap with a pure
zero-energy ancilla is `0`. -/

example : moQuantumExcited (({0} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin 2)))
    (moPermUnitary (moAncillaSwap (Fin 2) (Fin 1)) *
      ((r8Rho ⊗ₖ Matrix.diagonal fun a => if a = 0 then (1 : ℂ) else 0) ⊗ₖ
        moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) *
      (moPermUnitary (moAncillaSwap (Fin 2) (Fin 1)))ᴴ) = 0 :=
  (mo_pure_ancilla_reset r8Eps (fun _ : Fin 1 => (0 : ℝ)) {0} (mem_singleton_self 0) r8Rho 1
    (J := 1) (fun s => by unfold r8Eps; split_ifs <;> norm_num)
    (fun s => by unfold r8Eps; split_ifs <;> norm_num)).2.2

end Coelestis.Thermodynamics
