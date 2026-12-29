import Coelestis.Thermodynamics.CoolingAncillaWeightRegister

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Witness data: a qubit with ground `{0}` and excited energy `1`, a one-level bath at `β = 1`,
the coherent state `ρ_S = (1/4) 1 + v v†`, `v = (1/2, 1/2)`, i.e. `[[1/2, 1/4], [1/4, 1/2]]`
(eigenvalues `1/4` and `3/4`), and a maximally mixed qubit register `(1/2) 1`. -/

/-- Qubit energies. -/
noncomputable def r9Eps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- The coherent witness state. -/
noncomputable def r9Rho : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    Matrix.vecMulVec (fun _ => (1 / 2 : ℂ)) (star fun _ => (1 / 2 : ℂ))

theorem r9_lower : ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ r9Rho := by
  rw [Matrix.le_iff, r9Rho, add_sub_cancel_left]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem r9_upper : r9Rho ≤ ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.le_iff]
  have h : ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - r9Rho =
      Matrix.vecMulVec (fun i : Fin 2 => if i = 0 then (1 / 2 : ℂ) else -1 / 2)
        (star fun i : Fin 2 => if i = 0 then (1 / 2 : ℂ) else -1 / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r9Rho, Matrix.vecMulVec_apply] <;>
      norm_num
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem r9_psd : r9Rho.PosSemidef :=
  (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 1 / 4))).add
    (Matrix.posSemidef_vecMulVec_self_star _)

/-- Unitary of a register on `(Fin 2 × Fin 2) × Fin 1`: the identity. -/
abbrev r9Id : Matrix ((Fin 2 × Fin 2) × Fin 1) ((Fin 2 × Fin 2) × Fin 1) ℂ := 1

/-! Known answers. -/

/-- Full-rank Kronecker bound: `(1/4)·(1/2) = 1/8`, so `(1/8) 1 ≤ ρ_S ⊗ (1/2) 1`. -/
example : ((1 / 8 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ≤
    r9Rho ⊗ₖ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h := mo_kronecker_loewner (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (ρA := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r9_lower le_rfl
  rwa [show (1 / 4 * (1 / 2) : ℝ) = 1 / 8 by norm_num] at h

/-- The eigenvalues of the coherent witness lie in `[1/4, 3/4]`, so `T ln(λ_max/λ_min) = ln 3`
at `T = 1`. -/
example : ∀ s, 1 / 4 ≤ r9_psd.isHermitian.eigenvalues s ∧
    r9_psd.isHermitian.eigenvalues s ≤ 3 / 4 := fun s =>
  ⟨mo_eigenvalues_ge_of_loewner r9_psd.isHermitian r9_lower s,
    mo_eigenvalues_le_of_loewner r9_psd.isHermitian r9_upper s⟩

example : Real.log ((3 / 4 : ℝ) / (1 / 4)) / 1 = Real.log 3 := by norm_num

/-- The register floor at `X = 0`, `J = 1`, cap `0`, `λ_min μ = 1/8`, `|R| = 2` is `1/4`: for a
maximally mixed register it equals the round-8 floor. -/
example : (Fintype.card (Fin 2) : ℝ) *
    moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 4 * (1 / 2)) 1 0 0 =
      1 / 4 := by
  simp [moExcitedFloor, moBathPartition, moBathCount]
  norm_num

/-! Joint witnesses. -/

/-- Stinespring floor: the coherent qubit, a maximally mixed zero-energy ancilla, the identity
unitary and cap `0`. -/
example : 1 / 4 ≤ moQuantumExcited (({0} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin 2)))
    (r9Id * ((r9Rho ⊗ₖ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ⊗ₖ
      moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) * r9Idᴴ) := by
  have h := mo_stinespring_excited_population_floor r9Eps (fun _ : Fin 2 => (0 : ℝ))
    (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) r9Rho
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r9Id
    (β := 1) (J := 1) (w := 0) (lo := 0) (hi := 0) (X := 0) (lamMin := 1 / 4) (μ := 1 / 2)
    zero_le_one (by norm_num) (by norm_num) r9_lower le_rfl (one_mem _)
    (fun s hs => by simp at hs; simp [r9Eps, hs])
    (fun s => by unfold r9Eps; split_ifs <;> norm_num) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun y x hyx => by
      by_cases hxy : y = x
      · subst hxy; simp
      · exact absurd (Matrix.one_apply_ne hxy) hyx)
  have hval : (Fintype.card (Fin 2) : ℝ) * moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ))
      ({0} : Finset (Fin 2)) (1 / 4 * (1 / 2)) 1 (0 + (0 - 0)) 0 = 1 / 4 := by
    simp [moExcitedFloor, moBathPartition, moBathCount]
    norm_num
  linarith

/-- Weight register: energies `(0, 1)` (range width `1`), maximally mixed, the identity
unitary commutes with the total Hamiltonian; the floor uses cap `hi - lo = 1`. -/
example : 0 < (Fintype.card (Fin 2) : ℝ) * moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ))
      ({0} : Finset (Fin 2)) (1 / 4 * (1 / 2)) 1 (1 - 0) 0 ∧
    (Fintype.card (Fin 2) : ℝ) * moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ))
      ({0} : Finset (Fin 2)) (1 / 4 * (1 / 2)) 1 (1 - 0) 0 ≤
    moQuantumExcited (({0} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin 2)))
      (r9Id * ((r9Rho ⊗ₖ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ⊗ₖ
        moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) * r9Idᴴ) := by
  refine ⟨by simp [moExcitedFloor, moBathPartition, moBathCount], ?_⟩
  exact mo_weight_excited_population_floor r9Eps (fun r : Fin 2 => if r = 0 then (0 : ℝ) else 1)
    (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) r9Rho
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r9Id (β := 1) (J := 1) (lo := 0) (hi := 1)
    (X := 0) (lamMin := 1 / 4) (μ := 1 / 2)
    zero_le_one (by norm_num) (by norm_num) r9_lower le_rfl (one_mem _)
    (fun s hs => by simp at hs; simp [r9Eps, hs])
    (fun s => by unfold r9Eps; split_ifs <;> norm_num)
    (fun r => by by_cases h : r = 0 <;> simp [h]) (fun r => by by_cases h : r = 0 <;> simp [h])
    (by rw [Matrix.one_mul, Matrix.mul_one])

/-- Pure weight: the energy-conserving swap with a pure copy of the qubit resets it. -/
example : moQuantumExcited (({0} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin 2)))
    (moPermUnitary (moAncillaSwap (Fin 2) (Fin 1)) *
      ((r9Rho ⊗ₖ Matrix.diagonal fun a => if a = 0 then (1 : ℂ) else 0) ⊗ₖ
        moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) *
      (moPermUnitary (moAncillaSwap (Fin 2) (Fin 1)))ᴴ) = 0 :=
  (mo_pure_weight_reset r9Eps (fun _ : Fin 1 => (0 : ℝ)) {0} (mem_singleton_self 0) r9Rho 1).2.2

/-- Eigenbasis-ranked floor with the paper's shift `J + T ln(λ_max/λ_min) = 1 + ln 3`: every
hypothesis holds for the coherent qubit, the identity unitary and cap `0`. -/
example : moExcitedFloor 1 (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 4)
      (1 + Real.log ((3 / 4) / (1 / 4)) / 1) 0 0 ≤
    moQuantumExcited ({0} : Finset (Fin 2))
      ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) *
        (r9Rho ⊗ₖ moBathGibbs 1 (fun _ : Fin 1 => (0 : ℝ))) *
        (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)ᴴ) :=
  mo_eigen_ranked_excited_floor r9Eps (fun _ : Fin 1 => (0 : ℝ)) ({0} : Finset (Fin 2))
    r9_psd.isHermitian 1 (β := 1) (J := 1) (w := 0) (X := 0) zero_lt_one (by norm_num)
    (mo_eigenvalues_ge_of_loewner r9_psd.isHermitian r9_lower)
    (mo_eigenvalues_le_of_loewner r9_psd.isHermitian r9_upper) (one_mem _)
    (fun s hs => by simp at hs; simp [r9Eps, hs])
    (fun s => by unfold r9Eps; split_ifs <;> norm_num)
    (fun y x hyx => by
      by_cases hxy : y = x
      · subst hxy; simp
      · exact absurd (Matrix.one_apply_ne hxy) hyx)

end Coelestis.Thermodynamics
