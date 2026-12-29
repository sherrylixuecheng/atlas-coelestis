import Coelestis.Thermodynamics.CoolingLadderWeight

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Witness data: a qubit with ground `{0}` and excited energy `1`, a one-level bath at `β = 1`,
the system state `(1/2) 1`, and an integer-ladder weight in the coherent superposition
`(|0⟩ + |1⟩)/√2` of positions `0` and `1` (density matrix with all entries `1/2`). -/

/-- Qubit energies. -/
noncomputable def r11Eps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- Weight positions `0, 1`. -/
def r11Pos : Fin 2 → ℤ := ![0, 1]

/-- Square root of the weight state. -/
noncomputable def r11A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ => 1 / 2

/-- Coherent weight state `|φ⟩⟨φ|`, `φ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def r11Rho : Matrix (Fin 2) (Fin 2) ℂ := r11Aᴴ * r11A

theorem r11_rho_apply (k k' : Fin 2) : r11Rho k k' = 1 / 2 := by
  simp [r11Rho, r11A, Matrix.mul_apply]

theorem r11_rho_psd : r11Rho.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

theorem r11_rho_trace : Matrix.trace r11Rho = 1 := by
  simp [Matrix.trace, r11_rho_apply]

theorem r11_pos_inj : Function.Injective r11Pos := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [r11Pos]

/-- Known answer: the momentum density of `(|0⟩ + |1⟩)/√2` is `1 + cos θ`, which vanishes at
`θ = π`; the coherence of the weight state enters the mixture weights. -/
theorem r11_prob_pi : moLadderProb r11Pos r11Rho Real.pi = 0 := by
  have h0 : moPh Real.pi 0 = 1 := by simp [moPh]
  have h1 : moPh Real.pi 1 = -1 := by simp [moPh, Complex.exp_pi_mul_I]
  have h2 : moPh Real.pi (-1) = -1 := by rw [← mo_ph_star, h1]; simp
  simp [moLadderProb, Fin.sum_univ_two, r11_rho_apply, r11Pos, h0, h1, h2]

/-- Known answer: the exact two-point average of `p` is `1` (`Tr ρ_W`). -/
theorem r11_prob_sum : ∑ j : Fin 2, moLadderProb r11Pos r11Rho (moTheta 2 j) / 2 = 1 := by
  have h := mo_ladder_prob_sum r11Pos r11_pos_inj r11_rho_psd r11_rho_trace (N := 2)
    (by norm_num) (fun k k' => by fin_cases k <;> fin_cases k' <;> simp [r11Pos])
  simpa using h

/-- Known answer: the counting floor at `X = 0`, `J = 1`, `w = 0`, `λ_min = 1/2` is `1/2`. -/
theorem r11_floor_value :
    moExcitedFloor 1 (fun _ : Unit => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 0 = 1 / 2 := by
  simp [moExcitedFloor, moBathPartition, moBathCount]
  norm_num

/-- System–bath initial state `(1/2) 1 ⊗ γ_B`. -/
noncomputable def r11State : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ moBathGibbs 1 (fun _ : Unit => (0 : ℝ))

/-- Joint witness: the identity ladder protocol `U = 1 ⊗ Δ_0` satisfies the block unitarity
conditions, exact energy conservation with `ε_W = 1` and the cap `w = 0`, and the floor applies
with the coherent weight state (satisfiability only; the identity does not cool). -/
theorem r11_ladder_witness :
    (1 / 2 : ℝ) ≤ moQuantumExcited ({0} : Finset (Fin 2))
      (moPartialTrace (moLadderRestrict (moLadderOp ({0} : Finset ℤ)
          (fun _ => (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ))) ({0, 1} : Finset ℤ) r11Pos *
        (r11State ⊗ₖ r11Rho) * (moLadderRestrict (moLadderOp ({0} : Finset ℤ)
          (fun _ => (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ))) ({0, 1} : Finset ℤ) r11Pos)ᴴ)) := by
  have h := mo_ladder_excited_population_floor r11Eps (fun _ : Unit => (0 : ℝ))
    ({0} : Finset (Fin 2)) (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ({0} : Finset ℤ)
    (fun _ => 1) 1 ({0, 1} : Finset ℤ) r11Pos r11Rho 2
    (β := 1) (J := 1) (w := 0) (X := 0) (lamMin := 1 / 2) zero_le_one (by norm_num) le_rfl
    (fun e => by
      rw [Finset.sum_singleton, Finset.sum_singleton, sub_self]
      rcases eq_or_ne e 0 with he | he
      · subst he; simp
      · rw [ite_eq_right (Ne.symm he), ite_eq_right he])
    (fun d hd y x hyx => by
      rw [Finset.mem_singleton] at hd
      subst hd
      by_cases hxy : y = x
      · subst hxy; simp
      · exact absurd (Matrix.one_apply_ne hxy) hyx)
    (fun d hd => by rw [Finset.mem_singleton] at hd; subst hd; simp)
    r11_pos_inj r11_rho_psd r11_rho_trace
    (fun k d hd => by
      rw [Finset.mem_singleton] at hd
      subst hd
      fin_cases k <;> simp [r11Pos])
    (by norm_num)
    (fun k k' d hd d' hd' => by
      rw [Finset.mem_singleton] at hd hd'
      subst hd hd'
      fin_cases k <;> fin_cases k' <;> simp [r11Pos])
    (fun k k' => by fin_cases k <;> fin_cases k' <;> simp [r11Pos])
    (fun s hs => by simp [r11Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r11Eps; split_ifs <;> norm_num)
  rw [r11_floor_value] at h
  exact h

end Coelestis.Thermodynamics
