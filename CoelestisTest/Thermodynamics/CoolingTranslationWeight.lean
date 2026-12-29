import Coelestis.Thermodynamics.CoolingTranslationWeight

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Witness data: a qubit with ground `{0}` and excited energy `1`, a one-level bath at `β = 1`,
the system state `(1/2) 1`, and a two-site cyclic weight `ZMod 2` in the pure state `|0⟩⟨0|`
(not full rank, so round 9's weight floor does not apply). -/

/-- Qubit energies. -/
noncomputable def r10Eps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- Pure weight state `|0⟩⟨0|` on the cyclic weight `ZMod 2`. -/
def r10Pure : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.diagonal fun a => if a = 0 then 1 else 0

theorem r10_pure_psd : r10Pure.PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun a => ?_
  split_ifs <;> norm_num

theorem r10_pure_trace : Matrix.trace r10Pure = 1 := by
  simp [r10Pure, Matrix.trace]

/-- Known answer: a pure position state of the weight gives the uniform mixture `p_ψ = 1/|A|`. -/
theorem r10_pure_prob (ψ : AddChar (ZMod 2) ℂ) : moWeightProb r10Pure ψ = 1 / 2 := by
  have h : ((moFourier (ZMod 2))ᴴ * r10Pure * moFourier (ZMod 2)) ψ ψ = 1 := by
    simp [Matrix.mul_apply, moFourier, r10Pure, Matrix.diagonal_apply, AddChar.map_zero_eq_one]
  rw [moWeightProb, h]
  simp

/-- Known answer: the counting floor at `X = 0`, `J = 1`, `w = 0`, `λ_min = 1/2` is `1/2`. -/
theorem r10_floor_value :
    moExcitedFloor 1 (fun _ : Unit => (0 : ℝ)) ({0} : Finset (Fin 2)) (1 / 2) 1 0 0 = 1 / 2 := by
  simp [moExcitedFloor, moBathPartition, moBathCount]
  norm_num

/-- The identity protocol on system, bath and weight. -/
def r10U : Matrix ((Fin 2 × Unit) × ZMod 2) ((Fin 2 × Unit) × ZMod 2) ℂ := 1

/-- System–bath initial state `(1/2) 1 ⊗ γ_B`. -/
noncomputable def r10State : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ moBathGibbs 1 (fun _ : Unit => (0 : ℝ))

/-- Joint witness: the identity protocol commutes with every weight translation, satisfies the
work cap `w = 0`, and the floor applies with the pure weight state (satisfiability only; the
identity does not cool). -/
theorem r10_translation_witness :
    (1 / 2 : ℝ) ≤ moQuantumExcited ({0} : Finset (Fin 2))
      (moPartialTrace (r10U * (r10State ⊗ₖ r10Pure) * r10Uᴴ)) := by
  have h := mo_translation_excited_population_floor r10Eps (fun _ : Unit => (0 : ℝ))
    ({0} : Finset (Fin 2)) (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r10Pure r10U
    (β := 1) (J := 1) (w := 0) (X := 0) (lamMin := 1 / 2) zero_le_one (by norm_num) le_rfl
    r10_pure_psd r10_pure_trace (one_mem _) (fun a => by simp [r10U])
    (fun s hs => by simp [r10Eps, Finset.mem_singleton.1 hs])
    (fun s => by unfold r10Eps; split_ifs <;> norm_num)
    (fun y x hyx => by
      by_cases hxy : y = x
      · subst hxy; simp
      · exact absurd (Matrix.one_apply_ne hxy) hyx)
  rw [r10_floor_value] at h
  exact h

end Coelestis.Thermodynamics
