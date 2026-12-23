import Coelestis.Response.CoupledPerturbedHF

/-!
# Tests for RS-08 · Coupled-perturbed Hartree–Fock equations

Two orbitals, one occupied and one virtual (`o = v = Fin 1`).

* Known answer, non-interacting case: with `ε = (0, 2)` and the off-diagonal perturbation
  `V_ai = 1`, uncoupled perturbation theory for the lower eigenvector of `[[0, λ], [λ, 2]]` gives
  the mixing coefficient `U_ai = −V_ai / (ε_a − ε_i) = −1/2`. The density `ovDensity (−1/2)`
  satisfies the linearized HF conditions and the CPHF equation, checked by direct computation.
* Known answer: for the constant ERI tensor `(pq|rs) = 1`, `(A + B)_{ai,bj} = δ (ε_a − ε_i) + 2`.
* Non-vacuity: a Hubbard-type interaction `(pq|rs) = δ_pq δ_rs` (real ERI symmetries), diagonal
  `h` and `V`, and the constant family `D(λ) = occProj` satisfy all hypotheses of RS-08.2, RS-08.4
  (with a nonsingular orbital Hessian, `A + B = 1`) and RS-08.5.
-/

set_option autoImplicit false

namespace Coelestis.Response.CPHFTest

open Matrix Filter
open scoped Topology

private abbrev Orb := Fin 1 ⊕ Fin 1

/-! ### Non-interacting known answer -/

/-- Orbital energies `ε_i = 0`, `ε_a = 2`. -/
private def εFree : Orb → ℝ := Sum.elim (fun _ => 0) (fun _ => 2)

/-- The off-diagonal perturbation `V_ai = V_ia = 1`. -/
private def VFree : Matrix Orb Orb ℝ := ovDensity (fun _ => 1)

private def eriZero : Orb → Orb → Orb → Orb → ℝ := fun _ _ _ _ => 0

private lemma ovDensity_isSymm (U : Fin 1 × Fin 1 → ℝ) : (ovDensity U : Matrix Orb Orb ℝ).IsSymm := by
  ext p q
  rcases p with i | a <;> rcases q with j | b <;> simp [ovDensity]

/-- The linearized HF conditions hold for `X = ovDensity (−1/2)`, by direct computation. -/
example :
    let X : Matrix Orb Orb ℝ := ovDensity (fun _ => -1 / 2)
    X = X * occProj + occProj * X ∧
      (VFree + rhfTwoElectron eriZero X) * occProj - occProj * (VFree + rhfTwoElectron eriZero X) +
        (diagonal εFree * X - X * diagonal εFree) = 0 := by
  intro X
  constructor
  · ext p q
    rcases p with i | a <;> rcases q with j | b <;>
      simp [X, ovDensity, occProj, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]
  · ext p q
    rcases p with i | a <;> rcases q with j | b <;>
      norm_num [X, VFree, ovDensity, occProj, εFree, eriZero, rhfTwoElectron, Matrix.mul_apply,
        Fintype.sum_sum_type, diagonal_apply, Fin.eq_zero]

/-- The CPHF equation `(ε_a − ε_i) U_ai = −V_ai` gives `U_ai = −1/2`, by direct computation. -/
example : cphfMatrix εFree eriZero *ᵥ (fun _ => -1 / 2) = -voBlock VFree := by
  funext ai
  simp [cphfMatrix, εFree, eriZero, VFree, voBlock, ovDensity, mulVec, dotProduct,
    diagonal_apply]
  norm_num

/-- The same answer from RS-08.3: `(A + B)⁻¹` applied to `−V_vo`. -/
example : (fun _ => -1 / 2 : Fin 1 × Fin 1 → ℝ) =
    -((cphfMatrix εFree eriZero)⁻¹ *ᵥ voBlock VFree) := by
  have hA : cphfMatrix εFree eriZero = diagonal (fun _ => 2) := by
    ext ai bj
    simp [cphfMatrix, εFree, eriZero]
  refine (cphf_solution_unique εFree eriZero ?_ VFree _).mp ?_
  · rw [hA, det_diagonal]; norm_num
  · funext ai
    simp [hA, VFree, voBlock, ovDensity, mulVec_diagonal]
    norm_num

/-! ### Orbital Hessian for a constant ERI tensor -/

example (ε : Orb → ℝ) (ai bj : Fin 1 × Fin 1) :
    cphfMatrix ε (fun _ _ _ _ => 1) ai bj =
      (if ai = bj then ε (Sum.inr ai.1) - ε (Sum.inl ai.2) else 0) + 2 := by
  simp [cphfMatrix, diagonal_apply]
  norm_num

/-! ### Non-vacuity with a nonzero interaction -/

/-- Hubbard-type two-electron integrals `(pq|rs) = δ_pq δ_rs`. -/
private def eriHub : Orb → Orb → Orb → Orb → ℝ := fun p q r s => if p = q ∧ r = s then 1 else 0

private lemma eriHub_isRealERI : IsRealERI eriHub := by
  intro p q r s
  simp only [eriHub]
  exact ⟨if_congr ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩ rfl rfl,
    if_congr and_comm rfl rfl⟩

private def hHub : Matrix Orb Orb ℝ := diagonal (Sum.elim (fun _ => 0) (fun _ => 1))
private def VHub : Matrix Orb Orb ℝ := diagonal (Sum.elim (fun _ => 1) (fun _ => 2))
/-- Canonical orbital energies of the reference: `F(0, occProj) = diag(1, 3)`. -/
private def εHub : Orb → ℝ := Sum.elim (fun _ => 1) (fun _ => 3)

private lemma rhfFock_hub (t : ℝ) :
    rhfFock hHub VHub eriHub t occProj = diagonal (Sum.elim (fun _ => 1 + t) (fun _ => 3 + 2 * t)) := by
  ext p q
  rcases p with i | a <;> rcases q with j | b <;>
    simp [rhfFock, rhfTwoElectron, hHub, VHub, eriHub, occProj, Fintype.sum_sum_type,
      Fin.eq_zero] <;> ring

private lemma occProj_isRHFSolution (t : ℝ) :
    IsRHFSolution (rhfFock hHub VHub eriHub t occProj) (occProj : Matrix Orb Orb ℝ) 1 where
  symm := by ext p q; rcases p with i | a <;> rcases q with j | b <;> simp [occProj, Fin.eq_zero]
  idem := by
    ext p q
    rcases p with i | a <;> rcases q with j | b <;>
      simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]
  trace_eq := by simp [occProj, trace, Fintype.sum_sum_type]
  comm := by
    rw [rhfFock_hub]
    ext p q
    rcases p with i | a <;> rcases q with j | b <;>
      simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]

private lemma cphfMatrix_hub : cphfMatrix εHub eriHub = 1 := by
  ext ai bj
  obtain rfl := Subsingleton.elim ai bj
  simp [cphfMatrix, εHub, eriHub]
  norm_num

/-- All hypotheses of RS-08.4 hold together (constant family, nonzero interaction, nonsingular
Hessian); the conclusion is `D' = 0`, matching `V_vo = 0`. -/
example : (0 : Matrix Orb Orb ℝ) =
    ovDensity (-((cphfMatrix εHub eriHub)⁻¹ *ᵥ voBlock VHub)) :=
  rhf_density_derivative_eq hHub VHub eriHub εHub 1 (fun _ => occProj) 0 eriHub_isRealERI
    (by ext p q; rcases p with i | a <;> rcases q with j | b <;>
      simp [VHub, Fin.eq_zero])
    (fun p q => hasDerivAt_const _ _)
    (Eventually.of_forall occProj_isRHFSolution) rfl
    (by rw [rhfFock_hub]; ext p q; rcases p with i | a <;> rcases q with j | b <;> simp [εHub])
    (by rw [cphfMatrix_hub]; simp)

/-- RS-08.5 on the same family: `dE/dλ = 2 Σ D V = 2 V_ii = 2`. -/
example : HasDerivAt (fun t => rhfEnergy hHub VHub eriHub t (occProj : Matrix Orb Orb ℝ)) 2 0 := by
  have h := hasDerivAt_rhfEnergy hHub VHub eriHub eriHub_isRealERI (fun _ => occProj) 0 0
    (fun p q => hasDerivAt_const _ _)
    (Eventually.of_forall fun t => ⟨(occProj_isRHFSolution t).symm, (occProj_isRHFSolution t).idem⟩)
    (occProj_isRHFSolution 0).comm
  convert h using 1
  simp [occProj, VHub, Fintype.sum_sum_type, Fin.eq_zero]

end Coelestis.Response.CPHFTest
