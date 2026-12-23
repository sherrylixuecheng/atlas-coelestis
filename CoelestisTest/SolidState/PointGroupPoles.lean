import Coelestis.SolidState.PointGroupPoles

/-! SS-22 · A half-turn fixes both ends of its axis and moves a transverse vector. -/

set_option autoImplicit false

namespace Coelestis.SolidState
open Matrix

private def halfTurn : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,0; 0,-1,0; 0,0,1]

example : ∃ v : Fin 3 → ℝ, v ≠ -v ∧ ∀ w : Fin 3 → ℝ,
    (w ⬝ᵥ w = 1 ∧ halfTurn *ᵥ w = w) ↔ w = v ∨ w = -v := by
  apply cpg_two_poles
  · rw [mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [halfTurn, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · norm_num [halfTurn, Matrix.det_fin_three]
  · intro h
    have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0) h
    norm_num [halfTurn] at hh

example : halfTurn *ᵥ ![0,0,1] = ![0,0,1] ∧ halfTurn *ᵥ ![1,0,0] = ![-1,0,0] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [halfTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

-- Use the original set-of-matrices hypotheses, including the lattice witness.
example (j : Fin 32) :
    ∃ H : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ), ∃ ft : Fintype H,
      letI := ft
      let ρ := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype.comp H.subtype
      Set.range ρ = cpgRotations (cpgRealSet j) ∧ ∃ i : Fin 11, CpgHasPoleRow ρ i :=
  cpg_rotation_table _ (cpgRealSet_finite j) (cpgRealSet_one j) (cpgRealSet_mul j)
    (cpgRealSet_orthogonal j) (cpgRealSet_preservesLattice j)

end Coelestis.SolidState
