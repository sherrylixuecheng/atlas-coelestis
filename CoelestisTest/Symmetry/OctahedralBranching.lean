import Coelestis.Symmetry.OctahedralBranching
import Mathlib.Tactic

/-!
# Octahedral branching: tests (SY-23)

Non-vacuity: the identity and the quarter turn about `z` are octahedral rotations, so the
hypothesis `R ∈ octahedralRotations` of `quadrupole_sector_characters` can hold.
Known answers: at the identity the characters give the dimensions `5 = 2 + 3` for `d` and
`7` for `f`; at the quarter turn about `z` (class `C₄`), `χ₂ = −1 = χ_E + χ_{T₂} = 0 + (−1)`,
and the quadrupole trace of the identity is `5`. The sector and branching results
are applied at the quarter turn; the multiplicity of `E` in `D⁽²⁾` is `1`; the
Chebyshev identity at `l = 1`, `θ = π` gives `sin (3π/2) = −1`.
-/

set_option autoImplicit false

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry

/-- Quarter turn about `z`: `x ↦ y`, `y ↦ −x`. -/
private def quarterTurnZ : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

private lemma signedPermMatrix_one : signedPermMatrix 1 (fun _ => 1) = 1 := by
  ext i j
  simp [signedPermMatrix, Matrix.one_apply, eq_comm]

/-- Non-vacuity: the identity is an octahedral rotation. -/
private theorem one_mem_octahedralRotations :
    (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ octahedralRotations := by
  refine Finset.mem_image.2 ⟨(1, fun _ => 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · simp only [signedPermMatrix_one, Matrix.det_one]
  · exact signedPermMatrix_one

/-- Non-vacuity: the quarter turn about `z` is an octahedral rotation. -/
private theorem quarterTurnZ_mem_octahedralRotations : quarterTurnZ ∈ octahedralRotations := by
  have hM : signedPermMatrix (Equiv.swap 0 1) ![1, -1, 1] = quarterTurnZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine Finset.mem_image.2 ⟨(Equiv.swap 0 1, ![1, -1, 1]),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hM⟩
  rw [hM, quarterTurnZ, Matrix.det_fin_three]
  rfl

/-- Known answers at the identity: dimensions of `D⁽²⁾`, `D⁽³⁾`, `E` and `T₂`. -/
example : sphericalCharacter 2 1 = 5 ∧ sphericalCharacter 3 1 = 7 ∧
    octahedralCharacter .E 1 = 2 ∧ octahedralCharacter .T2 1 = 3 := by
  decide

/-- Known answers at a `C₄` rotation: `χ₂ = −1`, `χ_E = 0`, `χ_{T₂} = −1`, `χ_{T₁} = 1`. -/
example : sphericalCharacter 2 quarterTurnZ = -1 ∧ octahedralCharacter .E quarterTurnZ = 0 ∧
    octahedralCharacter .T2 quarterTurnZ = -1 ∧ octahedralCharacter .T1 quarterTurnZ = 1 := by
  decide

/-- Known answer: `2 cos 2θ = u² − 2` and `χ₂ = u² + u − 1` at `u = 2 cos θ`. -/
example (u : ℤ) : cosMultiple u 2 = u ^ 2 - 2 ∧ rotationCharacter 2 u = u ^ 2 + u - 1 := by
  constructor
  · simp [cosMultiple]; ring
  · simp [rotationCharacter, cosMultiple, Finset.sum_range_succ]; ring

/-- Known answer: the quadrupole representation of the identity has trace `5`. -/
example : quadrupoleSectorCharacter Finset.univ 1 = 5 := by
  simp [quadrupoleSectorCharacter, quadrupoleCoord, quadrupoleBasis, Fin.sum_univ_five]
  norm_num

/-- The sector theorem at the quarter turn: the `E` sector trace is `χ_E = 0`. -/
example : quadrupoleSectorCharacter {0, 1} quarterTurnZ = 0 := by
  have hE : octahedralCharacter .E quarterTurnZ = 0 := by decide
  rw [(quadrupole_sector_characters quarterTurnZ quarterTurnZ_mem_octahedralRotations).1, hE]
  simp

/-- The sector theorem at the identity: the full quadrupole trace is `χ₂(1) = 5`. -/
example : quadrupoleSectorCharacter Finset.univ 1 = sphericalCharacter 2 1 :=
  (quadrupole_sector_characters 1 one_mem_octahedralRotations).2.2

/-- The `d`-orbital branching at the quarter turn, and the multiplicity of `E`. -/
example : sphericalCharacter 2 quarterTurnZ =
      octahedralCharacter .E quarterTurnZ + octahedralCharacter .T2 quarterTurnZ ∧
    octahedralInner (sphericalCharacter 2) (octahedralCharacter .E) = 1 := by
  refine ⟨d_orbital_branching.1 _ quarterTurnZ_mem_octahedralRotations, ?_⟩
  rw [d_orbital_branching.2]
  simp

/-- The `f`-orbital branching: `A₁` does not occur in `D⁽³⁾`. -/
example : octahedralInner (sphericalCharacter 3) (octahedralCharacter .A1) = 0 := by
  rw [f_orbital_branching.2]
  simp

/-- The Chebyshev identity at `l = 1`, `θ = π`: `(1 + 2 cos π) sin (π/2) = sin (3π/2) = −1`. -/
example : Real.sin ((((1 : ℕ) : ℝ) + 1 / 2) * Real.pi) = -1 := by
  rw [← rotationCharacter_mul_sin_half 1 Real.pi]
  norm_num [rotationCharacter, cosMultiple, Real.cos_pi, Real.sin_pi_div_two]

end CoelestisTest.Symmetry
