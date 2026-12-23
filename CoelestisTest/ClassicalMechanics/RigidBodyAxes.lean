import Coelestis.ClassicalMechanics.RigidBodyAxes

/-!
# Tests for `Coelestis.ClassicalMechanics.RigidBodyAxes`

* Non-vacuity: the quarter turn about the third axis lies in `SO(3)` and fixes `e₃`; a dumbbell
  of two unit masses satisfies `Σ m ≠ 0` and `0 ≤ m α`, so every headline applies to it.
* Known answers: the dumbbell's centre of mass is the origin, its inertia tensor about the
  origin is `diag(0, 2, 2)`, and the quadratic form in the direction `e₂` equals `2`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Matrix

/-- Quarter turn about the third axis. -/
private def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

private theorem quarterTurn_mem : quarterTurn ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [quarterTurn, Matrix.det_fin_three]

/-- Known answer: the quarter turn fixes `e₃`. -/
example : quarterTurn *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The axis theorem applies to the quarter turn. -/
example : ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ quarterTurn *ᵥ v = v :=
  rotation_exists_unit_axis quarterTurn quarterTurn_mem

/-- Plane invariance for the quarter turn: `e₁ ⊥ e₃` stays orthogonal to `e₃`. -/
example : (quarterTurn *ᵥ ![1, 0, 0]) ⬝ᵥ ![0, 0, 1] = 0 :=
  rotation_preserves_axis_plane quarterTurn quarterTurn_mem ![0, 0, 1] ![1, 0, 0]
    (by ext i; fin_cases i <;> simp [quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    (by simp [dotProduct, Fin.sum_univ_three])

/-- Two unit masses. -/
private def dumbbellMass : Fin 2 → ℝ := ![1, 1]

/-- Positions `±e₁`. -/
private def dumbbellPos : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0]]

private theorem dumbbell_totalMass_ne_zero : ∑ α, dumbbellMass α ≠ 0 := by
  simp [dumbbellMass, Fin.sum_univ_two]

private theorem dumbbell_mass_nonneg : ∀ α, 0 ≤ dumbbellMass α := by
  intro α; fin_cases α <;> simp [dumbbellMass]

/-- Known answer: the dumbbell's centre of mass is the origin. -/
example : VibrationRotation.centreOfMass dumbbellMass dumbbellPos = 0 := by
  ext k
  fin_cases k <;>
    simp [VibrationRotation.centreOfMass, dumbbellMass, dumbbellPos, Fin.sum_univ_two]

/-- Known answer: inertia tensor of the dumbbell about the origin is `diag(0, 2, 2)`. -/
example : inertiaAbout dumbbellMass dumbbellPos 0 = !![0, 0, 0; 0, 2, 0; 0, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inertiaAbout, dumbbellMass, dumbbellPos, Fin.sum_univ_two, Fin.sum_univ_three,
      dotProduct, vecMulVec_apply, Matrix.one_apply]

/-- Known answer: the moment about the `e₂` axis is `2`. -/
example : ![0, 1, 0] ⬝ᵥ (inertiaAbout dumbbellMass dumbbellPos 0 *ᵥ ![0, 1, 0]) = 2 := by
  rw [inertiaAbout_quadratic]
  norm_num [dumbbellMass, dumbbellPos, Fin.sum_univ_two, Fin.sum_univ_three, dotProduct]

/-- The parallel-axis hypotheses hold for the dumbbell, about any point. -/
example (p : Fin 3 → ℝ) :
    inertiaAbout dumbbellMass dumbbellPos p =
      inertiaAbout dumbbellMass dumbbellPos (VibrationRotation.centreOfMass dumbbellMass dumbbellPos)
        + (∑ α, dumbbellMass α) •
          (((VibrationRotation.centreOfMass dumbbellMass dumbbellPos - p) ⬝ᵥ
              (VibrationRotation.centreOfMass dumbbellMass dumbbellPos - p))
              • (1 : Matrix (Fin 3) (Fin 3) ℝ)
            - vecMulVec (VibrationRotation.centreOfMass dumbbellMass dumbbellPos - p)
                (VibrationRotation.centreOfMass dumbbellMass dumbbellPos - p)) :=
  parallel_axis dumbbellMass dumbbellPos p dumbbell_totalMass_ne_zero

/-- The nonnegative-moment principal-axes theorem applies to the dumbbell. -/
example : ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (μ : Fin 3 → ℝ),
    (∀ i, inertiaAbout dumbbellMass dumbbellPos 0 *ᵥ ⇑(b i) = μ i • ⇑(b i)) ∧ ∀ i, 0 ≤ μ i :=
  pointMass_principal_axes dumbbellMass dumbbellPos 0 dumbbell_mass_nonneg

end Coelestis.ClassicalMechanics.Test
