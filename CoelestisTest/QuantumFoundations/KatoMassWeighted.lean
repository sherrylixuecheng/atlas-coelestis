import Coelestis.QuantumFoundations.CoulombInfinitesimalBound

/-!
# Tests for QM-15 · Kato's theorem in mass-weighted coordinates

1. **The hypotheses hold together**: a hydrogen-molecule-like system, an electron (mass 1) and a
   moving proton (mass 1836) with one fixed centre, read in mass-weighted coordinates as a physlib
   system of unit mass; the essential self-adjointness theorem applies.
2. **Known answer**: for mass `4` the mass scaling multiplies each coordinate by `√4 = 2`.
3. **Known answer**: the pair scale of masses `1` and `1836` is `1 + 1/1836`.
4. **Known answer**: one particle of mass `4` at mass-weighted coordinate `y` with `y_1 = 2 e_x`
   sits at physical position `e_x`, so it is at distance `1` from the origin.
-/

namespace Coelestis.QuantumFoundations.KatoMassWeightedTest

open QuantumMechanics QM.Schrodinger Coelestis.QuantumFoundations

/-- Electron and proton masses in units of the electron mass. -/
private noncomputable def masses : Fin 2 → ℝ := ![1, 1836]

private theorem masses_pos : ∀ i, 0 < masses i := by
  intro i; fin_cases i <;> norm_num [masses]

/-- The mass-weighted electron–proton system with one fixed centre at the origin. -/
private noncomputable def system : SpaceDQuantumSystem (2 * 3) where
  m := 1
  hm := one_pos
  potential := massWeightedPotential masses (fun _ : Fin 1 => 0) (fun _ _ => -1)
    (fun _ _ => 1)

/-- Test 1: the hypotheses hold together and the Hamiltonian is essentially self-adjoint. -/
example : system.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  massWeightedHamiltonian_isEssentiallySelfAdjoint system masses masses_pos
    (fun _ : Fin 1 => 0) (fun _ _ => -1) (fun _ _ => 1) rfl

/-- Test 2: for mass `4`, `coord (D x) = 2 · coord x`. -/
example (x : Space (1 * 3)) (α : Fin 3) :
    coord 0 α (massScale (fun _ : Fin 1 => (4 : ℝ)) x) = 2 * coord 0 α x := by
  rw [massScale_coord]
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]

/-- Test 3: the pair scale of masses `1` and `1836`. -/
example : pairScale masses 0 1 = 1 + 1 / 1836 := by
  norm_num [pairScale, masses]

/-- Test 4: a particle of mass `4` at mass-weighted position `2 e_x` is at physical distance `1`
from the origin. -/
example (y : Space (1 * 3)) (hy : pos 0 y = WithLp.toLp 2 ![2, 0, 0]) :
    ‖massPos (fun _ : Fin 1 => (4 : ℝ)) 0 y - 0‖ = 1 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sub_zero, massPos, hy, h, norm_smul, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

end Coelestis.QuantumFoundations.KatoMassWeightedTest
