import Coelestis.ClassicalDynamics.ShadowHamiltonianQuadratic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for MD-28 (extension of MD-04): quadratic-Hamiltonian velocity-Verlet shadow form

1. **The hypotheses of `quadEnergy_error_le` can hold together**: two coordinates, unit masses,
   `K = 1`, `h = 1`, `θ = 1/4`, with a start of positive energy.
2. **Known answer, coupled case**: unit masses, `K = [[2, −1], [−1, 2]]` (two coupled oscillators),
   `h = 1`, start `q = (1, 0)`, `p = 0`. By hand: `r = p − Kq/2 = (−1, 1/2)`, `q' = q + r = (0, 1/2)`,
   `Kq' = (−1/2, 1)`, `p' = r − Kq'/2 = (−3/4, 0)`. True energy goes from `qᵀKq/2 = 1` to
   `9/32 + 1/4 = 17/32`; shadow energy `H − |Kq|²/8` is `1 − 5/8 = 3/8` before and
   `17/32 − (1/4 + 1)/8 = 3/8` after.
3. **The true energy is not conserved**, so `H̃` is the nontrivial invariant.
-/

namespace Coelestis.ClassicalDynamics.ShadowQuadraticTest

open ChemPaperLib.ComputationalChemistry.MolecularDynamics Matrix Coelestis.ClassicalDynamics

/-- Unit masses on two coordinates. -/
private def m1 : Fin 2 → ℝ := fun _ => 1

/-- Two coupled oscillators. -/
private def Kc : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

/-- Unit displacement of the first coordinate, at rest. -/
private def z0 : Phase (Fin 2) := (![1, 0], ![0, 0])

/-- Test 1: all hypotheses of `quadEnergy_error_le` hold for `K = 1`, `h = 1`, `θ = 1/4`, and the
start has positive energy. -/
example : (∀ i, 0 < m1 i) ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
    (∀ q : Fin 2 → ℝ, 0 ≤ q ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q) ∧
    (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
    (∀ q : Fin 2 → ℝ, (1 : ℝ) ^ 2 / 4 * shadowCorrection m1 1 q ≤
      1 / 4 * (q ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q)) ∧
    0 < quadEnergy m1 1 z0 := by
  refine ⟨fun _ => by simp [m1], isSymm_one, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro q
    rw [one_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)
  · intro q
    have hc : shadowCorrection m1 1 q = q ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q := by
      simp [shadowCorrection, invMass, m1]
    rw [hc]
    norm_num
  · simp [quadEnergy, invMass, m1, z0, dotProduct, Fin.sum_univ_two]

/-- The coupled stiffness matrix acting on a vector, written out (known answer for `Kc`). -/
private theorem Kc_mulVec (v : Fin 2 → ℝ) : Kc *ᵥ v = ![2 * v 0 - v 1, 2 * v 1 - v 0] := by
  ext i
  fin_cases i <;> simp [Kc, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;> ring

/-- Test 2a: one step of the coupled system lands at `q' = (0, 1/2)`, `p' = (−3/4, 0)`. -/
private theorem step_z0 : quadVerlet m1 Kc 1 z0 = (![0, 1 / 2], ![-3 / 4, 0]) := by
  rw [z0, quadVerlet_apply]
  simp only [Kc_mulVec]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [m1, invMass] <;> norm_num

/-- Test 2b: the true energy goes from `1` to `17/32`. -/
example : quadEnergy m1 Kc z0 = 1 ∧ quadEnergy m1 Kc (quadVerlet m1 Kc 1 z0) = 17 / 32 := by
  rw [step_z0]
  constructor <;> simp [quadEnergy, invMass, m1, Kc, z0, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Test 2c: the shadow energy is `3/8` before and after the step. -/
example : quadShadow m1 Kc 1 z0 = 3 / 8 ∧ quadShadow m1 Kc 1 (quadVerlet m1 Kc 1 z0) = 3 / 8 := by
  rw [step_z0]
  constructor <;>
    simp [quadShadow, quadEnergy, shadowCorrection, invMass, m1, Kc, z0, mulVec, dotProduct,
      Fin.sum_univ_two] <;> norm_num

/-- Test 3: the true energy is not conserved by the step. -/
example : quadEnergy m1 Kc (quadVerlet m1 Kc 1 z0) ≠ quadEnergy m1 Kc z0 := by
  rw [step_z0]
  simp [quadEnergy, invMass, m1, Kc, z0, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- The one-coordinate case agrees with MD-04 at a sample point (`ω = h = 1`, `q = 1`, `p = 0`,
MD-04's shadow value `3/8`). -/
example : quadShadow (fun _ => 1) ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1
    (fun _ => 1, fun _ => 0) = 3 / 8 := by
  rw [quadShadow_fin_one, shadowEnergy]
  norm_num

end Coelestis.ClassicalDynamics.ShadowQuadraticTest
