import Coelestis.GeneralRelativity.ConformalMassSourceRigidity

/-! The constant factor has zero Laplacian and source mass in GR-16. -/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

private theorem flatLaplacian : conformalLaplacian (fun _ => (1 : ℝ)) = 0 := by
  have hPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
    funext x
    simp [conformalPartial]
  funext x
  simp only [conformalLaplacian, hPartial]
  simp [conformalPartial]

example (x : Fin 3 → ℝ) : conformalLaplacian (fun _ => (1 : ℝ)) x = 0 :=
  congrFun flatLaplacian x

example :
    -(∫ x, conformalLaplacian (fun _ => (1 : ℝ)) x) / (2 * Real.pi) = 0 :=
  (conformal_mass_source_eq_zero_iff (fun _ => 1)
    (by rw [flatLaplacian]; exact continuous_const)
    (by rw [flatLaplacian]; exact integrable_zero _ _ _)
    (by simp [flatLaplacian])).mpr (congrFun flatLaplacian)

private theorem flatPartial' (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
  funext x; simp [conformalPartial]

private theorem flatLaplacian' : conformalLaplacian (fun _ => (1 : ℝ)) = 0 := by
  funext x; simp only [conformalLaplacian, flatPartial']; simp [conformalPartial]

private theorem flatFace' : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
    ∀ y : Fin 2 → ℝ, y ∈ Set.Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
      |((fun _ : Fin 3 → ℝ => (1 : ℝ)) (i.insertNth s y)) ^ 3 - 1| ≤ (fun _ : ℕ => (0 : ℝ)) n ∧
      |conformalPartial (fun _ => (1 : ℝ)) i (i.insertNth s y)| ≤ 0 / (1 + (n : ℝ)) ^ 2 := by
  intro n i s _ y _
  simp [flatPartial']

/-- The headline `conformal_cube_mass_rigidity` applied to the flat factor with its exact cube
mass `0` (every hypothesis discharged). Still the flat case; its positive-mass branch is not
exercised by a non-flat factor here. -/
example : ((0 : ℝ) = 0 ↔ ∀ x, conformalLaplacian (fun _ => (1 : ℝ)) x = 0) ∧
    ((0 : ℝ) < 0 ↔ ∃ x, conformalLaplacian (fun _ => (1 : ℝ)) x < 0) :=
  conformal_cube_mass_rigidity (fun _ => 1) (differentiable_const _)
    (fun i => by rw [flatPartial']; exact differentiable_const _)
    (by rw [flatLaplacian']; exact continuous_const)
    (by rw [flatLaplacian']; exact integrable_zero _ _ _)
    (fun x => by simp [flatLaplacian']) 0 le_rfl (fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds flatFace' 0
    (tendsto_const_nhds.congr fun n => by
      simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial])

end CoelestisTest.GeneralRelativity
