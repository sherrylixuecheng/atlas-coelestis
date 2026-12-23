import Coelestis.GeneralRelativity.ConformalHarmonicRigidity

/-! The normalized constant factor meets the hypotheses of GR-16 rigidity. -/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

example (x : Fin 3 → ℝ) : (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 1 := by
  have hPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
    funext y
    simp [conformalPartial]
  apply conformal_harmonic_factor_eq_one (fun _ => 1) (x := x)
  · exact differentiable_const _
  · intro i
    rw [hPartial]
    exact differentiable_const _
  · intro y
    simp only [conformalLaplacian, hPartial]
    simp [conformalPartial]
  · intro ε hε
    exact ⟨0, fun _ _ => by simpa using hε⟩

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

/-- The headline `conformal_cube_mass_eq_zero_iff_flat` applied to the flat factor with its exact
cube mass `0`, every hypothesis discharged (flat case only). -/
example : (0 : ℝ) = 0 ↔ ∀ x : Fin 3 → ℝ, (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 1 :=
  conformal_cube_mass_eq_zero_iff_flat (fun _ => 1) (differentiable_const _)
    (fun i => by rw [flatPartial']; exact differentiable_const _)
    (by rw [flatLaplacian']; exact continuous_const)
    (by rw [flatLaplacian']; exact MeasureTheory.integrable_zero _ _ _)
    (fun x => by simp [flatLaplacian'])
    (fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩)
    0 le_rfl (fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds flatFace' 0
    (tendsto_const_nhds.congr fun n => by
      simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial])

end CoelestisTest.GeneralRelativity
