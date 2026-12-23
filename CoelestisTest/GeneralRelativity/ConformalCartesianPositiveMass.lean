import Coelestis.GeneralRelativity.ConformalCartesianPositiveMass

section

set_option autoImplicit false

open Coelestis.GeneralRelativity

open Filter
open scoped Topology

example : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
  conformal_weighted_flux_limit _ (fun _ => 2) (fun _ => 0) 1 2
    tendsto_const_nhds (fun _ => by norm_num) tendsto_const_nhds

end

set_option autoImplicit false

open Coelestis.GeneralRelativity

example (n : ℕ) : conformalCubeAdmMass (fun _ => 1) n = 0 := by
  simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial]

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

/-- The headline theorem applied to the flat factor `u ≡ 1` with every hypothesis discharged
(face errors `η ≡ 0`, `A = 0`). This is still the flat case: a non-flat superharmonic witness
needs an explicit Laplacian computation that is not attempted here. -/
example : 0 ≤ -(∫ x, conformalLaplacian (fun _ => (1 : ℝ)) x) / (2 * Real.pi) ∧
    Filter.Tendsto (conformalCubeAdmMass (fun _ => 1)) Filter.atTop
      (nhds (-(∫ x, conformalLaplacian (fun _ => (1 : ℝ)) x) / (2 * Real.pi))) :=
  conformal_cartesian_positive_mass (fun _ => 1) (differentiable_const _)
    (fun i => by rw [flatPartial']; exact differentiable_const _)
    (by rw [flatLaplacian']; exact MeasureTheory.integrable_zero _ _ _)
    (fun x => by simp [flatLaplacian']) 0 le_rfl (fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds flatFace'
