import Coelestis.GeneralRelativity.ConformalMetricCurvature

/-!
# Tests for the scalar curvature of a conformally Euclidean three-metric

Known answer: for `u = e^{x₀}` the metric `e^{4x₀} δ = e^{2φ} δ` has linear `φ = 2x₀`, so the
textbook formula `R = e^{−2φ}(−4Δφ − 2|∇φ|²)` gives `R = −8 e^{−4x₀}`; the Christoffel
computation reproduces it. The flat factor satisfies every hypothesis of the metric-curvature
rigidity corollary together.
-/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

private noncomputable def expFactor : (Fin 3 → ℝ) → ℝ := fun y => Real.exp (y 0)

private theorem expFactor_differentiable : Differentiable ℝ expFactor := by
  unfold expFactor; fun_prop

private theorem expFactor_partial (i : Fin 3) :
    conformalPartial expFactor i = fun y => if i = 0 then Real.exp (y 0) else 0 := by
  funext y
  rw [← conformal_slope_eq_partial (expFactor_differentiable y)]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    rw [show expFactor = fun y => Real.exp (y 0) from rfl, GravityInLean.slope_along,
      Real.deriv_exp]
  · simp only [hi, ↓reduceIte]
    exact GravityInLean.slope_across (Ne.symm hi) Real.exp y

private theorem expFactor_partial_differentiable (i : Fin 3) :
    Differentiable ℝ (conformalPartial expFactor i) := by
  rw [expFactor_partial]
  split_ifs
  · fun_prop
  · fun_prop

private theorem expFactor_laplacian (x : Fin 3 → ℝ) :
    conformalLaplacian expFactor x = Real.exp (x 0) := by
  have h0 : conformalPartial expFactor 0 = expFactor := by
    rw [expFactor_partial]; rfl
  have hz (i : Fin 3) (hi : i ≠ 0) : conformalPartial expFactor i = fun _ => 0 := by
    rw [expFactor_partial]; simp [hi]
  simp only [conformalLaplacian, Fin.sum_univ_three]
  rw [h0, hz 1 (by decide), hz 2 (by decide), expFactor_partial]
  simp [conformalPartial]

/-- Known answer: `R(e^{4x₀} δ) = −8 e^{−4x₀}`, computed from the metric. -/
example (x : Fin 3 → ℝ) : conformalScalarCurvature expFactor x = -8 * Real.exp (-4 * x 0) := by
  rw [conformalScalarCurvature_eq expFactor_differentiable (fun y => (Real.exp_pos _).ne')
    expFactor_partial_differentiable x, expFactor_laplacian]
  have hE : Real.exp (-4 * x 0) = (Real.exp (x 0) ^ 4)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf
  rw [hE, show expFactor x = Real.exp (x 0) from rfl]
  have := (Real.exp_pos (x 0)).ne'
  field_simp

private theorem flatPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
  funext x; simp [conformalPartial]

private theorem flatLaplacian : conformalLaplacian (fun _ => (1 : ℝ)) = 0 := by
  funext x; simp only [conformalLaplacian, flatPartial]; simp [conformalPartial]

private theorem flatScalar (x : Fin 3 → ℝ) : conformalScalarCurvature (fun _ => (1 : ℝ)) x = 0 := by
  rw [conformalScalarCurvature_eq (differentiable_const _) (fun _ => one_ne_zero)
    (fun i => by rw [flatPartial]; exact differentiable_const _), flatLaplacian]
  simp

private theorem flatFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
    ∀ y : Fin 2 → ℝ, y ∈ Set.Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
      |((fun _ : Fin 3 → ℝ => (1 : ℝ)) (i.insertNth s y)) ^ 3 - 1| ≤ (fun _ : ℕ => (0 : ℝ)) n ∧
      |conformalPartial (fun _ => (1 : ℝ)) i (i.insertNth s y)| ≤ 0 / (1 + (n : ℝ)) ^ 2 := by
  intro n i s _ y _
  simp [flatPartial]

/-- The flat factor discharges every hypothesis of the metric-curvature rigidity corollary,
with exact cube mass `0`. -/
example : ((0 : ℝ) = 0 ↔ ∀ x, conformalScalarCurvature (fun _ => (1 : ℝ)) x = 0) ∧
    ((0 : ℝ) < 0 ↔ ∃ x, 0 < conformalScalarCurvature (fun _ => (1 : ℝ)) x) :=
  conformal_cube_mass_rigidity_of_scalarCurvature (fun _ => 1) (differentiable_const _)
    (fun i => by rw [flatPartial]; exact differentiable_const _)
    (by rw [flatLaplacian]; exact continuous_const)
    (by rw [flatLaplacian]; exact integrable_zero _ _ _)
    (fun _ => one_pos) (fun x => (flatScalar x).ge) 0 le_rfl (fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds flatFace 0
    (tendsto_const_nhds.congr fun n => by
      simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial])

end CoelestisTest.GeneralRelativity
