import Coelestis.Electromagnetism.BiotSavart

/-! # EL-17 · Tests for the continuum magnetostatic statements -/

open Coelestis.Electromagnetism Space Matrix Set MeasureTheory

private theorem zero_magnetostaticPotential (μ₀ : ℝ) (K : Set (Space 3)) :
    magnetostaticPotential μ₀ K (fun _ => 0) = 0 := by
  ext x i
  simp [magnetostaticPotential]

/-- A zero current has zero Biot–Savart field. -/
example (μ₀ : ℝ) (K : Set (Space 3)) :
    biotSavartField μ₀ K (fun _ => 0) = 0 := by
  ext x i
  simp [biotSavartField, biotSavartKernel, WithLp.ofLp_zero]

/-- A nonzero continuous density on a compact ball of positive radius
admits an exterior observation point. -/
example : ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)) (x : Space 3),
    IsCompact K ∧ Continuous J ∧ 0 ∈ K ∧ J 0 ≠ 0 ∧ x ∉ K := by
  refine ⟨Metric.closedBall 0 (1 / 2), fun _ => EuclideanSpace.single 0 1,
    Space.basis 0, isCompact_closedBall _ _, continuous_const, ?_, ?_, ?_⟩
  · exact Metric.mem_closedBall_self (by norm_num)
  · intro h
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at hcoord
  · simpa [Metric.mem_closedBall, (Space.basis (d := 3)).norm_eq_one] using
      (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)

/-- Coulomb gauge, global C² regularity and the Poisson hypothesis hold
together for the zero current. -/
example (μ₀ : ℝ) (K : Set (Space 3)) :
    let J : Space 3 → EuclideanSpace ℝ (Fin 3) := fun _ => 0
    let A := magnetostaticPotential μ₀ K J
    (∀ x ∉ K, J x = 0) ∧ ContDiff ℝ 2 A ∧ (∇ ⬝ A) = 0 ∧
      (Δᵥ A) = fun x => -(μ₀ • J x) := by
  dsimp only
  rw [zero_magnetostaticPotential]
  refine ⟨(fun _ _ => rfl), contDiff_const, Space.div_zero, ?_⟩
  funext x
  ext i
  simp [Space.laplacianVec, Space.laplacian]

/-- A positive first-axis current and a unit second-axis displacement
give a positive third-axis kernel component. -/
example : biotSavartKernel (4 * Real.pi) (EuclideanSpace.single 0 1) (Space.basis 1) 2 = 1 := by
  simp [biotSavartKernel, (Space.basis (d := 3)).norm_eq_one,
    Real.pi_ne_zero, cross_apply, Matrix.cons_val, Space.basis_apply]
