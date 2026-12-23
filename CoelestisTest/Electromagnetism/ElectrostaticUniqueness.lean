import Coelestis.Electromagnetism.ElectrostaticUniqueness
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Non-vacuity checks and image-charge known answers for EL-18. -/

noncomputable section

open Set MeasureTheory
open scoped Laplacian
open Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private def unitBall : Set 𝔼 := Metric.ball 0 1

private theorem unitBall_boundary_nonempty : (frontier unitBall).Nonempty := by
  unfold unitBall
  rw [frontier_ball _ (by norm_num)]
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  simp [PiLp.norm_single]

-- The two constant potentials have coincident source and Neumann data and
-- differ by a nonzero constant on a nonempty domain.
example : ∃ c : ℝ, EqOn (fun _ : 𝔼 ↦ (3 : ℝ)) (fun _ ↦ c) (closure unitBall) := by
  simpa [Pi.sub_def] using electrostatic_neumann_unique (Ω := unitBall) (σ := μH[2]) (normal := id)
    (u := fun _ ↦ 3) (v := fun _ ↦ 0)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    contDiff_const contDiff_const (by simp [EqOn]) (by simp) (by simp [Pi.sub_def])
    (by simp [electrostaticGreenIdentity, electrostaticBoundaryPairing, Pi.sub_def])

-- A constant Dirichlet solution meets the hypotheses on the same unit ball.
example : EqOn (fun _ : 𝔼 ↦ (3 : ℝ)) (fun _ ↦ 3) (closure unitBall) := by
  exact electrostatic_dirichlet_unique (Ω := unitBall) (σ := μH[2]) (normal := id)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected unitBall_boundary_nonempty
    contDiff_const contDiff_const (by simp [EqOn]) (by simp [EqOn]) (by simp)
    (by simp [electrostaticGreenIdentity, electrostaticBoundaryPairing])

-- A unit charge two units above the plane produces 1 - 1/3 at height 1.
example : groundedPlanePotential 0 1 (EuclideanSpace.single 0 2)
    (EuclideanSpace.single 0 1) = (2 : ℝ) / 3 := by
  rw [groundedPlanePotential, PDE.Common.coordinateReflection_single_same]
  norm_num [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]

-- The Kelvin image for source radius 2 and sphere radius 1 has radius 1/2.
example : dist (EuclideanGeometry.inversion (0 : 𝔼) 1 (EuclideanSpace.single 0 2)) 0 =
    (1 : ℝ) / 2 := by
  rw [EuclideanGeometry.dist_inversion_center]
  norm_num [PiLp.norm_single]

-- The unit-radius sphere has zero potential in the direction of the charge.
example : groundedSpherePotential (0 : 𝔼) 1 1 (EuclideanSpace.single 0 2)
    (EuclideanSpace.single 0 1) = 0 := by
  refine (grounded_sphere_image (0 : 𝔼) (R := 1) 1
    (y := EuclideanSpace.single 0 2) (by norm_num) ?_).2 _ ?_
  · norm_num [PiLp.norm_single]
  · simp [PiLp.norm_single]

/-- The non-constant harmonic potential `w(x) = x₀ x₁`. -/
private def saddle (x : 𝔼) : ℝ := x 0 * x 1

private theorem contDiff_saddle : ContDiff ℝ 2 saddle :=
  (EuclideanSpace.proj (0 : Fin 3) : 𝔼 →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj (1 : Fin 3) : 𝔼 →L[ℝ] ℝ).contDiff

-- Non-constant data: two solutions with the same source and the same non-constant boundary
-- values `x₀ x₁` on the unit sphere coincide on the closed ball (the difference vanishes, so
-- the energy and Green hypotheses hold for it).
example : EqOn saddle saddle (closure unitBall) :=
  electrostatic_dirichlet_unique (Ω := unitBall) (σ := μH[2]) (normal := id)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected unitBall_boundary_nonempty
    contDiff_saddle contDiff_saddle (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
    (by simp [electrostaticGreenIdentity, electrostaticBoundaryPairing])

-- The Neumann theorem with the same non-constant data fixes the difference to a constant.
example : ∃ c : ℝ, EqOn (saddle - saddle) (fun _ ↦ c) (closure unitBall) :=
  electrostatic_neumann_unique (Ω := unitBall) (σ := μH[2]) (normal := id)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    contDiff_saddle contDiff_saddle (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
    (by simp [electrostaticGreenIdentity, electrostaticBoundaryPairing])
