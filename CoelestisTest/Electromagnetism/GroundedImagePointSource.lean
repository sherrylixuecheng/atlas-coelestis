import Coelestis.Electromagnetism.GroundedImagePointSource
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # EL-18 · Nonzero weak point sources for the grounded plane and sphere -/

set_option autoImplicit false

open MeasureTheory Metric TopologicalSpace Coelestis.Electromagnetism
open scoped Distributions Laplacian

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "source" => (EuclideanSpace.single 0 (2 : ℝ) : 𝔼)
private def halfSpace : Opens 𝔼 :=
  ⟨{x : 𝔼 | 0 < x 0}, isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous⟩
private def exterior : Opens 𝔼 :=
  ⟨{x : 𝔼 | (1 : ℝ) < dist x 0},
    isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩

private theorem exists_test_value_one (Ω : Opens 𝔼) {y : 𝔼} (hy : y ∈ Ω) :
    ∃ φ : 𝓓(Ω, ℝ), φ y = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen y hy
  let bump : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : tsupport (bump : 𝔼 → ℝ) ⊆ Ω := by
    rw [bump.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball
  let φ : 𝓓(Ω, ℝ) := ⟨bump, bump.contDiff, bump.hasCompactSupport, hs⟩
  refine ⟨φ, bump.one_of_mem_closedBall ?_⟩
  change y ∈ closedBall y (r / 4)
  exact mem_closedBall_self (by positivity)

/-- A nonzero charge at height 2 paired against a test equal to 1 there. -/
example : ∃ φ : 𝓓(halfSpace, ℝ), φ source = 1 ∧
    (∫ x, groundedPlanePotential 0 3 source x * Δ (φ : 𝔼 → ℝ) x) = -12 * Real.pi := by
  have hy : 0 < source 0 := by norm_num
  obtain ⟨φ, hValue⟩ := exists_test_value_one halfSpace (y := source) (by exact hy)
  refine ⟨φ, hValue, ?_⟩
  calc
    _ = -4 * Real.pi * 3 * φ source := (grounded_plane_image_point_source 0 3 hy φ).2
    _ = -12 * Real.pi := by rw [hValue]; ring

/-- The same nonzero normalization for the exterior of the unit sphere. -/
example : ∃ φ : 𝓓(exterior, ℝ), φ source = 1 ∧
    (∫ x, groundedSpherePotential 0 1 3 source x * Δ (φ : 𝔼 → ℝ) x) = -12 * Real.pi := by
  have hy : (1 : ℝ) < dist source 0 := by norm_num [dist_zero_right, PiLp.norm_single]
  obtain ⟨φ, hValue⟩ := exists_test_value_one exterior (y := source) (by exact hy)
  refine ⟨φ, hValue, ?_⟩
  calc
    _ = -4 * Real.pi * 3 * φ source := (grounded_sphere_image_point_source 0 3 (by norm_num) hy φ).2
    _ = -12 * Real.pi := by rw [hValue]; ring
