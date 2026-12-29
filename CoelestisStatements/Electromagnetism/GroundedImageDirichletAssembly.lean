import CoelestisStatements.Electromagnetism.Earnshaw
import CoelestisStatements.Electromagnetism.ElectrostaticUniqueness

/-!
# Grounded electrostatic images with decay at infinity (EL-18)

A regular correction to the Coulomb pole is harmonic on the domain, continuous on its
closure, prescribed on the boundary, and vanishes along the closure at infinity.
Truncate the closure by a large ball. A quadratic perturbation moves each extremum of
a harmonic difference to the physical boundary or to the truncating sphere. The
decay assumption controls the latter, proving uniqueness without an energy integral.
For a grounded coordinate plane and the exterior of a grounded sphere, the registered
image formulas realize the unique correction. The point-source strength is fixed
through the prescribed Coulomb pole; the weak Poisson equation is outside this scope.
-/

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped Laplacian Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Classical Dirichlet data for the regular correction, with decay relative to the closed domain. -/
structure GroundedCoulombCorrection (Ω : Set 𝔼) (pole w : 𝔼 → ℝ) : Prop where
  harmonic : HarmonicOnNhd w Ω
  continuous : ContinuousOn w (closure Ω)
  boundary : EqOn w (fun x ↦ -pole x) (frontier Ω)
  decay : Tendsto w (cocompact 𝔼 ⊓ 𝓟 (closure Ω)) (𝓝 0)

/-- Two decaying regular corrections with the same boundary data coincide on the closed domain. -/
theorem grounded_coulomb_correction_unique {Ω : Set 𝔼} {pole u v : 𝔼 → ℝ}
    (hOpen : IsOpen Ω) (hu : GroundedCoulombCorrection Ω pole u)
    (hv : GroundedCoulombCorrection Ω pole v) : EqOn u v (closure Ω) := by
  sorry

/-- The plane image gives the unique regular correction to a Coulomb pole above a grounded plane. -/
theorem grounded_plane_image_dirichlet (i : Fin 3) (q : ℝ) {y : 𝔼} (hy : 0 < y i) :
    let Ω : Set 𝔼 := {x | 0 < x i}
    let pole : 𝔼 → ℝ := fun x ↦ q / dist x y
    let image := groundedPlanePotential i q y - pole
    GroundedCoulombCorrection Ω pole image ∧
      ∀ w, GroundedCoulombCorrection Ω pole w → EqOn w image (closure Ω) := by
  sorry

/-- The Kelvin image gives the unique regular correction to a Coulomb pole outside a grounded sphere. -/
theorem grounded_sphere_image_dirichlet (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Set 𝔼 := {x | R < dist x c}
    let pole : 𝔼 → ℝ := fun x ↦ q / dist x y
    let image := groundedSpherePotential c R q y - pole
    GroundedCoulombCorrection Ω pole image ∧
      ∀ w, GroundedCoulombCorrection Ω pole w → EqOn w image (closure Ω) := by
  sorry

end Coelestis.Electromagnetism
