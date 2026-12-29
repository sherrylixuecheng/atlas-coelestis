import LiebThirring.Analysis.FundamentalSolutionIntegrability

/-!
# EA-14 · Weak Laplacian of the Euclidean radius kernel

For compactly supported twice continuously differentiable tests in three
Euclidean dimensions, the weak Laplacian of the distance to any fixed
pole is twice the inverse distance. A smooth radius regularization and
dominated convergence pass the Laplacian identity across the pole.
This kernel occurs in the scalar-potential representation of the elastic
inclusion of Eshelby (1957), DOI 10.1098/rspa.1957.0133, cited as background.
The statement concerns the kernel needed for the nonscalar route.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open InnerProductSpace Laplacian LiebThirring MeasureTheory

namespace Coelestis.Elasticity

/-- The radius kernel pairs with the Laplacian as twice the inverse-radius kernel. -/
theorem eshelby_radius_weak_poisson (y : Position) (φ : Position → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, ‖x - y‖ * Δ φ x) = ∫ x, (2 * ‖x - y‖⁻¹) * φ x := by
  sorry

end Coelestis.Elasticity
