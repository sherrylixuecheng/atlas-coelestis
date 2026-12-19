import CoelestisStatements.GeneralRelativity.ConformalMassSourceRigidity

/-!
# GR-16 · Rigidity for harmonic conformal factors on Cartesian space

A real twice differentiable conformal factor tends uniformly to a constant
outside large cubes. A small positive multiple of the squared Euclidean
length moves any strict excess into the interior of a compact cube. The
second derivative of the perturbed factor is nonpositive along each
coordinate at such a maximum, contradicting nonnegative Laplacian. Apply
the comparison to both signs. In the conformally Euclidean ADM setting,
zero mass therefore forces the normalized factor to be identically one.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.GeneralRelativity

/-- A harmonic factor approaching one uniformly at infinity is one everywhere. -/
theorem conformal_harmonic_factor_eq_one (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hHarmonic : ∀ x, conformalLaplacian u x = 0)
    (hInfinity : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x - 1| < ε) :
    ∀ x, u x = 1 := by
  sorry

/-- In the normalized, conformally Euclidean ADM class the exact cube-flux
limit vanishes precisely for the flat conformal factor. -/
theorem conformal_cube_mass_eq_zero_iff_flat (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0)
    (hInfinity : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x - 1| < ε)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2)
    (m : ℝ) (hMass : Tendsto (conformalCubeAdmMass u) atTop (𝓝 m)) :
    m = 0 ↔ ∀ x, u x = 1 := by
  sorry

end Coelestis.GeneralRelativity
