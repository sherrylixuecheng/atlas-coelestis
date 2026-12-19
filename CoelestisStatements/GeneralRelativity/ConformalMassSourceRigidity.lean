import CoelestisStatements.GeneralRelativity.ConformalCartesianPositiveMass

/-!
# GR-16 · Zero-mass characterization of the conformal source

The ADM cube flux from the conformally Euclidean construction has a
nonnegative integral limit. A continuous nonpositive Laplacian is
determined to vanish everywhere when that limiting mass is zero, because
Euclidean volume is positive on nonempty open sets. Thus even one point
of negative Laplacian implies strictly positive mass. The general metric
theorem and the deduction of a constant conformal factor from harmonicity
and asymptotic data remain separate.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.GeneralRelativity

/-- The normalized source integral vanishes exactly for a harmonic factor. -/
theorem conformal_mass_source_eq_zero_iff (u : (Fin 3 → ℝ) → ℝ)
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0) :
    -(∫ x, conformalLaplacian u x) / (2 * Real.pi) = 0 ↔
      ∀ x, conformalLaplacian u x = 0 := by
  sorry

/-- A limit of the exact weighted flux vanishes exactly when the
conformal source vanishes, and is strictly positive if it is nonzero. -/
theorem conformal_cube_mass_rigidity (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2)
    (m : ℝ) (hMass : Tendsto (conformalCubeAdmMass u) atTop (𝓝 m)) :
    (m = 0 ↔ ∀ x, conformalLaplacian u x = 0) ∧
      (0 < m ↔ ∃ x, conformalLaplacian u x < 0) := by
  sorry

end Coelestis.GeneralRelativity
