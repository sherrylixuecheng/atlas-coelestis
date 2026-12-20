import CoelestisStatements.GeneralRelativity.ConformalMassSourceRigidity

/-!
# GR-16 · Scope-closed conformal cube-flux positivity assembly

This child assembles the conformally Euclidean Cartesian result only.  The
regularity, integrability, superharmonicity, uniform face normalization and
inverse-square face-gradient bounds are supplied as hypotheses.  It concludes
nonnegativity and the zero/nonzero source rigidity for the limiting cube flux.
It does not state or prove the general asymptotically flat positive mass
theorem, a scalar-curvature identity, or geometric ADM existence.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

theorem positive_mass_scope_closed (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hSuper : ∀ x, conformalLaplacian u x ≤ 0)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ n i s, |s| = (n : ℝ) → ∀ y : Fin 2 → ℝ,
      y ∈ Set.Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
      |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2)
    (m : ℝ) (hm : Tendsto (conformalCubeAdmMass u) atTop (𝓝 m)) :
    (m = 0 ↔ ∀ x, conformalLaplacian u x = 0) ∧
      (0 < m ↔ ∃ x, conformalLaplacian u x < 0) := by
  sorry

end Coelestis.GeneralRelativity
