import CoelestisStatements.GeneralRelativity.ConformalMassSourceRigidity
import GravityInLean.Curvature
import Mathlib.Tactic

/-!
# GR-16 · Scalar curvature of a conformally Euclidean three-metric from its Christoffel symbols

GR-58.1 (`conformal_cartesian_positive_mass`) and GR-64.1 (`conformal_cube_mass_rigidity`) take
superharmonicity `Δu ≤ 0` of the conformal factor as the stand-in for nonnegative scalar
curvature of `g = u⁴ δ`; the geometric curvature identity is outside those modules.

Here the metric `u⁴ δᵢⱼ` on Cartesian three-space is fed into the generic coordinate Christoffel
and Ricci formulas of the vendored GravityInLean library (`GravityInLean.christoffel`,
`GravityInLean.ricci`). With `φᵢ = 2 ∂ᵢu / u` the Christoffel symbols are
`Γᵃ_bc = δᵃ_c φ_b + δᵃ_b φ_c − δ_bc φ_a`, the scalar curvature `gᵇᵈ R_bd` is
`u⁻⁴ (−4 Σ ∂ₐφₐ − 2 Σ φₐ²)`, and substituting `φ` gives the classical identity

`R(u⁴ δ) = −8 u⁻⁵ Δu`,

for a positive factor whose first partials are differentiable. Consequently the conformal
positive-mass and rigidity theorems hold with `R ≥ 0` (computed from the metric) and `u > 0`
in place of `Δu ≤ 0`; the original theorems are kept unchanged.

Outside this module: nonconformal metrics, the coordinate-invariant ADM mass and the general
positive mass theorem of Schoen–Yau and Witten.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GravityInLean Filter Set MeasureTheory
open scoped Topology

/-- The conformally Euclidean three-metric `u⁴ δᵢⱼ`. -/
noncomputable def conformalMetric (u : (Fin 3 → ℝ) → ℝ) : Fin 3 → Fin 3 → Coords 3 → ℝ :=
  diag fun _ y => u y ^ 4

/-- Its inverse `u⁻⁴ δᵢⱼ`. -/
noncomputable def conformalMetricInv (u : (Fin 3 → ℝ) → ℝ) : Fin 3 → Fin 3 → Coords 3 → ℝ :=
  diag fun _ y => (u y ^ 4)⁻¹

/-- Scalar curvature `gᵇᵈ R_bd` of `u⁴ δ`, from the generic coordinate Christoffel and Ricci
formulas. -/
noncomputable def conformalScalarCurvature (u : (Fin 3 → ℝ) → ℝ) (x : Coords 3) : ℝ :=
  ∑ b, ∑ d, conformalMetricInv u b d x *
    ricci (christoffel (conformalMetric u) (conformalMetricInv u)) b d x

/-- Kronecker delta. -/
def conformalKron (a b : Fin 3) : ℝ := if a = b then 1 else 0

/-- Logarithmic gradient `φᵢ = 2 ∂ᵢu / u` (so that `u⁴ = e^{2·(2 log u)}`). -/
noncomputable def conformalLogGrad (u : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  2 * conformalPartial u i y / u y

/-- The Christoffel table of `u⁴ δ`, written out. -/
noncomputable def conformalΓ (u : (Fin 3 → ℝ) → ℝ) (a b c : Fin 3) (y : Coords 3) : ℝ :=
  conformalKron a c * conformalLogGrad u b y + conformalKron a b * conformalLogGrad u c y -
    conformalKron b c * conformalLogGrad u a y

/-- The generic Christoffel formula applied to `u⁴ δ` gives `conformalΓ`. -/
theorem christoffel_conformalMetric {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) :
    christoffel (conformalMetric u) (conformalMetricInv u) = conformalΓ u := by
  sorry

/-- **Scalar curvature of a conformally Euclidean three-metric**, computed from the metric:
`R(u⁴ δ) = −8 u⁻⁵ Δu`. -/
theorem conformalScalarCurvature_eq {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (x : Coords 3) :
    conformalScalarCurvature u x = -8 * conformalLaplacian u x / u x ^ 5 := by
  sorry

/-- GR-58.1 with nonnegative metric scalar curvature and a positive factor in place of
superharmonicity: the exact conformal cube flux has a nonnegative limit. -/
theorem conformal_cartesian_positive_mass_of_scalarCurvature (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hPos : ∀ x, 0 < u x)
    (hScalar : ∀ x, 0 ≤ conformalScalarCurvature u x)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) ∧
    Tendsto (conformalCubeAdmMass u) atTop
      (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  sorry

/-- GR-64.1 with nonnegative metric scalar curvature: the limiting cube-flux mass vanishes
exactly when the metric is scalar-flat, and is positive exactly when the scalar curvature is
positive somewhere. -/
theorem conformal_cube_mass_rigidity_of_scalarCurvature (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hPos : ∀ x, 0 < u x)
    (hScalar : ∀ x, 0 ≤ conformalScalarCurvature u x)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2)
    (m : ℝ) (hMass : Tendsto (conformalCubeAdmMass u) atTop (𝓝 m)) :
    (m = 0 ↔ ∀ x, conformalScalarCurvature u x = 0) ∧
      (0 < m ↔ ∃ x, 0 < conformalScalarCurvature u x) := by
  sorry

end Coelestis.GeneralRelativity
