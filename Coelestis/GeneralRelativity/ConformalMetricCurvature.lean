import Coelestis.GeneralRelativity.ConformalMassSourceRigidity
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

/-- The metric agrees with the component function used by the conformal ADM modules. -/
theorem conformalMetric_eq_component (u : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    conformalMetric u i j x = conformalMetricComponent u i j x := rfl

/-- Kronecker delta. -/
def conformalKron (a b : Fin 3) : ℝ := if a = b then 1 else 0

/-- Logarithmic gradient `φᵢ = 2 ∂ᵢu / u` (so that `u⁴ = e^{2·(2 log u)}`). -/
noncomputable def conformalLogGrad (u : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  2 * conformalPartial u i y / u y

/-- The Christoffel table of `u⁴ δ`, written out. -/
noncomputable def conformalΓ (u : (Fin 3 → ℝ) → ℝ) (a b c : Fin 3) (y : Coords 3) : ℝ :=
  conformalKron a c * conformalLogGrad u b y + conformalKron a b * conformalLogGrad u c y -
    conformalKron b c * conformalLogGrad u a y

/-- Along a coordinate line a differentiable function has derivative its partial derivative. -/
theorem conformal_line_hasDerivAt {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    HasDerivAt (fun s => F (Function.update x i s)) (conformalPartial F i x) (x i) := by
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

/-- GravityInLean's coordinate slope is the partial derivative for a differentiable function. -/
theorem conformal_slope_eq_partial {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    GravityInLean.slope i F x = conformalPartial F i x :=
  (conformal_line_hasDerivAt hF i).deriv

theorem conformalLogGrad_differentiable {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i)) (i : Fin 3) :
    Differentiable ℝ (conformalLogGrad u i) := fun y => by
  show DifferentiableAt ℝ (fun y => 2 * conformalPartial u i y / u y) y
  simp only [div_eq_mul_inv]
  exact (((hDiff i) y).const_mul 2).mul ((hu y).inv (hne y))

/-- The generic Christoffel formula applied to `u⁴ δ` gives `conformalΓ`. -/
theorem christoffel_conformalMetric {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) :
    christoffel (conformalMetric u) (conformalMetricInv u) = conformalΓ u := by
  funext a b c y
  have hs : ∀ k, GravityInLean.slope k (fun y => u y ^ 4) y =
      4 * u y ^ 3 * conformalPartial u k y := by
    intro k
    have h := (conformal_line_hasDerivAt (hu y) k).pow 4
    simp only [Function.update_eq_self] at h
    rw [GravityInLean.slope]
    exact h.deriv.trans (by norm_num)
  rw [conformalMetricInv, christoffel_diag]
  simp only [conformalMetric, slope_diag, hs]
  have hy := hne y
  simp only [conformalΓ, conformalKron, conformalLogGrad]
  split_ifs <;> field_simp <;> ring

/-- Coordinate slopes of the Christoffel table. -/
theorem slope_conformalΓ {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) (hne : ∀ y, u y ≠ 0)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i)) (a a' b c : Fin 3) (x : Coords 3) :
    GravityInLean.slope a (conformalΓ u a' b c) x =
      conformalKron a' c * conformalPartial (conformalLogGrad u b) a x +
        conformalKron a' b * conformalPartial (conformalLogGrad u c) a x -
        conformalKron b c * conformalPartial (conformalLogGrad u a') a x := by
  have hφ := conformalLogGrad_differentiable hu hne hDiff
  have h := (((conformal_line_hasDerivAt (hφ b x) a).const_mul (conformalKron a' c)).add
    ((conformal_line_hasDerivAt (hφ c x) a).const_mul (conformalKron a' b))).sub
    ((conformal_line_hasDerivAt (hφ a' x) a).const_mul (conformalKron b c))
  exact h.deriv

/-- Scalar curvature in terms of the logarithmic gradient:
`R = u⁻⁴ (−4 Σ ∂ₐφₐ − 2 Σ φₐ²)`. -/
theorem conformalScalarCurvature_eq_logGrad {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (x : Coords 3) :
    conformalScalarCurvature u x = (u x ^ 4)⁻¹ *
      (-4 * ∑ a, conformalPartial (conformalLogGrad u a) a x -
        2 * ∑ a, conformalLogGrad u a x ^ 2) := by
  unfold conformalScalarCurvature
  rw [christoffel_conformalMetric hu hne]
  simp only [Fin.sum_univ_three, conformalMetricInv, diag, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_mul, add_zero, zero_add]
  simp only [ricci, Fin.sum_univ_three, slope_conformalΓ hu hne hDiff]
  simp only [conformalΓ, conformalKron, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Partial derivative of the logarithmic gradient along its own direction. -/
theorem partial_conformalLogGrad {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (a : Fin 3) (x : Fin 3 → ℝ) :
    conformalPartial (conformalLogGrad u a) a x =
      2 * (conformalPartial (conformalPartial u a) a x * u x - conformalPartial u a x ^ 2) /
        u x ^ 2 := by
  rw [← conformal_slope_eq_partial (conformalLogGrad_differentiable hu hne hDiff a x)]
  have hx : u (Function.update x a (x a)) ≠ 0 := by
    rw [Function.update_eq_self]; exact hne x
  have h := ((conformal_line_hasDerivAt ((hDiff a) x) a).const_mul 2).fun_div
    (conformal_line_hasDerivAt (hu x) a) hx
  simp only [Function.update_eq_self] at h
  have hx' := hne x
  show deriv (fun s => 2 * conformalPartial u a (Function.update x a s) /
    u (Function.update x a s)) (x a) = _
  rw [h.deriv]
  field_simp

/-- **Scalar curvature of a conformally Euclidean three-metric**, computed from the metric:
`R(u⁴ δ) = −8 u⁻⁵ Δu`. -/
theorem conformalScalarCurvature_eq {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (x : Coords 3) :
    conformalScalarCurvature u x = -8 * conformalLaplacian u x / u x ^ 5 := by
  rw [conformalScalarCurvature_eq_logGrad hu hne hDiff x, conformalLaplacian]
  simp only [Fin.sum_univ_three, partial_conformalLogGrad hu hne hDiff, conformalLogGrad]
  have hx := hne x
  field_simp
  ring

/-- The Laplacian in terms of the metric scalar curvature: `Δu = −u⁵ R / 8`. -/
theorem conformalLaplacian_eq_scalarCurvature {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hne : ∀ y, u y ≠ 0) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (x : Fin 3 → ℝ) :
    conformalLaplacian u x = -(u x ^ 5 * conformalScalarCurvature u x) / 8 := by
  rw [conformalScalarCurvature_eq hu hne hDiff x]
  have hx := hne x
  field_simp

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
  have hne : ∀ y, u y ≠ 0 := fun y => (hPos y).ne'
  refine conformal_cartesian_positive_mass u hu hDiff hInt (fun x => ?_) A hA η hη hLimit hFace
  rw [conformalLaplacian_eq_scalarCurvature hu hne hDiff x]
  have := mul_nonneg (pow_pos (hPos x) 5).le (hScalar x)
  linarith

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
  have hne : ∀ y, u y ≠ 0 := fun y => (hPos y).ne'
  have hLap := conformalLaplacian_eq_scalarCurvature hu hne hDiff
  have hSuper : ∀ x, conformalLaplacian u x ≤ 0 := fun x => by
    rw [hLap x]
    have := mul_nonneg (pow_pos (hPos x) 5).le (hScalar x)
    linarith
  obtain ⟨hZero, hPositive⟩ := conformal_cube_mass_rigidity u hu hDiff hContinuous hIntegrable
    hSuper A hA η hη hLimit hFace m hMass
  have hZeroIff : ∀ x, conformalLaplacian u x = 0 ↔ conformalScalarCurvature u x = 0 := by
    intro x
    rw [hLap x]
    have h5 : u x ^ 5 ≠ 0 := pow_ne_zero 5 (hne x)
    constructor
    · intro h
      have : u x ^ 5 * conformalScalarCurvature u x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h5
    · intro h; rw [h]; simp
  have hNegIff : ∀ x, conformalLaplacian u x < 0 ↔ 0 < conformalScalarCurvature u x := by
    intro x
    rw [hLap x]
    have h5 : 0 < u x ^ 5 := pow_pos (hPos x) 5
    constructor
    · intro h
      have : 0 < u x ^ 5 * conformalScalarCurvature u x := by linarith
      exact pos_of_mul_pos_right this h5.le
    · intro h
      have := mul_pos h5 h
      linarith
  exact ⟨hZero.trans (forall_congr' hZeroIff), hPositive.trans (exists_congr hNegIff)⟩

end Coelestis.GeneralRelativity
