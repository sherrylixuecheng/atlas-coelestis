import Coelestis.GeneralRelativity.SphericalPositiveMass
import GravityInLean.RoundSpacetime
import Mathlib.Tactic

/-!
# GR-16 · Scalar curvature of the spherical areal metric from its Christoffel symbols

GR-44.2 (`arealHawkingMass_bounds_and_rigidity`) takes nonnegativity of the coordinate formula
`arealScalarCurvature f f' r = 2 (1 - f - r f') / r²` as its curvature hypothesis; the module
docstring there leaves the geometric curvature calculation outside the model.

Here the three-dimensional time-symmetric spherical metric
`B(r) dr² + r² dθ² + r² sin²θ dφ²` (coordinates `x 0 = r`, `x 1 = θ`, `x 2 = φ`) is fed into the
generic coordinate Christoffel and Ricci formulas of the vendored GravityInLean library
(`GravityInLean.christoffel`, `GravityInLean.ricci`, any dimension, defined by the textbook
formulas). We compute the Christoffel table (no conditions), the three diagonal Ricci components
away from the centre and the poles, and the scalar curvature `gᵇᵈ R_bd`:

`R = 2 B' / (r B²) + 2 (1 - B⁻¹) / r²`.

For `B = f⁻¹` this is exactly `arealScalarCurvature f f' r`. Consequently GR-44.2 holds with its
curvature hypothesis replaced by nonnegativity of the scalar curvature computed from the metric,
under the additional nondegeneracy `f r ≠ 0` for `r > 0` that makes the metric defined
(`arealHawkingMass_bounds_and_rigidity_of_metric`).

Outside this module: the coordinate-invariant ADM mass, nonspherical or non-time-symmetric data,
and the general positive mass theorem of Schoen–Yau and Witten.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GravityInLean Real Filter Set
open scoped Topology

/-- A function `F(r) H(θ)` on the three coordinates `(r, θ, φ)`. -/
noncomputable def arealSep (F H : ℝ → ℝ) (x : Coords 3) : ℝ := F (x 0) * H (x 1)

theorem slope_arealSep_r (F H : ℝ → ℝ) (x : Coords 3) :
    slope 0 (arealSep F H) x = deriv F (x 0) * H (x 1) := by
  simp [GravityInLean.slope, arealSep, deriv_mul_const_field]

theorem slope_arealSep_θ (F H : ℝ → ℝ) (x : Coords 3) :
    slope 1 (arealSep F H) x = F (x 0) * deriv H (x 1) := by
  simp [GravityInLean.slope, arealSep, deriv_const_mul_field]

theorem slope_arealSep_φ (F H : ℝ → ℝ) (x : Coords 3) : slope 2 (arealSep F H) x = 0 := by
  simp [GravityInLean.slope, arealSep]

/-- The radial factor of the diagonal entries `B`, `r²`, `r²`. -/
noncomputable def arealGr (B : ℝ → ℝ) (i : Fin 3) : ℝ → ℝ := if i = 0 then B else sqF

/-- The polar factor of the diagonal entries `1`, `1`, `sin²θ`. -/
noncomputable def arealGθ (i : Fin 3) : ℝ → ℝ := if i = 2 then sin2 else constOne

/-- Diagonal entries of the spatial metric `B dr² + r² dθ² + r² sin²θ dφ²`. -/
noncomputable def arealDiag (B : ℝ → ℝ) (i : Fin 3) : Coords 3 → ℝ :=
  arealSep (arealGr B i) (arealGθ i)

/-- The time-symmetric spherical three-metric `B(r) dr² + r² dΩ²`. -/
noncomputable def arealMetric (B : ℝ → ℝ) : Fin 3 → Fin 3 → Coords 3 → ℝ := diag (arealDiag B)

/-- Its inverse, entrywise reciprocal on the diagonal. -/
noncomputable def arealMetricInv (B : ℝ → ℝ) : Fin 3 → Fin 3 → Coords 3 → ℝ :=
  diag fun i x => (arealDiag B i x)⁻¹

/-- Scalar curvature `gᵇᵈ R_bd` of the spherical three-metric, from the generic coordinate
Christoffel and Ricci formulas. -/
noncomputable def arealMetricScalarCurvature (B : ℝ → ℝ) (x : Coords 3) : ℝ :=
  ∑ b, ∑ d, arealMetricInv B b d x *
    ricci (christoffel (arealMetric B) (arealMetricInv B)) b d x

/-- Radial factor of the Christoffel table. -/
noncomputable def arealΓr (B : ℝ → ℝ) (a b c : Fin 3) : ℝ → ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then rF B
  else if a = 0 ∧ ((b = 1 ∧ c = 1) ∨ (b = 2 ∧ c = 2)) then sF B
  else if (a = 1 ∧ ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0)))
      ∨ (a = 2 ∧ ((b = 0 ∧ c = 2) ∨ (b = 2 ∧ c = 0))) then uF
  else if (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ ((b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1))) then oneR
  else constZero

/-- Polar factor of the Christoffel table. -/
noncomputable def arealΓθ (a b c : Fin 3) : ℝ → ℝ :=
  if a = 0 ∧ b = 2 ∧ c = 2 then sin2
  else if a = 1 ∧ b = 2 ∧ c = 2 then scF
  else if a = 2 ∧ ((b = 0 ∧ c = 2) ∨ (b = 2 ∧ c = 0)) then oneθ
  else if a = 2 ∧ ((b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1)) then cotF
  else constOne

/-- The Christoffel table of the spherical three-metric, written out. -/
noncomputable def arealΓ (B : ℝ → ℝ) (a b c : Fin 3) : Coords 3 → ℝ :=
  arealSep (arealΓr B a b c) (arealΓθ a b c)

theorem arealΓ_apply (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    arealΓ B a b c x = arealΓr B a b c (x 0) * arealΓθ a b c (x 1) := rfl

/-- The generic Christoffel formula applied to the spherical three-metric gives `arealΓ`,
at every point and for every radial coefficient. -/
theorem christoffel_arealMetric (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    christoffel (arealMetric B) (arealMetricInv B) a b c x = arealΓ B a b c x := by
  simp only [arealMetricInv, christoffel_diag, arealMetric, slope_diag]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (conv_lhs =>
      simp [arealDiag, arealSep, slope_arealSep_r, slope_arealSep_θ, slope_arealSep_φ,
        arealGr, arealGθ, deriv_sqF, deriv_sin2, deriv_constOne, sqF, sin2, constOne]) <;>
    (conv_rhs =>
      simp [arealΓ_apply, arealΓr, arealΓθ, rF, sF, uF, oneR, scF, cotF, oneθ, sin2,
        constOne, constZero]) <;>
    ring

theorem christoffel_arealMetric_eq (B : ℝ → ℝ) :
    christoffel (arealMetric B) (arealMetricInv B) = arealΓ B := by
  funext a b c x
  exact christoffel_arealMetric B a b c x

theorem slope_arealΓ_r (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    slope 0 (arealΓ B a b c) x = deriv (arealΓr B a b c) (x 0) * arealΓθ a b c (x 1) :=
  slope_arealSep_r _ _ x

theorem slope_arealΓ_θ (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    slope 1 (arealΓ B a b c) x = arealΓr B a b c (x 0) * deriv (arealΓθ a b c) (x 1) :=
  slope_arealSep_θ _ _ x

theorem slope_arealΓ_φ (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    slope 2 (arealΓ B a b c) x = 0 :=
  slope_arealSep_φ _ _ x

/-- Radial Ricci component `R_rr = B' / (r B)`. -/
theorem ricci_arealΓ_rr {B : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0) (hs : sin (x 1) ≠ 0)
    (hB0 : B (x 0) ≠ 0) :
    ricci (arealΓ B) 0 0 x = deriv B (x 0) / (x 0 * B (x 0)) := by
  have dU := (hasDerivAt_uF hr).deriv
  simp only [ricci, Fin.sum_univ_three, slope_arealΓ_r, slope_arealΓ_θ, slope_arealΓ_φ,
    arealΓ_apply]
  conv_lhs => simp [arealΓr, arealΓθ, deriv_constOne, deriv_constZero, constOne, constZero, dU]
  simp only [rF, uF, oneθ]
  field_simp
  ring

/-- Polar Ricci component `R_θθ = 1 - B⁻¹ + r B' / (2 B²)`. -/
theorem ricci_arealΓ_θθ {B : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0) (hs : sin (x 1) ≠ 0)
    (hB0 : B (x 0) ≠ 0) (hB : DifferentiableAt ℝ B (x 0)) :
    ricci (arealΓ B) 1 1 x =
      1 - (B (x 0))⁻¹ + x 0 * deriv B (x 0) / (2 * B (x 0) ^ 2) := by
  have dS := (hasDerivAt_sF hB hB0).deriv
  have dcot := (hasDerivAt_cotF hs).deriv
  simp only [ricci, Fin.sum_univ_three, slope_arealΓ_r, slope_arealΓ_θ, slope_arealΓ_φ,
    arealΓ_apply]
  conv_lhs => simp [arealΓr, arealΓθ, deriv_constOne, deriv_constZero, constOne, constZero,
    dS, dcot]
  simp only [rF, sF, uF, oneR, oneθ, cotF]
  field_simp
  ring

/-- Azimuthal Ricci component `R_φφ = sin²θ R_θθ`. -/
theorem ricci_arealΓ_φφ {B : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0) (hs : sin (x 1) ≠ 0)
    (hB0 : B (x 0) ≠ 0) (hB : DifferentiableAt ℝ B (x 0)) :
    ricci (arealΓ B) 2 2 x =
      sin (x 1) ^ 2 * (1 - (B (x 0))⁻¹ + x 0 * deriv B (x 0) / (2 * B (x 0) ^ 2)) := by
  have dS := (hasDerivAt_sF hB hB0).deriv
  have dsc := (hasDerivAt_scF (x 1)).deriv
  simp only [ricci, Fin.sum_univ_three, slope_arealΓ_r, slope_arealΓ_θ, slope_arealΓ_φ,
    arealΓ_apply]
  conv_lhs => simp [arealΓr, arealΓθ, deriv_constOne, deriv_constZero, constOne, constZero,
    dS, dsc]
  simp only [rF, sF, uF, oneR, oneθ, sin2, scF, cotF]
  field_simp
  ring

/-- The scalar curvature of `B dr² + r² dΩ²` computed from the metric:
`R = 2 B' / (r B²) + 2 (1 - B⁻¹) / r²`. -/
theorem arealMetricScalarCurvature_eq {B : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0)
    (hs : sin (x 1) ≠ 0) (hB0 : B (x 0) ≠ 0) (hB : DifferentiableAt ℝ B (x 0)) :
    arealMetricScalarCurvature B x =
      2 * deriv B (x 0) / (x 0 * B (x 0) ^ 2) + 2 * (1 - (B (x 0))⁻¹) / x 0 ^ 2 := by
  unfold arealMetricScalarCurvature
  rw [christoffel_arealMetric_eq]
  simp only [Fin.sum_univ_three, arealMetricInv, diag]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
  rw [ricci_arealΓ_rr hr hs hB0, ricci_arealΓ_θθ hr hs hB0 hB, ricci_arealΓ_φφ hr hs hB0 hB]
  simp only [arealDiag, arealSep, arealGr, arealGθ, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    sqF, sin2, constOne]
  field_simp
  ring

/-- For `B = f⁻¹` the metric scalar curvature is the coordinate formula used in GR-44. -/
theorem arealMetricScalarCurvature_inv_eq {f f' : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0)
    (hs : sin (x 1) ≠ 0) (hf : f (x 0) ≠ 0) (hDeriv : HasDerivAt f (f' (x 0)) (x 0)) :
    arealMetricScalarCurvature (fun s => (f s)⁻¹) x = arealScalarCurvature f f' (x 0) := by
  have hInv : HasDerivAt (fun s => (f s)⁻¹) (-f' (x 0) / f (x 0) ^ 2) (x 0) := hDeriv.inv hf
  rw [arealMetricScalarCurvature_eq (B := fun s => (f s)⁻¹) hr hs (inv_ne_zero hf)
    hInv.differentiableAt, hInv.deriv,
    arealScalarCurvature]
  field_simp
  ring

/-- GR-44.2 with its curvature hypothesis taken from the metric: if the scalar curvature of
`dr² / f + r² dΩ²`, computed from its Christoffel symbols, is nonnegative away from the centre and
the poles, then the Hawking masses lie between zero and their limit, the limit is nonnegative, and
it vanishes exactly when the metric is Euclidean on the positive ray. -/
theorem arealHawkingMass_bounds_and_rigidity_of_metric {f f' : ℝ → ℝ} {M : ℝ}
    (hCentre : ContinuousWithinAt f (Ici 0) 0)
    (hDeriv : ∀ r > 0, HasDerivAt f (f' r) r)
    (hNondegenerate : ∀ r > 0, f r ≠ 0)
    (hCurvature : ∀ x : Coords 3, 0 < x 0 → sin (x 1) ≠ 0 →
      0 ≤ arealMetricScalarCurvature (fun s => (f s)⁻¹) x)
    (hLimit : Tendsto (arealHawkingMass f) atTop (𝓝 M)) :
    0 ≤ M ∧ (∀ r ≥ 0, 0 ≤ arealHawkingMass f r ∧ arealHawkingMass f r ≤ M) ∧
      (M = 0 ↔ ∀ r > 0, f r = 1) := by
  refine arealHawkingMass_bounds_and_rigidity hCentre hDeriv (fun r hr => ?_) hLimit
  have hEquator : sin ((![r, π / 2, 0] : Coords 3) 1) ≠ 0 := by simp
  have hRadius : (![r, π / 2, 0] : Coords 3) 0 = r := rfl
  have h := hCurvature ![r, π / 2, 0] hr hEquator
  rw [arealMetricScalarCurvature_inv_eq (by rw [hRadius]; exact hr.ne') hEquator
    (by rw [hRadius]; exact hNondegenerate r hr) (by rw [hRadius]; exact hDeriv r hr)] at h
  simpa [hRadius] using h

end Coelestis.GeneralRelativity
