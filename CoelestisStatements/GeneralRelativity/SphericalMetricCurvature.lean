import CoelestisStatements.GeneralRelativity.SphericalPositiveMass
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

/-- The generic Christoffel formula applied to the spherical three-metric gives `arealΓ`,
at every point and for every radial coefficient. -/
theorem christoffel_arealMetric (B : ℝ → ℝ) (a b c : Fin 3) (x : Coords 3) :
    christoffel (arealMetric B) (arealMetricInv B) a b c x = arealΓ B a b c x := by
  sorry

/-- The scalar curvature of `B dr² + r² dΩ²` computed from the metric:
`R = 2 B' / (r B²) + 2 (1 - B⁻¹) / r²`. -/
theorem arealMetricScalarCurvature_eq {B : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0)
    (hs : sin (x 1) ≠ 0) (hB0 : B (x 0) ≠ 0) (hB : DifferentiableAt ℝ B (x 0)) :
    arealMetricScalarCurvature B x =
      2 * deriv B (x 0) / (x 0 * B (x 0) ^ 2) + 2 * (1 - (B (x 0))⁻¹) / x 0 ^ 2 := by
  sorry

/-- For `B = f⁻¹` the metric scalar curvature is the coordinate formula used in GR-44. -/
theorem arealMetricScalarCurvature_inv_eq {f f' : ℝ → ℝ} {x : Coords 3} (hr : x 0 ≠ 0)
    (hs : sin (x 1) ≠ 0) (hf : f (x 0) ≠ 0) (hDeriv : HasDerivAt f (f' (x 0)) (x 0)) :
    arealMetricScalarCurvature (fun s => (f s)⁻¹) x = arealScalarCurvature f f' (x 0) := by
  sorry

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
  sorry

end Coelestis.GeneralRelativity
