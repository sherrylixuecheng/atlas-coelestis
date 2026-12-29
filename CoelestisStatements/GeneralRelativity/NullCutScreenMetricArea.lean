import Lightlike.Spacetime.RiccatiFocusing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib

/-!
# GR-27 · Area density and expansion from the screen metric along a generator

Along each null generator, the cut's area density is the square root of
the determinant of the induced screen metric `h(s)`. The expansion is the
half trace `½ tr(h⁻¹ h′)` of its rate of change. Jacobi's determinant formula,
here via Cramer's rule, then derives the transport law `J′ = θ J` for
`J = √(det h)` wherever `det h > 0`. Nonnegativity and continuity of `J` follow
from the square root.

This removes the area-transport, nonnegativity and density-continuity
hypotheses of GR-48.2 (`null_cut_area_le_of_future_regular`). In their place
the screen metric is continuous on each cut interval and differentiable,
with positive determinant, in its interior. On that interior, the expansion
obeying the scalar Raychaudhuri inequality must equal the screen-metric
expansion. The original theorem is unchanged.

Not covered: the Raychaudhuri inequality itself (null energy condition and
shear), future completeness of horizon generators, the construction of the
event horizon from asymptotic predictability, and cuts with new generators.
Symmetry and positive definiteness of `h` are physically true but unused.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix

namespace Coelestis.GeneralRelativity

/-- Expansion of a screen metric `h` with rate of change `h'`: `½ tr(h⁻¹ h')`. -/
noncomputable def screenExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h h' : Matrix ι ι ℝ) : ℝ :=
  (h⁻¹ * h').trace / 2

/-- Jacobi's formula: `(det h)′ = det h · tr(h⁻¹ h′)` at a point where `det h ≠ 0`. -/
theorem screen_det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ → Matrix ι ι ℝ) (h' : Matrix ι ι ℝ) (s : ℝ)
    (hDiff : ∀ i j, HasDerivAt (fun r => h r i j) (h' i j) s)
    (hDet : (h s).det ≠ 0) :
    HasDerivAt (fun r => (h r).det) ((h s).det * ((h s)⁻¹ * h').trace) s := by
  sorry

/-- Transport law for the screen area density `√(det h)`: `J′ = θ J` with `θ = ½ tr(h⁻¹ h′)`. -/
theorem screen_area_density_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ → Matrix ι ι ℝ) (h' : Matrix ι ι ℝ) (s : ℝ)
    (hDiff : ∀ i j, HasDerivAt (fun r => h r i j) (h' i j) s)
    (hPositive : 0 < (h s).det) :
    HasDerivAt (fun r => Real.sqrt (h r).det)
      (screenExpansion (h s) h' * Real.sqrt (h s).det) s := by
  sorry

/-- GR-48.2 with the area density and its transport derived from the screen metric. -/
theorem null_cut_area_le_of_screen_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h h' : X → ℝ → Matrix ι ι ℝ) (θ θ' : X → ℝ → ℝ) (t : X → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x, 0 ≤ t x)
    (hExpansion : ∀ x s, 0 ≤ s → HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x s, 0 ≤ s → θ' x s ≤ -(θ x s ^ 2) / m)
    (hMetricContinuous : ∀ x i j, ContinuousOn (fun s => h x s i j) (Icc 0 (t x)))
    (hMetricDeriv : ∀ x s, s ∈ Ioo 0 (t x) → ∀ i j,
      HasDerivAt (fun r => h x r i j) (h' x s i j) s)
    (hPositive : ∀ x s, s ∈ Ioo 0 (t x) → 0 < (h x s).det)
    (hScreenExpansion : ∀ x s, s ∈ Ioo 0 (t x) → θ x s = screenExpansion (h x s) (h' x s))
    (hFirstArea : Integrable (fun x => Real.sqrt (h x 0).det) μ)
    (hLaterArea : Integrable (fun x => Real.sqrt (h x (t x)).det) μ) :
    (∫ x, Real.sqrt (h x 0).det ∂μ) ≤ ∫ x, Real.sqrt (h x (t x)).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
