import Coelestis.GeneralRelativity.CompleteNullCongruenceArea
import Coelestis.ContinuumMechanics.MaterialJacobian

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
  refine (Coelestis.ContinuumMechanics.material_det_hasDerivAt h h' s hDiff).congr_deriv ?_
  have hCol (j : ι) : ((h s).updateCol j (fun i => h' i j)).det =
      ((h s).adjugate * h') j j := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have hAdj : (h s).adjugate = (h s).det • (h s)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hDet),
      one_smul]
  simp only [hCol]
  rw [hAdj, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]

/-- Transport law for the screen area density `√(det h)`: `J′ = θ J` with `θ = ½ tr(h⁻¹ h′)`. -/
theorem screen_area_density_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ → Matrix ι ι ℝ) (h' : Matrix ι ι ℝ) (s : ℝ)
    (hDiff : ∀ i j, HasDerivAt (fun r => h r i j) (h' i j) s)
    (hPositive : 0 < (h s).det) :
    HasDerivAt (fun r => Real.sqrt (h r).det)
      (screenExpansion (h s) h' * Real.sqrt (h s).det) s := by
  refine ((screen_det_hasDerivAt h h' s hDiff hPositive.ne').sqrt hPositive.ne').congr_deriv ?_
  have hRoot : 0 < Real.sqrt (h s).det := Real.sqrt_pos.mpr hPositive
  have hSq : Real.sqrt (h s).det * Real.sqrt (h s).det = (h s).det :=
    Real.mul_self_sqrt hPositive.le
  unfold screenExpansion
  rw [div_eq_iff (by positivity)]
  linear_combination (-((h s)⁻¹ * h').trace) * hSq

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
  refine null_cut_area_le_of_future_regular μ (fun x s => Real.sqrt (h x s).det) θ θ' t hm
    hLater hExpansion hRaychaudhuri ?_ ?_ ?_ hFirstArea hLaterArea
  · intro x
    have hDet : ContinuousOn (fun s => (h x s).det) (Icc 0 (t x)) := by
      simp only [Matrix.det_apply]
      fun_prop (disch := assumption)
    exact hDet.sqrt
  · intro x s _
    exact Real.sqrt_nonneg _
  · intro x s hs
    rw [hScreenExpansion x s hs]
    exact screen_area_density_hasDerivAt (h x) (h' x s) s (hMetricDeriv x s hs)
      (hPositive x s hs)

end Coelestis.GeneralRelativity
