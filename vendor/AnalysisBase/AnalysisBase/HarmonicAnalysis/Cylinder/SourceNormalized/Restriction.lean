import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# Velocity integration is the `η = 0` restriction of the source-normalized coefficient

Blueprint items 25.35–25.37 — tex B **Thm 9**.

**General in `(d, n)`.**  The source states tex B Thm 9 without `n = d`, and so do we; this file
must not be specialized and must not import the `[n = d]` files
(`SourceNormalized/LineChange.lean`, `SourceNormalized/Shear.lean`).

## Why `srcCoeffIntegral` and not `srcCoeff`

The statement evaluates the source-normalized coefficient at the **single point** `η = 0`, which is
a Lebesgue-null set.  The `Lp`-based `srcCoeff` (item 24.10) is only determined a.e. in `η`, so a
statement about `srcCoeff … (k, 0)` would be a statement about an arbitrary representative at a
null point — vacuous.  Everything here is therefore stated against `srcCoeffIntegral` (item 24.11),
the literal integral, which is defined pointwise everywhere.  See the dilation ledger in
`SourceNormalized/Coefficient.lean`.

## No normalization constant

tex B Thm 9 stresses "There is no extra `(2π)^d` or `(2π)^n` factor", and indeed none appears:
`Real.pi` does not occur in this file.  The `(2π)^{-d}` of the source's position coefficient is
already inside `UnitAddTorus.mFourierCoeff` (blueprint item 4,
`Internal.TorusBox.mFourierCoeff_eq_boxFourierCoeff`), and no velocity-frequency integral is taken,
so the `(2π)^n` of the dilation never enters.

## Main declarations

* `velocityDensity` (25.35) — tex B Thm 9's `ρ_f(x) := ∫ f(x, v) dv` — with
  `aestronglyMeasurable_velocityDensity` (stated **without** the blueprint's integrability
  hypothesis, which turns out to be unnecessary).
* `norm_mFourier_apply`, `mFourierCoeff_velocityDensity` (25.36) — the Fubini exchange that is the
  whole content of the theorem.
* **`etaZeroRestriction` (25.37)** — tex B **Thm 9**.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-! ## Item 25.35 — the velocity density `ρ_f` -/

/-- **Item 25.35.  Tex B Thm 9's velocity density** `ρ_f(x) := ∫_{ℝⁿ} f(x, v) dv`. -/
noncomputable def velocityDensity (d n : ℕ) (F : CylinderL2 d n) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin n), (F : Cylinder d n → ℂ) (x, v)

/-- The velocity density is a.e.-strongly-measurable on the position torus.  No integrability
hypothesis is needed (`AEStronglyMeasurable.integral_prod_right'` has none): the blueprint's
`hF : Integrable F` is dropped. -/
theorem aestronglyMeasurable_velocityDensity (d n : ℕ) (F : CylinderL2 d n) :
    AEStronglyMeasurable (velocityDensity d n F) (torusMeasure d) := by
  have hF : AEStronglyMeasurable ((F : Cylinder d n → ℂ))
      ((torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← cylinderMeasure_eq_prod]
    exact Lp.aestronglyMeasurable F
  exact hF.integral_prod_right'

/-! ## Item 25.36 — the Fubini exchange -/

/-- Each Fourier monomial is unimodular pointwise (`UnitAddTorus.mFourier_norm` gives only the sup
norm of the continuous map). -/
theorem norm_mFourier_apply (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  change ‖∏ i, AddCircle.fourier (k i) (x i)‖ = 1
  rw [norm_prod]
  simp only [AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]

/-- The integrand of the position coefficient of a cylinder function is integrable on the whole
cylinder as soon as the function is: the Fourier monomial is unimodular. -/
theorem integrable_mFourier_smul (F : CylinderL2 d n)
    (hF : Integrable (F : Cylinder d n → ℂ) (cylinderMeasure d n)) (k : Fin d → ℤ) :
    Integrable
      (fun p : Cylinder d n => UnitAddTorus.mFourier (-k) p.1 • (F : Cylinder d n → ℂ) p)
      (cylinderMeasure d n) := by
  refine Integrable.mono' hF.norm ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).measurable
      ).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  · rw [norm_smul, norm_mFourier_apply, one_mul]

/-- **Item 25.36.**  The `k`-th position Fourier coefficient of the velocity density is the
velocity integral of the `k`-th position Fourier coefficients — a Fubini exchange, which is the
whole content of tex B Thm 9. -/
theorem mFourierCoeff_velocityDensity (d n : ℕ) (F : CylinderL2 d n)
    (hF : Integrable (F : Cylinder d n → ℂ) (cylinderMeasure d n)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (velocityDensity d n F) k
      = ∫ v : EuclideanSpace ℝ (Fin n),
          UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := by
  have hg := integrable_mFourier_smul F hF k
  have hstep1 : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • velocityDensity d n F x
        = ∫ v : EuclideanSpace ℝ (Fin n),
            UnitAddTorus.mFourier (-k) x • (F : Cylinder d n → ℂ) (x, v) := by
    intro x
    rw [velocityDensity, integral_smul]
  have hstep3 : ∀ v : EuclideanSpace ℝ (Fin n),
      (∫ x, UnitAddTorus.mFourier (-k) x • (F : Cylinder d n → ℂ) (x, v) ∂(torusMeasure d))
        = UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d n → ℂ) (x, v)) k := fun v =>
    (mFourierCoeff_eq_integral_torusMeasure _ k).symm
  have hswap := integral_integral_swap
    (f := fun (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin n)) =>
      UnitAddTorus.mFourier (-k) x • (F : Cylinder d n → ℂ) (x, v))
    (μ := torusMeasure d) (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (by rw [← cylinderMeasure_eq_prod]; exact hg)
  rw [mFourierCoeff_eq_integral_torusMeasure,
    integral_congr_ae (Filter.Eventually.of_forall hstep1), hswap,
    integral_congr_ae (Filter.Eventually.of_forall hstep3)]

/-! ## Item 25.37 — tex B Thm 9 -/

/-- **Item 25.37.  Tex B Thm 9 — velocity integration is the `η = 0` restriction.**

`\hat{ρ_f}(k) = f̂(k, 0)`.

**Exact**, including the source's emphasis "There is no extra `(2π)^d` or `(2π)^n` factor" — none
appears.  The added hypothesis is `Integrable F`, which the source states as "regular and integrable
in `v`" (weakening (n)).

⚠ Stated against `srcCoeffIntegral` (item 24.11), **not** `srcCoeff` (item 24.10): `η = 0` is a null
set, so the `Lp`-based coefficient is not determined there. -/
theorem etaZeroRestriction (d n : ℕ) (F : CylinderL2 d n)
    (hF : Integrable (F : Cylinder d n → ℂ) (cylinderMeasure d n)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (velocityDensity d n F) k = srcCoeffIntegral d n F k 0 := by
  rw [mFourierCoeff_velocityDensity d n F hF k, srcCoeffIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp

end CylinderFourier
