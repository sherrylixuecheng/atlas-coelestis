import LandauDamping.Limit.Profile.VolterraIntegrability.Continuity

/-!
# P22 Layer E item E3, part 3 — the two integrability engines

Every one of the eight named hypotheses of `Limit.volterra_hprofile_of_solution` is an integral of

    Θ_ε(t·k − ξ) · (something bounded on the window) ,

so exactly two lemmas do all the work, and this module is those two:

* `Limit.integrable_thetaepsHeat_shift_mul` — the **fibre** engine: `Θ_ε(w − ·)` has unit mass, so
  a Gaussian against any continuous, uniformly bounded fibre is integrable on `ℝ^d`;
* `Limit.integrable_prod_thetaepsHeat_mul` — the **Fubini** engine: the same majorant on
  `ℝ^d × (0, t]`, where the time factor is a constant and the window has finite measure, assembled
  by `MeasureTheory.Integrable.mul_prod` (the blueprint's `Integrable.prod_mul` is not a Mathlib
  name; `mul_prod` is).

⚠ The Fubini engine takes its integrand in **time-first** order `F s ξ` even though the product
measure is `ξ`-first: the single `Prod.swap` is done inside the engine, where `F` is an opaque
variable. Doing it at the call site instead made the elaborator whnf `regQuad` through `Seps`,
`shearDot` and its `tsum` and blew a 10× heartbeat budget (measured, P22 E3).

⚠ The window hypothesis of the second engine is `∀ s ∈ Ioc 0 t`, not `∀ s`, because the barrier's
budget is graded by the horizon and no constant serves all of `ℝ`. Transporting an `Ioc`-only
bound onto a product measure needs `MeasureTheory.Measure.prod_restrict`
(`μ.prod (ν.restrict I) = (μ.prod ν).restrict (univ ×ˢ I)`); the rewrite is done here once, so
that no consumer meets it.

## Interval and regime

Every `d`, every `0 < ε`, every centre `w`, every `t` (the `Ioc 0 t` is empty and both statements
degenerate harmlessly at `t ≤ 0`). Nothing here mentions the profile equation.

## Source

`IntakeTex/P11_*`: the `hprofile` slot of `LandauDamping.Density.volterra_flat`. Helpers; no
source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The fibre engine -/

/-- **A Gaussian against a bounded measurable fibre is integrable.** `Θ_ε(w − ·)` is a translate
of a unit-mass kernel (`FieldTrace.integrable_thetaepsHeat`), so `Θ_ε(w − ξ)·C` dominates the
integrand and `MeasureTheory.Integrable.mono'` closes it. No decay of `g` is used.

⚠ **`hg` is `Measurable`, not `Continuous`.** The hypothesis was `Continuous g` when P22 item E3
landed this engine, because its three call sites there are the two terms of `eq:reg-profile` and
their sum, all continuous. P23 item I2 feeds it the **region-indicator halves** of the same
integrand (`Density.indHL`, `Density.indNotHL`), which are indicators of open sets and are not
continuous; `Integrable.mono'` never wanted more than measurability, so the hypothesis is weakened
here rather than duplicated in a second engine. -/
theorem integrable_thetaepsHeat_shift_mul {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ ≤ C) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (w - ξ) : ℂ) * g ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hΘ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (w - ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_thetaepsHeat (n := d) hε).comp_sub_left w
  refine Integrable.mono' (hΘ.mul_const C) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (((Complex.continuous_ofReal.comp (continuous_thetaepsHeat_comp ε
      (continuous_const.sub continuous_id))).measurable).mul hg).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (thetaepsHeat_nonneg hε _)]
    exact mul_le_mul_of_nonneg_left (hC ξ) (thetaepsHeat_nonneg hε _)

/-! ## The Fubini engine -/

/-- **The same majorant on the product `ℝ^d × (0, t]`.** The time leg contributes only the
constant `C`, integrable because `(0, t]` has finite measure, so `Integrable.prod_mul` builds the
majorant and `Integrable.mono'` closes it.

The bound is required only **on the window**, which is why the product measure is re-read as a
restriction of the plain product (`MeasureTheory.Measure.prod_restrict`) before the a.e. statement
is formed.

⚠ **`hF` is `Measurable`, not `Continuous`**, for the reason recorded on
`Limit.integrable_thetaepsHeat_shift_mul` above: P23 item I2's integrands carry a region indicator
and are measurable only. The `Prod.swap` is still done here, once, where `F` is opaque. -/
theorem integrable_prod_thetaepsHeat_mul {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (w : EuclideanSpace ℝ (Fin d)) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => F p.1 p.2)
    {C : ℝ} (hC : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ ξ : EuclideanSpace ℝ (Fin d), ‖F s ξ‖ ≤ C) :
    Integrable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
        (thetaepsHeat ε (w - ξ) : ℂ) * F s ξ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) := by
  haveI hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hΘ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (w - ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_thetaepsHeat (n := d) hε).comp_sub_left w
  have hmaj : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ => thetaepsHeat ε (w - z.1) * C)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) :=
    hΘ.mul_prod (integrable_const C)
  have hFswap : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ => F z.2 z.1 :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
        (thetaepsHeat ε (w - ξ) : ℂ) * F s ξ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.continuous_ofReal.comp (continuous_thetaepsHeat_comp ε
      (continuous_const.sub continuous_fst))).measurable).mul hFswap
  refine Integrable.mono' hmaj hmeas ?_
  -- the window bound, transported to the product measure
  have hprod : (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))
      = ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)).restrict
        (Set.univ ×ˢ Set.Ioc (0 : ℝ) t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure ℝ)) (s := Set.univ ×ˢ Set.Ioc (0 : ℝ) t)
    (MeasurableSet.univ.prod measurableSet_Ioc)
  filter_upwards [hmem] with z hz
  have hz2 : z.2 ∈ Set.Ioc (0 : ℝ) t := hz.2
  rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (thetaepsHeat_nonneg hε _)]
  exact mul_le_mul_of_nonneg_left (hC z.2 hz2 z.1) (thetaepsHeat_nonneg hε _)

end

end Limit

end LandauDamping
