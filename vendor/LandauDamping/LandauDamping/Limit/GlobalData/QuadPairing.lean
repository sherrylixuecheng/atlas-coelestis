import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.Forcing.QuadMain

/-!
# P22 moment-cancellation Layer E, part 1 — the pairing licences from a Gevrey envelope

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7. This module is the engine
items E3–E5 run on.)

Every analytic licence of `Limit.RegQuadLicence` and `Limit.QuadEstLicence` is one of exactly two
qualitative statements about a `Limit.coeffPairing` slot:

* **fibrewise integrability** — `∫ conj(x̂(k,·))·ŷ(k,·)` is a genuine Bochner integral rather than
  Mathlib's junk `0`;
* **absolute mode-summability** — `∑_k ‖∫ …‖ < ∞`, without which the outer `tsum` is junk too.

Both follow from a **single** pointwise hypothesis: a stretched-exponential majorant

    ‖x̂(k,η)‖·‖ŷ(k,η)‖ ≤ C·e^{−gap·⟨k,η⟩^{s}} ,

whose mode-summed fibre integral is finite by
`Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`. This module states the two conclusions
at that hypothesis and then supplies the hypothesis itself from a pair of `Limit.GevBound`
envelopes at the Gevrey-weighted carrier `Limit.gevreyMul`, which is the only shape the two bundles
use.

## Why a Gevrey envelope suffices, and at which order

`Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` (P22 Layer D) converts a Gevrey envelope
at **any** positive radius into a stretched-exponential bound on `Ψ_{r,λ(t),s}‖ĉ‖` at **every**
real Sobolev order `r`, at the cost of a quarter of the radius. So the weighted carrier
`Limit.gevreyMul P t r c` inherits the majorant at every `r`, and a *product* of two such carriers
inherits it with only the first factor's decay spent — the second is bounded by its own constant,
`e^{−λ₂⟨X⟩^{s_*}/4} ≤ 1`. That crude step is free here because both conclusions are qualitative.

## What is deliberately **not** assumed

No measurability at all is needed for the summability half: `‖∫ f‖ₑ ≤ ∫⁻ ‖f‖ₑ`
(`MeasureTheory.enorm_integral_le_lintegral_enorm`) is unconditional, and the Bochner integral of a
non-integrable function is `0`, whose norm is below any majorant. Measurability enters **only** in
the integrability half, where it is genuinely needed for `Integrable`'s first component.

## Interval and regime

Every `d`, every `P`, every real `t` and every real Sobolev orders `r`, `r'`; every Gevrey radius
`λ' > 0` at the exponent `P.sstar`. **No sign condition on `t`**, no multi-index, no field, no
potential and no solution: this module is the carrier-level engine only.

## Source

No source label. These are the analytic licences the source's `ass:P08-S` / `ass:P08-R` supply
silently (Schwartz-in-`v` profile, bounded field with bounded derivatives); this module is where
they become theorems at the constructed solution's Gevrey envelope rather than assumptions.

## Main declarations

* `lintegral_ofReal_exp_neg_mixedBracket_ne_top` -- the single-fibre majorant.
* `integrable_conj_mul_of_exp_le` -- fibrewise integrability from the majorant.
* `summable_norm_integral_of_exp_le` -- absolute mode-summability from the majorant.
* `pairingSplit_of_exp_le` -- both, packaged as `Limit.PairingSplit`.
* `exists_norm_gevreyMul_exp_le`, `exists_prod_norm_gevreyMul_exp_le` -- the majorant, from
  `Limit.GevBound`.
* `pairingSplit_gevreyMul_of_gevBound`, `summable_norm_integral_gevreyMul_of_gevBound` -- the two
  shapes the licence bundles read.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## From the product measure to a single velocity fibre -/

/-- **A coefficient field measurable for `coeffMeasure` is measurable on every velocity fibre.**

`coeffMeasure d n = count ⊗ volume` (`CylinderFourier.coeffMeasure_eq_prod`), so
`MeasureTheory.AEStronglyMeasurable.prod_mk_left` gives the fibre statement for *almost every*
mode; and a `Measure.count`-null set of a `MeasurableSingletonClass` type is **empty**
(`MeasureTheory.Measure.count_eq_zero_iff`), so "almost every mode" is "every mode".

This is the bridge between `Limit.RegProfileSolution`'s `hmeas` field, which is stated on the
product measure, and the fibrewise form every licence of `Limit.QuadEstLicence` reads.

⚠ **Promotion candidate** (`PROM-P22-coeffmeasure-fibre`): it mentions no field, no potential, no
profile and no `LDParameters` — only `AnalysisBase`'s own `coeffMeasure` and `mixedCoeffUncurry`.

Regime: every `d`, `n`, every coefficient field, every mode.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_fibre_of_coeffMeasure {n : ℕ} {c : MixedCoeffField d n}
    (h : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d n)) (k : LatticeVec d) :
    AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [coeffMeasure_eq_prod] at h
  have hae := h.prodMk_left
  by_contra hcon
  have hne : {x : LatticeVec d |
      ¬ AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => mixedCoeffUncurry c (x, y))
          (volume : Measure (EuclideanSpace ℝ (Fin n)))}.Nonempty := ⟨k, hcon⟩
  have hzero : (Measure.count : Measure (LatticeVec d)) {x : LatticeVec d |
      ¬ AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => mixedCoeffUncurry c (x, y))
          (volume : Measure (EuclideanSpace ℝ (Fin n)))} = 0 := hae
  rw [Measure.count_eq_zero_iff] at hzero
  exact absurd hzero (Set.Nonempty.ne_empty hne)

/-! ## The majorant on a single velocity fibre -/

/-- **A stretched-exponential majorant has finite mass on one velocity fibre**, at the *mixed*
bracket — one summand of `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`.

Regime: every `d`, every `C ≥ 0`, every `gap > 0`, every `s > 0`, every mode `k`.
Faithfulness: exact (helper; no source label). -/
theorem lintegral_ofReal_exp_neg_mixedBracket_ne_top {C gap s : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hs : 0 < s) (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s)))) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := C) hC hgap hs)
    (ENNReal.le_tsum (f := fun l : LatticeVec d => ∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket l η ^ s)))) k)

/-! ## The two conclusions, at the majorant -/

/-- **Fibrewise integrability of a pairing integrand, from a pointwise majorant.**

`Integrable` is measurability plus finite `∫⁻` of the enorm; the second half is the majorant, the
first is the hypothesis. The conjugate is harmless — `Complex.continuous_conj` composed with an
`AEStronglyMeasurable` map.

Regime: every `d`, every `C ≥ 0`, `gap > 0`, `s > 0`, every mode `k`.
Faithfulness: exact (helper; no source label). -/
theorem integrable_conj_mul_of_exp_le {C gap s : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap) (hs : 0 < s)
    (x y : MixedCoeffField d d) (k : LatticeVec d)
    (hx : AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hy : AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖x k η‖ * ‖y k η‖ ≤ C * Real.exp (-(gap * mixedBracket k η ^ s))) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ) (x k η) * y k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ) (x k η) * y k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hx).mul hy
  refine ⟨hmeas, ?_⟩
  have hdom : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖(starRingEnd ℂ) (x k η) * y k η‖ₑ
        ≤ ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s))) := by
    intro η
    rw [← ofReal_norm_eq_enorm, norm_mul, RCLike.norm_conj]
    exact ENNReal.ofReal_le_ofReal (hb η)
  refine lt_of_le_of_lt (lintegral_mono hdom) ?_
  exact lt_top_iff_ne_top.mpr (lintegral_ofReal_exp_neg_mixedBracket_ne_top hC hgap hs k)

/-- **Absolute mode-summability of a pairing's fibre integrals, from a pointwise majorant.**

    ∑_k ‖∫ conj(x̂(k,η))·ŷ(k,η) dη‖ < ∞ .

⚠ **No measurability is assumed**, and none is needed: `‖∫ f‖ₑ ≤ ∫⁻‖f‖ₑ` is unconditional in
Mathlib, and on the non-integrable branch the Bochner integral is `0`, whose norm is below every
majorant. The descent from `[0,∞]` to a real `Summable` is `ENNReal.summable_toReal`.

Regime: every `d`, every `C ≥ 0`, `gap > 0`, `s > 0`.
Faithfulness: exact (helper; no source label). -/
theorem summable_norm_integral_of_exp_le {C gap s : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap) (hs : 0 < s)
    (x y : MixedCoeffField d d)
    (hb : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖x k η‖ * ‖y k η‖ ≤ C * Real.exp (-(gap * mixedBracket k η ^ s))) :
    Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * y k η‖ := by
  have hdom : ∀ k : LatticeVec d,
      ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * y k η‖
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s))) := by
    intro k
    rw [ofReal_norm_eq_enorm]
    refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun η => ?_)
    rw [← ofReal_norm_eq_enorm, norm_mul, RCLike.norm_conj]
    exact ENNReal.ofReal_le_ofReal (hb k η)
  have hfin : (∑' k : LatticeVec d,
      ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (x k η) * y k η‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hdom)
    exact tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := C) hC hgap hs
  refine (ENNReal.summable_toReal hfin).congr fun k => ?_
  exact ENNReal.toReal_ofReal (norm_nonneg _)

/-- **Both licences of a pairing slot, from one pointwise majorant** — `Limit.PairingSplit`, which
is what `Limit.RegQuadLicence`'s three splitting fields and `Limit.QuadEstLicence`'s four `hsp`
fields ask for.

Regime: every `d`, every `C ≥ 0`, `gap > 0`, `s > 0`, every fibrewise-measurable pair.
Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_of_exp_le {C gap s : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap) (hs : 0 < s)
    (x y : MixedCoeffField d d)
    (hx : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hy : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖x k η‖ * ‖y k η‖ ≤ C * Real.exp (-(gap * mixedBracket k η ^ s))) :
    PairingSplit x y where
  hint := fun k => integrable_conj_mul_of_exp_le hC hgap hs x y k (hx k) (hy k) (hb k)
  hsum := (summable_norm_integral_of_exp_le hC hgap hs x y hb).of_norm

/-! ## The majorant, from a Gevrey envelope -/

/-- **The Gevrey-weighted carrier of a Gevrey-bounded datum has a stretched-exponential majorant,
at every Sobolev order.**

    ‖gevreyMul P t r ĉ (k,η)‖ ≤ K·e^{−(λ'/4)⟨k,η⟩^{s_*}} .

`Limit.norm_gevreyMul` followed by `Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` at the
weight radius `lam P t`. The constant is uniform in `(k, η)` and in the datum — it depends only on
`P`, `r`, `t`, `λ'` and the envelope constant `G`, which is what
`AGENTS.md`'s constants-uniform-by-type rule asks for.

Regime: every `d`, every `P`, every real `t` and `r`, every `λ' > 0`, every real `G`.
Faithfulness: exact (helper; no source label). -/
theorem exists_norm_gevreyMul_exp_le (P : LDParameters d) {lam' : ℝ} (hlam' : 0 < lam') (G : ℝ)
    (t r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam' P.sstar G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        ‖gevreyMul P t r c k η‖
          ≤ K * Real.exp (-(lam' / 4 * mixedBracket k η ^ P.sstar)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevGevreyWeight_gevBound_exp_le_order P (r := r)
    (mu := lam P t) (lam_pos P t).le hlam' G
  refine ⟨K, hK0, fun c hc k η => ?_⟩
  rw [norm_gevreyMul]
  exact hK c hc k η

/-- **The product of two Gevrey-weighted carriers has a stretched-exponential majorant**, with only
the *first* factor's decay spent.

    ‖gevreyMul P t r x̂‖·‖gevreyMul P t r' ŷ‖ ≤ K₁K₂·e^{−(λ₁/4)⟨k,η⟩^{s_*}} .

The second factor is bounded by its own constant, `e^{−(λ₂/4)⟨X⟩^{s_*}} ≤ 1`. **That is lossy on
purpose**: both consumers are qualitative, so keeping the second decay would buy nothing and would
force the two radii into a single `min`.

Regime: every `d`, every `P`, every real `t`, `r`, `r'`, every `λ₁, λ₂ > 0`, every `G₁, G₂`.
Faithfulness: exact (helper; no source label). -/
theorem exists_prod_norm_gevreyMul_exp_le (P : LDParameters d) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (G1 G2 : ℝ) (t r r' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : MixedCoeffField d d, GevBound lam1 P.sstar G1 x →
      GevBound lam2 P.sstar G2 y →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        ‖gevreyMul P t r x k η‖ * ‖gevreyMul P t r' y k η‖
          ≤ C * Real.exp (-(lam1 / 4 * mixedBracket k η ^ P.sstar)) := by
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_gevreyMul_exp_le P hlam1 G1 t r
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_gevreyMul_exp_le P hlam2 G2 t r'
  refine ⟨K1 * K2, mul_nonneg hK10 hK20, fun x y hx hy k η => ?_⟩
  have hb1 := hK1 x hx k η
  have hb2 := hK2 y hy k η
  have hexp2 : Real.exp (-(lam2 / 4 * mixedBracket k η ^ P.sstar)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hbr : (0 : ℝ) ≤ mixedBracket k η ^ P.sstar :=
      Real.rpow_nonneg (mixedBracket_nonneg k η) _
    nlinarith [hlam2.le]
  have h2' : ‖gevreyMul P t r' y k η‖ ≤ K2 := by nlinarith [norm_nonneg (gevreyMul P t r' y k η)]
  have hE0 : (0 : ℝ) < Real.exp (-(lam1 / 4 * mixedBracket k η ^ P.sstar)) := Real.exp_pos _
  nlinarith [norm_nonneg (gevreyMul P t r x k η), norm_nonneg (gevreyMul P t r' y k η),
    hb1, h2', hK10, hK20, hE0.le]

/-! ## The two shapes the licence bundles read -/

/-- **`Limit.PairingSplit` at two Gevrey-bounded, fibrewise-measurable data**, on the
Gevrey-weighted carrier at a common Sobolev order.

This is the workhorse behind `Limit.RegQuadLicence`'s `hSplitO`, `hSplitI`, `hSplitV` and
`Limit.QuadEstLicence`'s `hspIt`, `hspId`, `hspOt`, `hspOd`.

Regime: every `d`, every `P`, every real `t` and `r`; both radii positive, both constants
arbitrary. Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_gevreyMul_of_gevBound (P : LDParameters d) (t r : ℝ) {lam1 lam2 G1 G2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {x y : MixedCoeffField d d}
    (hx : GevBound lam1 P.sstar G1 x) (hy : GevBound lam2 P.sstar G2 y)
    (hxm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hym : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    PairingSplit (gevreyMul P t r x) (gevreyMul P t r y) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_prod_norm_gevreyMul_exp_le P hlam1 hlam2 G1 G2 t r r
  exact pairingSplit_of_exp_le hC0 (by linarith) hs0 _ _
    (fun k => aestronglyMeasurable_gevreyMul P t r x k (hxm k))
    (fun k => aestronglyMeasurable_gevreyMul P t r y k (hym k))
    (hC x y hx hy)

/-- **Absolute mode-summability of the weighted pairing at two Gevrey-bounded data.**

This is the workhorse behind `Limit.QuadEstLicence`'s five `habs` fields and
`Limit.ShearCancelLicence`'s `hSC`. ⚠ **No measurability hypothesis**, by
`summable_norm_integral_of_exp_le`.

Regime: every `d`, every `P`, every real `t` and `r`; both radii positive.
Faithfulness: exact (helper; no source label). -/
theorem summable_norm_integral_gevreyMul_of_gevBound (P : LDParameters d) (t r : ℝ)
    {lam1 lam2 G1 G2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {x y : MixedCoeffField d d}
    (hx : GevBound lam1 P.sstar G1 x) (hy : GevBound lam2 P.sstar G2 y) :
    Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t r x k η) * gevreyMul P t r y k η‖ := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_prod_norm_gevreyMul_exp_le P hlam1 hlam2 G1 G2 t r r
  exact summable_norm_integral_of_exp_le hC0 (by linarith) hs0 _ _ (hC x y hx hy)

end

end Limit

end LandauDamping
