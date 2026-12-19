import LandauDamping.Limit.GlobalData.ModulusSameExponent
import LandauDamping.Limit.GlobalData.QuadPairing

/-!
# The pairing splits **at the same Gevrey exponent**, spending only the regularized slot

`Limit/GlobalData/QuadPairing.lean`'s `Limit.pairingSplit_gevreyMul_of_gevBound` and
`Limit.summable_norm_integral_gevreyMul_of_gevBound` ask for a Gevrey envelope on **each** of the
two paired slots, at the larger exponent `P.sstar`, and reach the pinned workhorse
`Limit.exists_sobolevGevreyWeight_gevBound_exp_le` — which is false once the two exponents agree
(register entry `MATH-MAIN-same-exponent`).

## The observation that removes the raw slot's envelope entirely

Both licence bundles (`Limit.RegQuadLicence`, `Limit.QuadEstLicence`) pair a **raw** data slot
`x = a α` against a slot that is always `S_ε`-**regularized** — a `Limit.sepsMoment`, a
`Limit.sepsMomentTerm`, or a `Limit.shearMulCoeff` built on one. The regularized slot carries a
Gevrey envelope at *every* radius (`Limit.GevBoundEveryRadius`), and the two Sobolev–Gevrey weights
multiply:

    ‖gevreyMul P t r x‖·‖gevreyMul P t r' y‖ = (Ψ_{r+r', 2λ(t), P.s}·‖y‖)·‖x‖ .

So the **entire** decay can be charged to the regularized factor, at the doubled radius `2λ(t)` and
the summed order `r + r'`, and the raw factor contributes only a bare sup bound `‖x‖ ≤ S`. That is
what the order-`0` polynomial envelope `Limit.EnvBound 0 S` already supplies everywhere in
`Limit/GlobalData/`, so the raw slot's Gevrey hypothesis is **removable**, not merely retypeable.

Nothing here uses `LDParameters.hs`, and every estimate is stated at the single exponent `P.s`.

## Interval and regime

Every `d`, every `P`, every real `t`, `r`, `r'` (**no sign condition on the orders**), every margin
`λ' > 0`, every raw slot with a sup bound and every second slot with an every-radius envelope at
`P.s`. No `ε`, no field, no potential, no multi-index.

## Source

No source label: these are the same-exponent forms of `Limit/GlobalData/QuadPairing.lean`'s
helpers, which carry none either. The mathematics they serve is
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `prop:P08-decomp` Step 2 and
`lem:P08-V`/`lem:P08-S`, read at `cleanLD.tex` `thm:MV`'s single Gevrey exponent.

## Main declarations

* `sobolevGevreyWeight_mul_add` -- two weights at a common radius multiply to one at the summed
  order and the doubled radius.
* `exists_prod_norm_gevreyMul_everyRadius_exp_le` -- the product majorant, all decay charged to the
  regularized slot.
* `pairingSplit_gevreyMul_of_everyRadius`, `summable_norm_integral_gevreyMul_of_everyRadius` -- the
  two shapes the licence bundles read.
* `exists_norm_gevreyMul_sameExponent_exp_le`,
  `exists_prod_norm_gevreyMul_sameExponent_exp_le`,
  `pairingSplit_gevreyMul_of_gevBound_sameExponent` -- the two-envelope forms, for the one pairing
  whose second slot (`Limit.regBg`) is not regularized and so has no every-radius envelope; there
  the exponent gap is replaced by a radius gap `lam P t < lam_i` in **each** slot.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The weight identity -/

/-- **Two Sobolev–Gevrey weights at a common radius multiply to one weight**, at the summed Sobolev
order and the doubled Gevrey radius:

    Ψ_{r,μ,s}·Ψ_{r',μ,s} = Ψ_{r+r', 2μ, s} .

`Real.rpow_add` on the polynomial factor (legitimate because `⟨k,η⟩ > 0`) and `Real.exp_add` on the
Gevrey factor. This is what lets the whole product's decay be charged to a single slot.

Regime: every `d`, every real `r`, `r'`, `μ`, `s`, every frequency.
Faithfulness: exact (helper; no source label). -/
theorem sobolevGevreyWeight_mul_add (r r' mu s : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu s k η * sobolevGevreyWeight r' mu s k η
      = sobolevGevreyWeight (r + r') (2 * mu) s k η := by
  have hX : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hpow : mixedBracket k η ^ (r + r') = mixedBracket k η ^ r * mixedBracket k η ^ r' :=
    Real.rpow_add hX r r'
  have hexp : Real.exp (2 * mu * mixedBracket k η ^ s)
      = Real.exp (mu * mixedBracket k η ^ s) * Real.exp (mu * mixedBracket k η ^ s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [sobolevGevreyWeight, hpow, hexp]
  ring

/-! ## The product majorant -/

/-- **The product of two Gevrey-weighted carriers has a stretched-exponential majorant at the
exponent `P.s`, with the *second* factor paying for all of it**:

    ‖gevreyMul P t r x̂‖·‖gevreyMul P t r' ŷ‖ ≤ K·S·e^{−λ'⟨k,η⟩^{P.s}} ,

whenever `‖x̂(k,η)‖ ≤ S` pointwise and `ŷ` carries a Gevrey envelope at **every** radius at `P.s`.

⚠ **This is the opposite bookkeeping from `Limit.exists_prod_norm_gevreyMul_exp_le`**, which spends
the *first* factor's decay and throws the second's away. The swap is what removes the raw slot's
Gevrey hypothesis: by `sobolevGevreyWeight_mul_add`, both weights can be carried by `ŷ` at order
`r + r'` and radius `2λ(t)`, which `Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` beats at
every order and every radius, leaving `x̂` to contribute only its sup bound.

Regime: every `d`, every `P`, every real `t`, `r`, `r'`, every `λ' > 0`, every real `S`.
Faithfulness: exact (helper; no source label). -/
theorem exists_prod_norm_gevreyMul_everyRadius_exp_le (P : LDParameters d) {S lam' : ℝ}
    (hlam' : 0 < lam') (t r r' : ℝ) {x y : MixedCoeffField d d}
    (hx : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖x k η‖ ≤ S)
    (hy : GevBoundEveryRadius P.s y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r x k η‖ * ‖gevreyMul P t r' y k η‖
        ≤ C * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  have hS0 : (0 : ℝ) ≤ S := le_trans (norm_nonneg _) (hx 0 0)
  have hmu0 : (0 : ℝ) ≤ 2 * lam P t := by
    have h := (lam_pos P t).le
    linarith
  obtain ⟨K, hK0, hK⟩ := exists_sobolevGevreyWeight_everyRadius_exp_le P (r := r + r')
    (mu := 2 * lam P t) hmu0 hlam' hy
  refine ⟨K * S, mul_nonneg hK0 hS0, fun k η => ?_⟩
  have hprod : ‖gevreyMul P t r x k η‖ * ‖gevreyMul P t r' y k η‖
      = sobolevGevreyWeight (r + r') (2 * lam P t) P.s k η * ‖y k η‖ * ‖x k η‖ := by
    rw [norm_gevreyMul, norm_gevreyMul, ← sobolevGevreyWeight_mul_add]
    ring
  have hrhs0 : (0 : ℝ) ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.s)) :=
    mul_nonneg hK0 (Real.exp_pos _).le
  calc ‖gevreyMul P t r x k η‖ * ‖gevreyMul P t r' y k η‖
      = sobolevGevreyWeight (r + r') (2 * lam P t) P.s k η * ‖y k η‖ * ‖x k η‖ := hprod
    _ ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.s)) * S :=
        mul_le_mul (hK k η) (hx k η) (norm_nonneg _) hrhs0
    _ = K * S * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by ring

/-! ## The two shapes the licence bundles read -/

/-- **`Limit.PairingSplit` at a sup-bounded raw slot against an every-radius-bounded regularized
slot**, on the Gevrey-weighted carrier at a common Sobolev order.

This is the same-exponent replacement for `Limit.pairingSplit_gevreyMul_of_gevBound` in
`Limit.RegQuadLicence`'s `hSplitO` and `Limit.QuadEstLicence`'s four `hsp` fields: the raw slot's
Gevrey envelope is gone, and only its order-`0` sup bound survives.

Regime: every `d`, every `P`, every real `t` and `r`; every real `S`.
Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_gevreyMul_of_everyRadius (P : LDParameters d) (t r : ℝ) {S : ℝ}
    {x y : MixedCoeffField d d}
    (hx : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖x k η‖ ≤ S)
    (hy : GevBoundEveryRadius P.s y)
    (hxm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hym : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    PairingSplit (gevreyMul P t r x) (gevreyMul P t r y) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_prod_norm_gevreyMul_everyRadius_exp_le P (lam' := 1) zero_lt_one t r r hx hy
  exact pairingSplit_of_exp_le hC0 zero_lt_one (s_pos P) _ _
    (fun k => aestronglyMeasurable_gevreyMul P t r x k (hxm k))
    (fun k => aestronglyMeasurable_gevreyMul P t r y k (hym k)) hC

/-- **Absolute mode-summability of the weighted pairing**, same hypotheses, ⚠ **no measurability**
(`Limit.summable_norm_integral_of_exp_le` needs none).

This is the same-exponent replacement for `Limit.summable_norm_integral_gevreyMul_of_gevBound` in
`Limit.QuadEstLicence`'s `habs` fields.

Regime: every `d`, every `P`, every real `t` and `r`; every real `S`.
Faithfulness: exact (helper; no source label). -/
theorem summable_norm_integral_gevreyMul_of_everyRadius (P : LDParameters d) (t r : ℝ) {S : ℝ}
    {x y : MixedCoeffField d d}
    (hx : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖x k η‖ ≤ S)
    (hy : GevBoundEveryRadius P.s y) :
    Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t r x k η) * gevreyMul P t r y k η‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_prod_norm_gevreyMul_everyRadius_exp_le P (lam' := 1) zero_lt_one t r r hx hy
  exact summable_norm_integral_of_exp_le hC0 zero_lt_one (s_pos P) _ _ hC

/-! ## The two-envelope form, for slots that are regularized in neither factor -/

/-- **The Gevrey-weighted carrier of a single-envelope datum, at the same exponent and a radius
gap over the weight's own radius `λ(t)`**:

    ‖gevreyMul P t r ĉ(k,η)‖ ≤ K·e^{−((λ₀−λ(t))/2)⟨k,η⟩^{P.s}}   whenever  λ(t) < λ₀ .

`Limit.norm_gevreyMul` followed by
`Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le` at the weight radius `lam P t`.
This is the same-exponent replacement for `Limit.exists_norm_gevreyMul_exp_le` at a slot that is
**not** `S_ε`-regularized and therefore has no every-radius envelope — the background row's
`Limit.regBg` is the one such slot in the tree, and its envelope is available at every radius
below `P.lam1`, which is all the gap needs since `lam P t < P.lam1` at `t ≥ 0`.

Regime: every `d`, every `P`, every real `t` and `r`, every `λ₀ > lam P t`, every real `G`.
Faithfulness: exact (helper; no source label). -/
theorem exists_norm_gevreyMul_sameExponent_exp_le (P : LDParameters d) (t r : ℝ) {lam0 G : ℝ}
    (hgap : lam P t < lam0) {c : MixedCoeffField d d} (hc : GevBound lam0 P.s G c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r c k η‖
        ≤ K * Real.exp (-((lam0 - lam P t) / 2 * mixedBracket k η ^ P.s)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le P (r := r)
    (mu := lam P t) hgap hc
  refine ⟨K, hK0, fun k η => ?_⟩
  rw [norm_gevreyMul]
  exact hK k η

/-- **The product of two Gevrey-weighted carriers, both single-envelope, at the same exponent**,
with only the *first* factor's decay spent:

    ‖gevreyMul P t r x̂‖·‖gevreyMul P t r' ŷ‖ ≤ K₁K₂·e^{−((λ₁−λ(t))/2)⟨k,η⟩^{P.s}} .

The second factor is bounded by its own constant, `e^{−((λ₂−λ(t))/2)⟨X⟩^{P.s}} ≤ 1`. **Lossy on
purpose**, exactly as in `Limit.exists_prod_norm_gevreyMul_exp_le`: both consumers are qualitative.

⚠ Both slots need their own radius gap over `lam P t` here — unlike
`exists_prod_norm_gevreyMul_everyRadius_exp_le` above, where the regularized slot's every-radius
envelope carries the whole product and the raw slot needs no envelope at all.

Regime: every `d`, every `P`, every real `t`, `r`, `r'`, every `λ₁, λ₂ > lam P t`.
Faithfulness: exact (helper; no source label). -/
theorem exists_prod_norm_gevreyMul_sameExponent_exp_le (P : LDParameters d) (t r r' : ℝ)
    {lam1 lam2 G1 G2 : ℝ} (hgap1 : lam P t < lam1) (hgap2 : lam P t < lam2)
    {x y : MixedCoeffField d d} (hx : GevBound lam1 P.s G1 x) (hy : GevBound lam2 P.s G2 y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r x k η‖ * ‖gevreyMul P t r' y k η‖
        ≤ C * Real.exp (-((lam1 - lam P t) / 2 * mixedBracket k η ^ P.s)) := by
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_gevreyMul_sameExponent_exp_le P t r hgap1 hx
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_gevreyMul_sameExponent_exp_le P t r' hgap2 hy
  refine ⟨K1 * K2, mul_nonneg hK10 hK20, fun k η => ?_⟩
  have hb1 := hK1 k η
  have hb2 := hK2 k η
  have hbr : (0 : ℝ) ≤ mixedBracket k η ^ P.s :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hexp2 : Real.exp (-((lam2 - lam P t) / 2 * mixedBracket k η ^ P.s)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith
  have h2' : ‖gevreyMul P t r' y k η‖ ≤ K2 := by
    nlinarith [norm_nonneg (gevreyMul P t r' y k η)]
  have hE0 : (0 : ℝ) < Real.exp (-((lam1 - lam P t) / 2 * mixedBracket k η ^ P.s)) :=
    Real.exp_pos _
  nlinarith [norm_nonneg (gevreyMul P t r x k η), norm_nonneg (gevreyMul P t r' y k η),
    hb1, h2', hK10, hK20, hE0.le]

/-- **`Limit.PairingSplit` at two single-envelope, fibrewise-measurable slots, at the same
exponent** — the same-exponent replacement for `Limit.pairingSplit_gevreyMul_of_gevBound`, used by
the background row `Limit.pairingSplit_gevreyMul_regBg_of_solution`, whose second slot
(`Limit.regBg`) is not `S_ε`-regularized.

Regime: every `d`, every `P`, every real `t` and `r`; both radii above `lam P t`.
Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_gevreyMul_of_gevBound_sameExponent (P : LDParameters d) (t r : ℝ)
    {lam1 lam2 G1 G2 : ℝ} (hgap1 : lam P t < lam1) (hgap2 : lam P t < lam2)
    {x y : MixedCoeffField d d} (hx : GevBound lam1 P.s G1 x) (hy : GevBound lam2 P.s G2 y)
    (hxm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hym : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    PairingSplit (gevreyMul P t r x) (gevreyMul P t r y) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_prod_norm_gevreyMul_sameExponent_exp_le P t r r hgap1 hgap2 hx hy
  exact pairingSplit_of_exp_le hC0 (by linarith : (0 : ℝ) < (lam1 - lam P t) / 2) (s_pos P) _ _
    (fun k => aestronglyMeasurable_gevreyMul P t r x k (hxm k))
    (fun k => aestronglyMeasurable_gevreyMul P t r y k (hym k)) hC

end

end Limit

end LandauDamping
