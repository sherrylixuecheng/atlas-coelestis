import LandauDamping.Limit.Existence.Gevrey.Fields

/-!
# R11 Part A, items A4–A5 — the weighted-envelope estimate at a free weight order and radius pair

`Gevrey/Weighted.lean` and `Gevrey/Fields.lean` prove the workhorse of the solution carrier

    ‖∂_η^β(Ψ_{σ+1,λ†(τ),s}(k,·)·f̂(t,k,·))(ζ)‖ ≤ C·e^{−δ(τ)⟨k,ζ⟩^{s}}

and its two `L^p` consequences, but **hard-wired** to the Sobolev order `Pp.sigma + 1` and to the
radius pair `(lam Pp τ, gevUpgradeRadius Pp τ)`. The datum class needs the same estimate at the
**datum's** order `σ + b + 5` and at the radius pair `(lam', λ₁)`, so this file states it once at a
free quadruple `(r, mu, lamBig, q)` and re-derives the landed forms as specializations.

## The split of the radius gap

The whole estimate is a **radius** gap and no exponent is ever traded. Write `gap = (lamBig−mu)/2`.
The envelope gives `‖b(k,η)‖ ≤ Ĝ·e^{−lamBig·⟨k,η⟩^{p}}` and the weight contributes
`⟨k,η⟩^{r}·e^{mu·⟨k,η⟩^{p}}`, so the two exponentials combine at the same exponent into
`−2·gap·⟨k,η⟩^{p}`. Of that, one `gap` survives into the conclusion and one `gap` absorbs the
polynomial `⟨k,η⟩^{r}` through `AnalysisBase.Analysis.rpow_mul_exp_neg_rpow_le`.

This is the *even* split; `Limit.gevUpgradeRadius` spends a `3/2`-surplus as `gap` plus `gap/2`
instead, so the landed lemmas are **not** literal instances of the ones here — the landed
conclusion decays at `gevUpgradeGap Pp τ = (λ₁ − λ†(τ))/2` while the abstract one at the same
radius pair decays at `(gevUpgradeRadius Pp τ − λ†(τ))/2 = 3(λ₁ − λ†(τ))/8`. The re-derivations at
the foot of this file therefore go through the landed proofs' own constants and are stated as
*separate* corollaries rather than as rewrites of the landed names, which stay exactly as they are.

## Interval and regime

Every `d`; every weight order `r ≥ 0`; every radius pair `0 ≤ mu < lamBig`; every Gevrey exponent
`0 < p ≤ 1`; every field time `t` (the hypotheses are read at that one time only) and every
truncated multi-index range `multiIndexLeDeg d q`. No `τ`, no `ε`, no `LDParameters` field beyond
what the caller supplies.

## Source

No source label of its own: this is the abstract form of P20b's items 52 and 54, whose labelled
readings stay in `Gevrey/Weighted.lean` and `Gevrey/Fields.lean`.

## Main declarations

* `Limit.gevGapAt`, `Limit.gevWeightedMomentConstAt`, `Limit.gevAbsWeightedDerivConstAt`
* `Limit.weighted_gevBound_le_abstract`
* `Limit.pointwise_weighted_gevBound_le_abstract`
* `Limit.S3RegX_gevrey_of_gevBound_abstract`
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The constants -/

/-- **Half the radius surplus**, `gap = (lamBig − mu)/2`: one half survives into the conclusion,
the other absorbs the polynomial factor `⟨k,η⟩^{r}`. -/
def gevGapAt (mu lamBig : ℝ) : ℝ := (lamBig - mu) / 2

theorem gevGapAt_pos {mu lamBig : ℝ} (h : mu < lamBig) : 0 < gevGapAt mu lamBig := by
  rw [gevGapAt]; linarith

theorem gevGapAt_nonneg {mu lamBig : ℝ} (h : mu ≤ lamBig) : 0 ≤ gevGapAt mu lamBig := by
  rw [gevGapAt]; linarith

/-- The bookkeeping identity the absorption runs on: `lamBig − gap − mu = gap`. -/
theorem sub_gevGapAt_sub (mu lamBig : ℝ) :
    lamBig - gevGapAt mu lamBig - mu = gevGapAt mu lamBig := by
  rw [gevGapAt]; ring

/-- **The abstract weighted-moment constant**: the envelope times the polynomial absorption at
rate `gap`. -/
def gevWeightedMomentConstAt (r mu lamBig p Ghat : ℝ) : ℝ :=
  Ghat * polyGevAbsorbConst r (gevGapAt mu lamBig) p

theorem gevWeightedMomentConstAt_nonneg {r mu lamBig p Ghat : ℝ} (hr : 0 ≤ r)
    (hgap : mu ≤ lamBig) (hp : 0 ≤ p) (hG : 0 ≤ Ghat) :
    0 ≤ gevWeightedMomentConstAt r mu lamBig p Ghat :=
  mul_nonneg hG (polyGevAbsorbConst_nonneg hr (gevGapAt_nonneg hgap) hp)

/-- **The abstract weighted-derivative constant**: the Leibniz lead constant of
`FieldTrace.norm_iteratedCoordDerivX_weightMul_le` times `#{|α| ≤ q}` copies of the
weighted-moment constant. -/
def gevAbsWeightedDerivConstAt (d q : ℕ) (r mu lamBig p Ghat : ℝ) : ℝ :=
  ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
    * (((multiIndexLeDeg d q).card : ℝ) * gevWeightedMomentConstAt r mu lamBig p Ghat)

theorem gevAbsWeightedDerivConstAt_nonneg {q : ℕ} {r mu lamBig p Ghat : ℝ} (hr : 0 ≤ r)
    (hgap : mu ≤ lamBig) (hp : 0 ≤ p) (hG : 0 ≤ Ghat) :
    0 ≤ gevAbsWeightedDerivConstAt d q r mu lamBig p Ghat := by
  have hlead : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r := by
    have h1 : (0 : ℝ) ≤ (iicCard d q : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst q mu p r := symbolDerivConst_pos _ _ _ _
    positivity
  have hcard : (0 : ℝ) ≤ ((multiIndexLeDeg d q).card : ℝ) := Nat.cast_nonneg _
  rw [gevAbsWeightedDerivConstAt]
  exact mul_nonneg hlead
    (mul_nonneg hcard (gevWeightedMomentConstAt_nonneg hr hgap hp hG))

/-! ## A4a — the pointwise weighted-moment bound, at a free order and radius pair -/

/-- **The workhorse at a free weight order and radius pair.**

    Ψ_{r,mu,p}(k,η)·‖b(k,η)‖ ≤ C·e^{−gap·⟨k,η⟩^{p}} ,   gap = (lamBig − mu)/2 ,

for any `b` carrying the Gevrey envelope `GevBound lamBig p Ĝ`. This is
`Limit.weighted_gevBound_le` with `(Pp.sigma+1, lam Pp τ, gevUpgradeRadius Pp τ, Pp.s)` replaced by
`(r, mu, lamBig, p)` and the surplus split evenly rather than `2:1`.

Interval and regime: every `d`, every `r ≥ 0`, every `0 ≤ mu < lamBig`, every `p > 0`.

Faithfulness: exact (helper; the abstract form of P20b item 52's `α`-wise content). -/
theorem weighted_gevBound_le_abstract {r mu lamBig p Ghat : ℝ} {b : MixedCoeffField d d}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hmu : 0 ≤ mu) (hgap : mu < lamBig)
    (hgev : GevBound lamBig p Ghat b) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η * ‖b k η‖
      ≤ gevWeightedMomentConstAt r mu lamBig p Ghat
          * Real.exp (-(gevGapAt mu lamBig * mixedBracket k η ^ p)) := by
  set B : ℝ := mixedBracket k η ^ p with hBdef
  set gap : ℝ := gevGapAt mu lamBig with hgapdef
  have hgap0 : (0 : ℝ) < gap := gevGapAt_pos hgap
  have hB0 : (0 : ℝ) ≤ B := Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hG0 : (0 : ℝ) ≤ Ghat := hgev.nonneg
  -- the hypothesized Gevrey envelope, rearranged
  have h50' : Real.exp (lamBig * B) * ‖b k η‖ ≤ Ghat := hgev k η
  have hnorm : ‖b k η‖ ≤ Ghat * Real.exp (-(lamBig * B)) := by
    have hpos : (0 : ℝ) < Real.exp (lamBig * B) := Real.exp_pos _
    rw [← le_div_iff₀' hpos] at h50'
    refine h50'.trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  -- the weight, unfolded
  have hw : sobolevGevreyWeight r mu p k η
      = mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ p) := rfl
  -- the polynomial factor is absorbed by one half of the radius surplus
  have habs : mixedBracket k η ^ r * Real.exp (-(gap * B))
      ≤ polyGevAbsorbConst r gap p := by
    have h := Analysis.rpow_mul_exp_neg_rpow_le (p := r) (lam := gap) (s := p)
      (u := mixedBracket k η) hr hgap0 hp0 (mixedBracket_nonneg k η)
    rw [polyGevAbsorbConst]
    exact h
  have hexpid : Real.exp (mu * B) * Real.exp (-(lamBig * B))
      = Real.exp (-(gap * B)) * Real.exp (-(gap * B)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsplit : lamBig - gap - mu = gap := sub_gevGapAt_sub mu lamBig
    nlinarith [hsplit]
  have hwt0 : (0 : ℝ) ≤ mixedBracket k η ^ r := Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hK0 : (0 : ℝ) ≤ polyGevAbsorbConst r gap p :=
    polyGevAbsorbConst_nonneg hr hgap0.le hp0.le
  rw [gevWeightedMomentConstAt, hw, ← hgapdef]
  calc mixedBracket k η ^ r * Real.exp (mu * mixedBracket k η ^ p) * ‖b k η‖
      = mixedBracket k η ^ r * Real.exp (mu * B) * ‖b k η‖ := by rw [hBdef]
    _ ≤ mixedBracket k η ^ r * Real.exp (mu * B) * (Ghat * Real.exp (-(lamBig * B))) := by
        refine mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = Ghat * (mixedBracket k η ^ r * Real.exp (-(gap * B))) * Real.exp (-(gap * B)) := by
        rw [show mixedBracket k η ^ r * Real.exp (mu * B) * (Ghat * Real.exp (-(lamBig * B)))
              = Ghat * mixedBracket k η ^ r
                  * (Real.exp (mu * B) * Real.exp (-(lamBig * B))) from by ring, hexpid]
        ring
    _ ≤ Ghat * polyGevAbsorbConst r gap p * Real.exp (-(gap * B)) := by
        have := mul_le_mul_of_nonneg_left habs hG0
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-! ## A4 — the pointwise weighted-derivative bound, at a free order and radius pair -/

/-- **R11 item A4 — P20b item 52's conclusion at a free weight order and radius pair.**

`Limit.pointwise_weighted_gevBound_le` with `(Pp.sigma+1, lam Pp τ, gevUpgradeRadius Pp τ,
⌊Pp.m⌋)` replaced by `(r, mu, lamBig, q)`: the Leibniz step
`FieldTrace.norm_iteratedCoordDerivX_weightMul_le` (whose naming hypothesis is free at
`Limit.momentOf`) followed by `Limit.weighted_gevBound_le_abstract` termwise.

Interval and regime: every `d`; every `r ≥ 0`; every `0 ≤ mu < lamBig`; the Gevrey exponent
`0 < p ≤ 1`; one field time `t`; the truncated range `multiIndexLeDeg d q`.

Faithfulness: exact (helper; the abstract form of item 52's conclusion). -/
theorem pointwise_weighted_gevBound_le_abstract {r mu lamBig p Ghat : ℝ}
    {C : ℝ → MixedCoeffField d d} {t : ℝ} {q : ℕ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hmu : 0 ≤ mu) (hgap : mu < lamBig)
    (k : LatticeVec d) (hsm : ContDiff ℝ ∞ fun ζ : X d => C t k (xToEuclidean ζ))
    (hgev : ∀ α ∈ multiIndexLeDeg d q, GevBound lamBig p Ghat (momentOf C t α))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) (ζ : X d) :
    ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * C t k (xToEuclidean z)) ζ‖
      ≤ gevAbsWeightedDerivConstAt d q r mu lamBig p Ghat
          * Real.exp (-(gevGapAt mu lamBig * mixedBracket k (xToEuclidean ζ) ^ p)) := by
  have hsm0 : ContDiff ℝ ∞ (fun z : X d => momentOf C t 0 k (xToEuclidean z)) := by
    simpa only [momentOf_zero] using hsm
  have hvel : IsVelocityMomentFamily (momentOf C t) := isVelocityMomentFamily_momentOf C t
  have hleib := norm_iteratedCoordDerivX_weightMul_le (mu := mu) (p := p) (r := r)
    hp1 q (momentOf C t) hvel k (CoordSobolev.contDiff_nat_of_infty hsm0 (q + 2)) hβ ζ
  simp only [momentOf_zero] at hleib
  set Ca : ℝ := gevWeightedMomentConstAt r mu lamBig p Ghat with hCadef
  set E : ℝ := Real.exp (-(gevGapAt mu lamBig * mixedBracket k (xToEuclidean ζ) ^ p)) with hEdef
  have hterm : ∀ α ∈ multiIndexLeDeg d q,
      sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖momentOf C t α k (xToEuclidean ζ)‖
        ≤ Ca * E := fun α hα =>
    weighted_gevBound_le_abstract hr hp0 hmu hgap (hgev α hα) k (xToEuclidean ζ)
  have hsum : (∑ α ∈ multiIndexLeDeg d q,
        sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖momentOf C t α k (xToEuclidean ζ)‖)
      ≤ ((multiIndexLeDeg d q).card : ℝ) * Ca * E := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    calc (∑ α ∈ multiIndexLeDeg d q,
            sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖momentOf C t α k (xToEuclidean ζ)‖)
        ≤ ((multiIndexLeDeg d q).card : ℝ) * (Ca * E) := h
      _ = ((multiIndexLeDeg d q).card : ℝ) * Ca * E := by ring
  have hlead : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r := by
    have h1 : (0 : ℝ) ≤ (iicCard d q : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst q mu p r := symbolDerivConst_pos _ _ _ _
    positivity
  refine hleib.trans ?_
  rw [gevAbsWeightedDerivConstAt, ← hCadef]
  refine (mul_le_mul_of_nonneg_left hsum hlead).trans (le_of_eq ?_)
  ring

/-! ## A5 — `S3RegX` of the weighted fibre, at a free order and radius pair -/

/-- **R11 item A5 — P20b item 54's conclusion at a free weight order and radius pair.**

The three conjuncts of `FieldTrace.S3RegX` at the weighted fibre
`Ψ_{r,mu,p}(k,·)·ĉ(t,k,·)`: smoothness is the weight's times `hsm`, and the `L¹`/`L²` clauses are
`Limit.pointwise_weighted_gevBound_le_abstract` dominated by
`Limit.integrable_exp_neg_mixedBracket_rpow_chart` at rate `gap` and at rate `2·gap`.

Interval and regime: as A4.

Faithfulness: exact (helper; the abstract form of item 54's conclusion). -/
theorem S3RegX_gevrey_of_gevBound_abstract {r mu lamBig p Ghat : ℝ}
    {C : ℝ → MixedCoeffField d d} {t : ℝ} {q : ℕ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hmu : 0 ≤ mu) (hgap : mu < lamBig)
    (k : LatticeVec d) (hsm : ContDiff ℝ ∞ fun ζ : X d => C t k (xToEuclidean ζ))
    (hgev : ∀ α ∈ multiIndexLeDeg d q, GevBound lamBig p Ghat (momentOf C t α)) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)
        * momentOf C t 0 k (xToEuclidean ζ)) := by
  set gap : ℝ := gevGapAt mu lamBig with hgapdef
  set Cw : ℝ := gevAbsWeightedDerivConstAt d q r mu lamBig p Ghat with hCwdef
  have hgap0 : (0 : ℝ) < gap := gevGapAt_pos hgap
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)
          * momentOf C t 0 k (xToEuclidean ζ))
      = fun ζ : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * C t k (xToEuclidean ζ) := by
    simp only [momentOf_zero]
  rw [hfun]
  have hΨc : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)) :=
    CoordSobolev.contDiff_comp_toEuclid (Complex.ofRealCLM.contDiff.comp
      ((contDiff_sobolevGevreyWeight mu p r k).of_le le_top))
  have hprod : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)
        * C t k (xToEuclidean ζ)) := hΨc.mul hsm
  refine ⟨CoordSobolev.contDiff_nat_of_infty hprod (q + 2), ?_, ?_⟩
  · intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d q := mem_multiIndexLeDeg.mpr hβ
    have hmeas := (contDiff_iteratedCoordDerivX β hprod).continuous.aestronglyMeasurable
      (μ := (volume : Measure (X d)))
    have hdom := (integrable_exp_neg_mixedBracket_rpow_chart hgap0 hp0 k).const_mul Cw
    exact hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ =>
      pointwise_weighted_gevBound_le_abstract hr hp0 hp1 hmu hgap k hsm hgev hβ' ζ)
  · intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d q := mem_multiIndexLeDeg.mpr hβ
    have hcont := (contDiff_iteratedCoordDerivX β hprod).continuous
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    have hdom2 := (integrable_exp_neg_mixedBracket_rpow_chart (delta := 2 * gap)
      (by linarith) hp0 k).const_mul (Cw ^ 2)
    refine hdom2.mono' (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    have hptw := pointwise_weighted_gevBound_le_abstract hr hp0 hp1 hmu hgap k hsm hgev hβ' ζ
    have hsq : (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ p))) ^ 2
        = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ p)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖iteratedCoordDerivX β (fun ζ : X d =>
            ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)
              * C t k (xToEuclidean ζ)) ζ‖ ^ 2
        ≤ (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ p))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hptw 2
      _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ p)) := hsq

/-! ## A5b — the `L²` fibre integrability at a free order and radius pair -/

/-- **P20b item 53's conclusion at a free weight order and radius pair** — the squared pointwise
bound of `Limit.weighted_gevBound_le_abstract` dominated by the fibre majorant at twice the gap.

Stated at a **free** coefficient `b` carrying the envelope, with continuity of the fibre as the
only regularity hypothesis; the `Limit.momentOf` reading is the corollary below. R11 item A7 is
this lemma at `b := f_in α`, where the fibre's continuity is `Limit.MomentData.hincontAll`.

Interval and regime: as A4.

Faithfulness: exact (helper). -/
theorem integrable_weighted_sq_of_gevBound {r mu lamBig p Ghat : ℝ} {b : MixedCoeffField d d}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hmu : 0 ≤ mu) (hgap : mu < lamBig) (k : LatticeVec d)
    (hcont0 : Continuous (b k)) (hgev : GevBound lamBig p Ghat b) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) ^ 2) volume := by
  set gap : ℝ := gevGapAt mu lamBig with hgapdef
  set Cw : ℝ := gevWeightedMomentConstAt r mu lamBig p Ghat with hCdef
  have hgap0 : (0 : ℝ) < gap := gevGapAt_pos hgap
  have hC0 : (0 : ℝ) ≤ Cw := gevWeightedMomentConstAt_nonneg hr hgap.le hp0.le hgev.nonneg
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) ^ 2) := by
    have hΨ : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ) :=
      (contDiff_sobolevGevreyWeight mu p r k).continuous
    exact (hΨ.mul hcont0.norm).pow 2
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ p))) volume :=
    (integrable_exp_neg_mixedBracket_rpow (by linarith) hp0 k).const_mul (Cw ^ 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hptw := weighted_gevBound_le_abstract hr hp0 hmu hgap hgev k ξ
  have hΨ0 : (0 : ℝ) ≤ sobolevGevreyWeight r mu p k ξ := (sobolevGevreyWeight_pos _ _ _ k ξ).le
  have hsq : (Cw * Real.exp (-(gap * mixedBracket k ξ ^ p))) ^ 2
      = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ p)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) ^ 2
      ≤ (Cw * Real.exp (-(gap * mixedBracket k ξ ^ p))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hptw 2
    _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ p)) := hsq

/-- `Limit.integrable_weighted_sq_of_gevBound` at `b := momentOf C t α`, whose fibre is continuous
because `Limit.contDiff_momentOf_fibre` differentiates the generating field's own fibre.

Faithfulness: exact (helper). -/
theorem integrable_gevrey_of_gevBound_abstract {r mu lamBig p Ghat : ℝ}
    {C : ℝ → MixedCoeffField d d} {t : ℝ} (hr : 0 ≤ r) (hp0 : 0 < p) (hmu : 0 ≤ mu)
    (hgap : mu < lamBig) (k : LatticeVec d)
    (hsm : ContDiff ℝ ∞ fun ζ : X d => C t k (xToEuclidean ζ)) {α : Fin d → ℕ}
    (hgev : GevBound lamBig p Ghat (momentOf C t α)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖momentOf C t α k ξ‖) ^ 2) volume :=
  integrable_weighted_sq_of_gevBound hr hp0 hmu hgap k
    (contDiff_momentOf_fibre hsm α).continuous hgev

/-! ## The weighted fibre is uniformly bounded -/

/-- **The weighted fibre's sup bound**, the `BddAbove` half of R11 item A6: the pointwise estimate
of `Limit.weighted_gevBound_le_abstract` with the surviving exponential discarded
(`Real.exp_le_one_iff_of_nonneg`-style: the exponent is `≤ 0`).

The bound is **independent of the mode `k`**, which is strictly more than a per-mode `BddAbove`
needs.

Faithfulness: exact (helper). -/
theorem weighted_le_gevWeightedMomentConstAt {r mu lamBig p Ghat : ℝ} {b : MixedCoeffField d d}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hmu : 0 ≤ mu) (hgap : mu < lamBig)
    (hgev : GevBound lamBig p Ghat b) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η * ‖b k η‖
      ≤ gevWeightedMomentConstAt r mu lamBig p Ghat := by
  have hptw := weighted_gevBound_le_abstract hr hp0 hmu hgap hgev k η
  have hC0 : (0 : ℝ) ≤ gevWeightedMomentConstAt r mu lamBig p Ghat :=
    gevWeightedMomentConstAt_nonneg hr hgap.le hp0.le hgev.nonneg
  have hexp : Real.exp (-(gevGapAt mu lamBig * mixedBracket k η ^ p)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have h1 : (0 : ℝ) < gevGapAt mu lamBig := gevGapAt_pos hgap
    have h2 : (0 : ℝ) ≤ mixedBracket k η ^ p := Real.rpow_nonneg (mixedBracket_nonneg k η) _
    nlinarith
  refine hptw.trans ?_
  nlinarith [hC0, hexp, Real.exp_pos (-(gevGapAt mu lamBig * mixedBracket k η ^ p))]

end

end Limit

end LandauDamping
