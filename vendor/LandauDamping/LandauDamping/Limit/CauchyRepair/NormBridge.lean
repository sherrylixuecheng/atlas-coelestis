import LandauDamping.Limit.Classes
import LandauDamping.Gevrey.Nonlinear.Decomposition.ShearSum

/-!
# The `ennMixedL2` ↔ `weightedCoeffSq` bridge

P15a's two headline estimates (`lem:P15a-product` and `lem:P15a-commutator`) are proved by
majorant arguments whose engine — the landed sheared Minkowski bounds
(`Nonlinear.ennMixedL2_enorm_shearConv_le`, `Limit.mixedL2_le_l2_weight_mul_l1L2`) — lives on the
`ennMixedL2` carrier, while their conclusions are stated in `sobolevNormQ`, which is built on
`weightedCoeffSq`. This file is the two-line dictionary between the two.

## Why it is two lines, and why the carrier seam is *not* in the way

`MATH-P09-carrier-seam` records that the bridge
`mixedL2 (weightMul W a) = √((weightedCoeffSq W a).toReal)` "exists in **neither** repo", and that
is still true of the *real-valued* `mixedL2`, which carries **two** junk branches (`toReal ⊤ = 0`
and a real `tsum` of a non-summable family is `0`) and therefore needs finiteness and summability
hypotheses on both sides before it can be stated at all.

At the `ℝ≥0∞` level there are no junk branches and the identity is definitional unfolding:

    ennMixedL2 F = (∑'_k ∫⁻_η F(k,η)²)^{1/2}        (`ennMixedL2`, `ennL2`, `ennFiberL2`)
    weightedCoeffSq W a = ∑'_k ∫⁻_η ofReal(W k η)²·‖a(k,η)‖ₑ²

so at `F(k,η) = ofReal(W k η)·‖a(k,η)‖ₑ` the two agree after one square. **No hypothesis at all**:
`ennMixedL2_weighted_sq` below is unconditional, `W` may take negative values (`ENNReal.ofReal`
kills them on both sides identically), and both sides may be `⊤`.

Finiteness enters only where the packet leaves `ℝ≥0∞` for `ℝ`, and there it is the standing
`weightedCoeffSq … ≠ ⊤` that every `Limit/` statement already carries.

**This does not close `MATH-P09-carrier-seam`** and does not fire its trigger (which is a P09
instantiation lemma, or a restatement of P07's/P08's estimate at the other carrier — neither
happens here). It does supply, for the `ℝ≥0∞` half, the dictionary that entry says is missing; a
future P09 pass needs the harder real-valued `mixedL2` version, whose two junk branches are the
actual content of that entry.

## Interval and regime

No `t`, no field, no profile: this file is pure carrier bookkeeping, valid for every weight, every
coefficient field and every `d`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- **The bridge, squared and hypothesis-free.** With the weight folded into the integrand,
`ennMixedL2` squared **is** `weightedCoeffSq`:

    ennMixedL2 (fun k η => ofReal(W k η)·‖a(k,η)‖ₑ)² = 𝓜(W·a) .

Unconditional: every weight (negative values are sent to `0` by `ENNReal.ofReal` on both sides
alike), every coefficient field, `⊤` a legitimate value on either side. -/
theorem ennMixedL2_weighted_sq (W : MixedWeight d d) (a : MixedCoeffField d d) :
    ennMixedL2 (fun k η => ENNReal.ofReal (W k η) * ‖a k η‖ₑ) ^ 2
      = weightedCoeffSq W (mixedCoeffUncurry a) := by
  have hmix : ennMixedL2 (fun k η => ENNReal.ofReal (W k η) * ‖a k η‖ₑ)
      = (∑' k : LatticeVec d,
          ∫⁻ η : EuclideanSpace ℝ (Fin d),
            (ENNReal.ofReal (W k η) * ‖a k η‖ₑ) ^ 2) ^ ((2 : ℝ)⁻¹) := by
    rw [ennMixedL2, ennL2]
    congr 1
    exact tsum_congr fun k => ennFiberL2_sq _ k
  rw [hmix, Nonlinear.ennRpowHalf_sq, weightedCoeffSq]
  refine tsum_congr fun k => lintegral_congr fun η => ?_
  rw [mul_pow]
  rfl

/-- **The bridge in the direction the majorant arguments consume it.** A bound on the weighted
`ennMixedL2` descends to `sobolevNormQ`.

`sobolevNormQ` takes the junk value `0` when its functional is `⊤`, so this direction needs no
finiteness hypothesis: on the junk branch the left side is `0 ≤ C`. -/
theorem sobolevNormQ_le_of_ennMixedL2_le {q : ℝ} (a : MixedCoeffField d d) {C : ℝ} (hC : 0 ≤ C)
    (h : ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖a k η‖ₑ)
          ≤ ENNReal.ofReal C) :
    sobolevNormQ q (mixedCoeffUncurry a) ≤ C := by
  have hsq : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a)
      ≤ ENNReal.ofReal C ^ 2 := by
    rw [← ennMixedL2_weighted_sq (sobolevWeight q) a]
    exact pow_le_pow_left' h 2
  rcases eq_or_ne (weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a)) ⊤ with htop | hne
  · rw [sobolevNormQ, htop]
    simpa using hC
  · rw [sobolevNormQ]
    have htoReal : (weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a)).toReal ≤ C ^ 2 := by
      have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hsq
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] at this
    calc Real.sqrt (weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a)).toReal
        ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt htoReal
      _ = C := Real.sqrt_sq hC

/-- **The same majorant that gives the bound gives finiteness, for free.**

Every majorant argument in this layer establishes `ennMixedL2 (weight·field) ≤ ofReal C` and then
descends by `sobolevNormQ_le_of_ennMixedL2_le`. That descent throws away exactly one fact its
consumers need: `sobolevNormQ` is a `toReal`, so a bound on it says nothing on the branch where the
functional is `⊤`, and every triangle inequality (`sobolevNormQ_add_le`), mixed-norm comparison
(`l1L2Norm_le_sobolevNormQ`) and Cauchy–Schwarz (`abs_re_coeffPairing_le`) downstream requires
`≠ ⊤` on the *dominating* side.

`ennMixedL2_weighted_sq` makes the recovery a one-liner: the functional **is** the squared
`ennMixedL2`, and a quantity bounded by a finite one is finite. Stated separately from
`sobolevNormQ_le_of_ennMixedL2_le` so that a landed estimate can expose finiteness as a companion
theorem without its own statement changing (register entry `MATH-P15a-uniqueness-assembly`,
blocker 1).

No sign hypothesis on `C`: if `C < 0` then `ENNReal.ofReal C = 0` and the hypothesis forces the
functional to be `0`. -/
theorem weightedCoeffSq_ne_top_of_ennMixedL2_ne_top {q : ℝ} (a : MixedCoeffField d d)
    (h : ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖a k η‖ₑ) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤ := by
  rw [← ennMixedL2_weighted_sq (sobolevWeight q) a]
  exact ENNReal.pow_ne_top h

/-- `weightedCoeffSq_ne_top_of_ennMixedL2_ne_top` in the shape the majorant arguments produce:
a bound by `ENNReal.ofReal C` is in particular a bound by something finite. -/
theorem weightedCoeffSq_ne_top_of_ennMixedL2_le {q : ℝ} (a : MixedCoeffField d d) {C : ℝ}
    (h : ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖a k η‖ₑ)
          ≤ ENNReal.ofReal C) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤ :=
  weightedCoeffSq_ne_top_of_ennMixedL2_ne_top a (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

/-- **The bridge in the direction the majorant arguments produce it.** The weighted `ennMixedL2`
of a field with finite functional **is** `ENNReal.ofReal` of its `sobolevNormQ`.

`hfin` is the standing `≠ ⊤` every `Limit/` statement carries, and it is genuinely needed: without
it the left side is `⊤` while `sobolevNormQ` reads its junk value `0`. -/
theorem ennMixedL2_weighted_eq_ofReal_sobolevNormQ {q : ℝ} (a : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖a k η‖ₑ)
      = ENNReal.ofReal (sobolevNormQ q (mixedCoeffUncurry a)) := by
  set M : ℝ≥0∞ := ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖a k η‖ₑ) with hM
  have hMsq : M ^ 2 = weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) :=
    ennMixedL2_weighted_sq (sobolevWeight q) a
  have hsqne : M ^ 2 ≠ ⊤ := by rw [hMsq]; exact hfin
  have hMne : M ≠ ⊤ := by
    intro hcon
    exact hsqne (by rw [hcon]; simp)
  have hval : (M ^ 2).toReal = (weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a)).toReal :=
    congrArg ENNReal.toReal hMsq
  rw [ENNReal.toReal_pow] at hval
  rw [sobolevNormQ, ← hval, Real.sqrt_sq ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hMne]

end

end Limit

end LandauDamping
