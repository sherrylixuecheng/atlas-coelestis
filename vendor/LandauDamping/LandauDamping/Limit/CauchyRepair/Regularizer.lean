import LandauDamping.Limit.RegularizerBounded

/-!
# `rem:P15a-vbeta-Jeps` — the regularizers are bounded on `X_low`

`rem:P15a-vbeta-Jeps` asserts that `‖J_εh‖_{X_low} ≤ C_J‖h‖_{X_low}` is "stated at `X_low`'s order
`q_0` exactly as already used elsewhere in this file". **It is not landed.** The landed
`lem:P15-reg-bounded` (`Limit/RegularizerBounded.lean`) is stated at the **Gevrey** weight
`sobolevGevreyWeight (σ+1) (lam P t) P.s`, never at the bare Sobolev weight `sobolevWeight q0`
that `X_low` is built from (`sobolevNormQ`, `xlowNorm`, `Limit/Classes.lean`). So the source cites
as available at order `q_0` something that exists here only at the Gevrey weight, and **this file
supplies what the citation assumes**.

## What this file does (GATE-D branch (a))

It **re-runs `enerFun_Jeps_le`'s route at the bare weight**, editing nothing landed. The four
steps mirror, in order,

* `gevrey_weight_mul_thetaeps_le`  ↦ `sobolev_weight_mul_thetaeps_le`,
* `lintegral_gevrey_Jeps_le`       ↦ `lintegral_sobolev_Jeps_le`,
* `gevreyNormB_Jeps_le`            ↦ `sobolevNormQ_Jeps_le`,
* `enerFun_Jeps_le`                ↦ `xlowNorm_Jeps_le`,

and the `S_ε` half mirrors `gevreyNormB_Seps_le` ↦ `sobolevNormQ_Seps_le` ↦ `xlowNorm_Seps_le`.
`enorm_Jeps_le_lintegral` and `lintegral_conv_sq_le` are **weight-free** and are reused verbatim
from the landed file rather than restated.

## The constant, and a disclosed deviation from the blueprint's displayed signature

The blueprint's item-22 signature writes the constant as `CJ d P eps1`. That is the *Gevrey*
constant `2^{(σ+1)/2}·max 1 Γ_*^{(0)}(σ+1, λ(0), s)` and it is the **wrong object at the bare
weight**: nothing in this file carries a Gevrey radius, the Peetre factor here is `2^{q_0/2}`, and
the heat mass to absorb is `Γ_*^{(0)}(q_0, 0, 1)`. What is landed instead is

    CJlow d q0 = 2^{q_0/2} · max 1 Γ_*^{(0)}(q_0, 0, 1) ,

the honest reading of GATE-D(a)'s "states the `X_low` version directly". This is a **disclosed
deviation from the blueprint's displayed signature**, not from its mathematics: the inequality
proved is exactly `‖J_εh‖_{X_low} ≤ C‖h‖_{X_low}` with an explicit `ε`- and `t`-uniform `C ≥ 1`,
which is what `rem:P15a-vbeta-Jeps` and every downstream consumer use. `eps1` is retained as an
argument to keep the blueprint's shape; it is used *only* through `eps ≤ eps1 ≤ 1` and does not
occur in the constant, exactly as in the landed `CJ`.

## Interval and regime

`ε ∈ (0, ε₁]` with `ε₁ ≤ 1` — the regime of P11's Gaussian–Gevrey absorption, at the degenerate
Gevrey data `μ = 0`, `p = 1`. `q_0 ≥ 0` is needed for the Peetre step (an `rpow` monotonicity) and
for `1 ≤ C_Jlow`; downstream it arrives as `q0Admissible.pos`.

**There is no `0 ≤ t` hypothesis here, and that is a genuine strengthening over the Gevrey
version.** In `gevrey_weight_mul_thetaeps_le` the hypothesis `ht : 0 ≤ t` is spent in exactly one
place, `lam_le_lam_zero`, pinning the Gevrey radius at `λ(0)` so that the `L¹` kernel is `t`-free.
At the bare weight there is no radius to pin: the weight `⟨k,η⟩^{q_0}` carries no `t` at all, so
`lam_le_lam_zero` has no consumer and the hypothesis disappears. The bare-weight bounds therefore
hold at **every** `t`, as does the `S_ε` half in both versions.

The finiteness hypotheses `hfin` are the standing ones: `sobolevNormQ` takes the junk value `0`
when its `ℝ≥0∞` functional is infinite, so a comparison whose *dominating* side is infinite is
false as stated in `ℝ`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The bare heat kernel and its mass

The `L¹` factor of Young's inequality at the bare weight: the heat kernel carrying only the Peetre
factor `2^{q_0/2}` and the polynomial weight `⟨w⟩^{q_0}` that the Peetre split sheds. This is
`heatGevreyKernel` with the Gevrey exponential deleted, i.e. its `λ = 0` degeneration, and it is a
separate `def` rather than a specialization because `heatGevreyKernel`'s order is pinned at `σ+1`
and its radius at `λ(0)`. -/

/-- `K^♭_ε(w) := 2^{q_0/2}·Θ_ε(w)·⟨w⟩^{q_0}`, the `L¹` kernel of the bare-weight Young step.

Regime: `0 < ε ≤ 1` for the mass bound, `0 ≤ q_0` for everything downstream; no `t` and no Gevrey
radius occur, which is why the bare-weight bounds hold at every time. -/
def bareHeatKernel (q0 ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 ^ (q0 / 2) * (thetaepsHeat ε w * jbr w ^ q0)

theorem bareHeatKernel_nonneg (q0 : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ bareHeatKernel q0 ε w := by
  have h1 : (0 : ℝ) ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε w
  have h2 : (0 : ℝ) ≤ jbr w ^ q0 := Real.rpow_nonneg (jbr_pos w).le _
  have h3 : (0 : ℝ) < 2 ^ (q0 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [bareHeatKernel]
  positivity

theorem continuous_bareHeatKernel (q0 ε : ℝ) :
    Continuous (bareHeatKernel (d := d) q0 ε) := by
  have h1 : Continuous fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w := by
    unfold thetaepsHeat
    exact continuous_const.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
  exact continuous_const.mul (h1.mul (continuous_jbr_rpow q0))

/-- The bare kernel is integrable for `0 < ε ≤ 1` — P11's `integrable_thetaepsHeat_mul_gevrey` at
the degenerate Gevrey data `μ = 0`, `p = 1`, times a constant. -/
theorem integrable_bareHeatKernel {q0 : ℝ} (hq0 : 0 ≤ q0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (bareHeatKernel (d := d) q0 ε) volume := by
  have h := integrable_thetaepsHeat_mul_gevrey (n := d) hε0 hε1
    (r := q0) (mu := 0) (p := 1) hq0 le_rfl one_pos (by norm_num)
  have hcongr : (fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat ε w * Real.exp (0 * jbr w ^ (1 : ℝ)) * jbr w ^ q0)
      = fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w * jbr w ^ q0 := by
    funext w
    rw [zero_mul, Real.exp_zero, mul_one]
  rw [hcongr] at h
  exact h.const_mul _

/-! ## The constant `C_Jlow` -/

/-- **The bare-weight regularizer constant.**

`C_Jlow := 2^{q_0/2} · max 1 Γ_*^{(0)}(q_0, 0, 1)`: the Peetre factor of the bare-weight split
times the (truncated) mass of `Θ_ε(w)⟨w⟩^{q_0}`, uniformly in `0 < ε ≤ 1`.

Shape-for-shape `CJ`, with the Gevrey data degenerated: order `σ+1 ↦ q_0`, radius `λ(0) ↦ 0`,
Gevrey exponent `s ↦ 1`. As with `CJ`, no `ε₁` occurs — the absorption bound is uniform on the
whole regime `(0,1]` — and the `max 1` is what makes `one_le_CJlow` hold with no hypothesis beyond
`0 ≤ q_0`, so the contraction half (`S_ε`) and the genuinely bounded half (`Θ_ε ∗`) can be stated
at one constant. -/
def CJlow (d : ℕ) (q0 : ℝ) : ℝ := 2 ^ (q0 / 2) * max 1 (GammaStarMoment d 0 q0 0 1)

theorem CJlow_def (d : ℕ) (q0 : ℝ) :
    CJlow d q0 = 2 ^ (q0 / 2) * max 1 (GammaStarMoment d 0 q0 0 1) := rfl

/-- `1 ≤ C_Jlow` for `0 ≤ q_0`. Both factors are `≥ 1`: the Peetre factor because `q_0 ≥ 0`, the
second by construction. -/
theorem one_le_CJlow (d : ℕ) {q0 : ℝ} (hq0 : 0 ≤ q0) : 1 ≤ CJlow d q0 := by
  have h1 : (1 : ℝ) ≤ 2 ^ (q0 / 2) := by
    refine Real.one_le_rpow (by norm_num) ?_
    linarith
  have h2 : (1 : ℝ) ≤ max 1 (GammaStarMoment d 0 q0 0 1) := le_max_left _ _
  rw [CJlow]
  nlinarith

theorem CJlow_pos (d : ℕ) {q0 : ℝ} (hq0 : 0 ≤ q0) : 0 < CJlow d q0 :=
  lt_of_lt_of_le zero_lt_one (one_le_CJlow d hq0)

theorem CJlow_nonneg (d : ℕ) {q0 : ℝ} (hq0 : 0 ≤ q0) : 0 ≤ CJlow d q0 :=
  (CJlow_pos d hq0).le

/-- **The bare kernel mass is `≤ C_Jlow`, uniformly in `ε ∈ (0,1]`.**

`integral_thetaepsHeat_mul_pow_gevrey_le` at `j = 0`, `μ = 0`, `p = 1`, with the substitution
`w = ε•y` already performed inside that lemma; `ε^0 = 1` is the whole of the `ε`-uniformity. -/
theorem integral_bareHeatKernel_le {q0 : ℝ} (hq0 : 0 ≤ q0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ w : EuclideanSpace ℝ (Fin d), bareHeatKernel q0 ε w ≤ CJlow d q0 := by
  have hj := integral_thetaepsHeat_mul_pow_gevrey_le (n := d) hε0 hε1 0
    (r := q0) (mu := 0) (p := 1) hq0 le_rfl one_pos (by norm_num)
  have hcongr : ∫ w : EuclideanSpace ℝ (Fin d),
      thetaepsHeat ε w * ‖w‖ ^ 0 * Real.exp (0 * jbr w ^ (1 : ℝ)) * jbr w ^ q0
      = ∫ w : EuclideanSpace ℝ (Fin d), thetaepsHeat ε w * jbr w ^ q0 :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => by
      simp only [pow_zero, mul_one, zero_mul, Real.exp_zero])
  rw [hcongr, pow_zero, one_mul] at hj
  have hpow : (0 : ℝ) < 2 ^ (q0 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : ∫ w : EuclideanSpace ℝ (Fin d), bareHeatKernel q0 ε w
      = 2 ^ (q0 / 2) * ∫ w : EuclideanSpace ℝ (Fin d), thetaepsHeat ε w * jbr w ^ q0 := by
    simp only [bareHeatKernel]
    exact integral_const_mul _ _
  rw [hmul, CJlow]
  have hle : GammaStarMoment d 0 q0 0 1 ≤ max 1 (GammaStarMoment d 0 q0 0 1) :=
    le_max_right _ _
  calc 2 ^ (q0 / 2) * ∫ w : EuclideanSpace ℝ (Fin d), thetaepsHeat ε w * jbr w ^ q0
      ≤ 2 ^ (q0 / 2) * GammaStarMoment d 0 q0 0 1 :=
        mul_le_mul_of_nonneg_left hj hpow.le
    _ ≤ 2 ^ (q0 / 2) * max 1 (GammaStarMoment d 0 q0 0 1) :=
        mul_le_mul_of_nonneg_left hle hpow.le

/-! ## The Peetre step at the bare weight -/

/-- **The bare-weight Peetre step**, moving the Sobolev weight across the heat kernel:

    ⟨k,η⟩^{q_0}·Θ_ε(η−ξ) ≤ K^♭_ε(η−ξ)·⟨k,ξ⟩^{q_0} .

`CylinderFourier.mixedBracket_peetre` at `k₁ = k`, `k₂ = 0`, `η₁ = ξ`, `η₂ = η − ξ` (so that
`⟨0, η−ξ⟩ = ⟨η−ξ⟩` by `mixedBracket_zero`), raised to the power `q_0 ≥ 0`, with
`(√2)^{q_0} = 2^{q_0/2}`.

Regime: every `k`, every `η, ξ`, every `0 < ε`, and `0 ≤ q_0` — **no hypothesis on `t`**, unlike
`gevrey_weight_mul_thetaeps_le`, whose `0 ≤ t` is spent only on `lam_le_lam_zero`; the bare weight
has no Gevrey radius to pin.

faithfulness: exact — helper for `rem:P15a-vbeta-Jeps`. -/
theorem sobolev_weight_mul_thetaeps_le {q0 ε : ℝ} (hq0 : 0 ≤ q0) (hε : 0 < ε)
    (k : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q0 k η * thetaepsHeat ε (η - ξ)
      ≤ bareHeatKernel q0 ε (η - ξ) * sobolevWeight q0 k ξ := by
  have hk : k + 0 = k := add_zero k
  have hadd : ξ + (η - ξ) = η := by abel
  have hpeetre := CylinderFourier.mixedBracket_peetre (n := d) k 0 ξ (η - ξ)
  rw [hk, hadd, mixedBracket_zero] at hpeetre
  have hb0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hbξ : (0 : ℝ) ≤ mixedBracket k ξ := mixedBracket_nonneg k ξ
  have hj0 : (0 : ℝ) ≤ jbr (η - ξ) := (jbr_pos (η - ξ)).le
  have hth : (0 : ℝ) ≤ thetaepsHeat ε (η - ξ) := thetaepsHeat_nonneg hε _
  have hsqrt2 : Real.sqrt 2 ^ q0 = (2 : ℝ) ^ (q0 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpow : mixedBracket k η ^ q0
      ≤ 2 ^ (q0 / 2) * (mixedBracket k ξ ^ q0 * jbr (η - ξ) ^ q0) := by
    calc mixedBracket k η ^ q0 ≤ (Real.sqrt 2 * mixedBracket k ξ * jbr (η - ξ)) ^ q0 :=
          Real.rpow_le_rpow hb0 hpeetre hq0
      _ = Real.sqrt 2 ^ q0 * mixedBracket k ξ ^ q0 * jbr (η - ξ) ^ q0 := by
          rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) hbξ) hj0,
            Real.mul_rpow (Real.sqrt_nonneg 2) hbξ]
      _ = 2 ^ (q0 / 2) * (mixedBracket k ξ ^ q0 * jbr (η - ξ) ^ q0) := by
          rw [hsqrt2]; ring
  rw [sobolevWeight_apply, sobolevWeight_apply, bareHeatKernel]
  calc mixedBracket k η ^ q0 * thetaepsHeat ε (η - ξ)
      ≤ 2 ^ (q0 / 2) * (mixedBracket k ξ ^ q0 * jbr (η - ξ) ^ q0)
          * thetaepsHeat ε (η - ξ) :=
        mul_le_mul_of_nonneg_right hpow hth
    _ = 2 ^ (q0 / 2) * (thetaepsHeat ε (η - ξ) * jbr (η - ξ) ^ q0)
          * mixedBracket k ξ ^ q0 := by ring

/-! ## The `k`-fibre bound -/

/-- **The `k`-fibre of the bare-weight `J^♭_ε` bound**: Young's inequality applied once, at one
lattice mode.

`enorm_Jeps_le_lintegral` (weight-free, reused verbatim from `Limit/RegularizerBounded.lean`),
then `sobolev_weight_mul_thetaeps_le`, then `lintegral_conv_sq_le` against the `L¹` kernel
`bareHeatKernel`, whose mass is `≤ C_Jlow` for every `0 < ε ≤ 1`.

Regime: `0 ≤ q_0`, `0 < ε ≤ 1`, **every** `t` (none occurs).

faithfulness: exact — helper for `rem:P15a-vbeta-Jeps`. -/
theorem lintegral_sobolev_Jeps_le {q0 : ℝ} (hq0 : 0 ≤ q0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (c : MixedCoeffField d d) (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (sobolevWeight q0 k η) ^ 2
        * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
      ≤ ENNReal.ofReal (CJlow d q0) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (sobolevWeight q0 k η) ^ 2
              * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
  set B : EuclideanSpace ℝ (Fin d) → ℝ := fun η => sobolevWeight q0 k η with hBdef
  set κ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (bareHeatKernel q0 ε w) with hκdef
  set G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (B ξ) * ‖c k ξ‖ₑ with hGdef
  have hκmeas : Measurable κ :=
    (continuous_bareHeatKernel q0 ε).measurable.ennreal_ofReal
  have hGmeas : AEMeasurable G volume :=
    (((measurable_sobolevWeight q0 k).ennreal_ofReal).aemeasurable).mul (hc k).enorm
  have hmass : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w)
      = ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin d), bareHeatKernel q0 ε w) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_bareHeatKernel hq0 hε0 hε1)
      (Filter.Eventually.of_forall (bareHeatKernel_nonneg q0 hε0))).symm
  have hMne : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ≠ ⊤ := by
    rw [hmass]; exact ENNReal.ofReal_ne_top
  have hMle : (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ≤ ENNReal.ofReal (CJlow d q0) := by
    rw [hmass]; exact ENNReal.ofReal_le_ofReal (integral_bareHeatKernel_le hq0 hε0 hε1)
  have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
    intro η
    calc ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ
        ≤ ENNReal.ofReal (B η)
            * ∫⁻ ξ, ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
          gcongr
          exact enorm_Jeps_le_lintegral hε0 c k η
      _ = ∫⁻ ξ, ENNReal.ofReal (B η)
            * (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
          refine lintegral_mono fun ξ => ?_
          have hreal := sobolev_weight_mul_thetaeps_le (d := d) hq0 hε0 k η ξ
          have hB0 : (0 : ℝ) ≤ B η := (sobolevWeight_pos q0 k η).le
          have hK0 : (0 : ℝ) ≤ bareHeatKernel q0 ε (η - ξ) :=
            bareHeatKernel_nonneg q0 hε0 _
          calc ENNReal.ofReal (B η)
                * (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ)
              = ENNReal.ofReal (B η * thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
                rw [ENNReal.ofReal_mul hB0, mul_assoc]
            _ ≤ ENNReal.ofReal (bareHeatKernel q0 ε (η - ξ) * B ξ) * ‖c k ξ‖ₑ := by
                gcongr
            _ = κ (η - ξ) * G ξ := by
                rw [hκdef, hGdef, ENNReal.ofReal_mul hK0, mul_assoc]
  have hsq : ∀ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2
        ≤ (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := by
    intro η
    rw [mixedCoeffUncurry_apply, ← mul_pow]
    exact pow_le_pow_left' (hpt η) 2
  calc (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
      ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d), (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := lintegral_mono hsq
    _ ≤ (∫⁻ w : EuclideanSpace ℝ (Fin d), κ w) ^ 2
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2 :=
        lintegral_conv_sq_le hκmeas hGmeas hMne
    _ ≤ ENNReal.ofReal (CJlow d q0) ^ 2
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), G ξ ^ 2 := by gcongr
    _ = ENNReal.ofReal (CJlow d q0) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun ξ => ?_
        rw [hGdef, mixedCoeffUncurry_apply, mul_pow]

/-! ## The two headline theorems — the `J^♭_ε` half -/

/-- **The single-multi-index bare-weight `J^♭_ε` bound**: `lintegral_sobolev_Jeps_le` summed over
the lattice and carried through the `ℝ≥0∞`-to-`ℝ` passage.

Regime: `0 ≤ q_0`, `0 < ε ≤ 1`, every `t`.

faithfulness: exact — the single-`α` form of `rem:P15a-vbeta-Jeps`. -/
theorem sobolevNormQ_Jeps_le {q0 : ℝ} (hq0 : 0 ≤ q0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (c : MixedCoeffField d d) (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c) ≠ ⊤) :
    sobolevNormQ q0 (mixedCoeffUncurry (Jeps ε c))
      ≤ CJlow d q0 * sobolevNormQ q0 (mixedCoeffUncurry c) := by
  have hkey : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (Jeps ε c))
      ≤ ENNReal.ofReal (CJlow d q0) ^ 2
        * weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c) := by
    rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => lintegral_sobolev_Jeps_le hq0 hε0 hε1 c hc k
  have hne : ENNReal.ofReal (CJlow d q0) ^ 2
      * weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  rw [sobolevNormQ_def, sobolevNormQ_def]
  calc Real.sqrt (weightedCoeffSq (sobolevWeight q0)
          (mixedCoeffUncurry (Jeps ε c))).toReal
      ≤ Real.sqrt (ENNReal.ofReal (CJlow d q0) ^ 2
          * weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c)).toReal :=
        Real.sqrt_le_sqrt (ENNReal.toReal_mono hne hkey)
    _ = CJlow d q0
          * Real.sqrt (weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (CJlow_nonneg d hq0),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (CJlow_nonneg d hq0)]

/-- **`rem:P15a-vbeta-Jeps`, the `J^♭_ε` half**:

    ‖J^♭_ε h‖_{X_low} ≤ C_Jlow · ‖h‖_{X_low} ,

uniformly in `ε ∈ (0, ε₁]` with `ε₁ ≤ 1`, and at **every** `t`.

⚠ **Disclosed deviation from the blueprint's displayed signature.** Item 22 writes the constant as
`CJ d P eps1`; that is the Gevrey constant `2^{(σ+1)/2}·max 1 Γ_*^{(0)}(σ+1, λ(0), s)` and is the
wrong object at the bare weight (see the module docstring). The landed constant is `CJlow d q0`,
GATE-D(a)'s "states the `X_low` version directly". `eps1` is retained to keep the blueprint's shape
and is used solely through `eps ≤ eps1 ≤ 1`.

faithfulness: exact — the source cites this as already available at order `q_0`; the landed
`lem:P15-reg-bounded` is stated at the Gevrey weight only, so this item supplies what the citation
assumes. -/
theorem xlowNorm_Jeps_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {eps1 eps : ℝ} (heps : 0 < eps) (heps_le : eps ≤ eps1) (heps1 : eps1 ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α, ∀ k : LatticeVec d, AEStronglyMeasurable (b α k) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (b α)) ≠ ⊤) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (Jeps eps (b α)))
      ≤ CJlow d q0 * xlowNorm P q0 (fun α => mixedCoeffUncurry (b α)) := by
  have heps_one : eps ≤ 1 := le_trans heps_le heps1
  have hq0' : (0 : ℝ) ≤ q0 := hq0.pos.le
  simp only [xlowNorm_def]
  have hstep := Finset.sum_le_sum fun α (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) =>
    sobolevNormQ_Jeps_le hq0' heps heps_one (b α) (hmeas α) (hfin α hα)
  rwa [← Finset.mul_sum] at hstep

/-! ## The `S_ε` half, at constant `1` -/

/-- **The single-multi-index bare-weight `S_ε` bound, at constant `1`.**

`gevreyNormB_Seps_le`'s route at the bare weight: `S_ε` is a pointwise multiplier of modulus `≤ 1`
on the coefficient carrier (`sepsSymbol_le_one`), so `weightedCoeffSq_mono_field` gives a genuine
contraction. No hypothesis on `ε`, on `q_0` or on `t`.

faithfulness: exact — the single-`α` form of `rem:P15a-vbeta-Jeps`'s `S_ε` half. -/
theorem sobolevNormQ_Seps_le (q0 ε : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry c) ≠ ⊤) :
    sobolevNormQ q0 (mixedCoeffUncurry (Seps ε c)) ≤ sobolevNormQ q0 (mixedCoeffUncurry c) := by
  rw [sobolevNormQ_def, sobolevNormQ_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun η => ?_))
  have hpt : ‖Seps ε c k η‖ = sepsSymbol ε k η * ‖c k η‖ := by
    rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε k η)]
  simp only [mixedCoeffUncurry_apply]
  rw [hpt]
  nlinarith [sepsSymbol_le_one ε k η, sepsSymbol_nonneg ε k η, norm_nonneg (c k η)]

/-- **`rem:P15a-vbeta-Jeps`, the `S_ε` half**:

    ‖S_ε h‖_{X_low} ≤ ‖h‖_{X_low} ,

at constant `1`, with no hypothesis on `ε`, on `q_0` or on `t` — the Gaussian symbol is a pointwise
multiplier of modulus `≤ 1` and nothing in the proof inspects a Gevrey radius. `C_Jlow ≥ 1` only
widens it, so both halves may be quoted at one constant.

faithfulness: exact — the `S_ε` half of `rem:P15a-vbeta-Jeps` at order `q_0`. -/
theorem xlowNorm_Seps_le (P : LDParameters d) (q0 eps : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (b α)) ≠ ⊤) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (Seps eps (b α)))
      ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (b α)) := by
  simp only [xlowNorm_def]
  exact Finset.sum_le_sum fun α hα => sobolevNormQ_Seps_le q0 eps (b α) (hfin α hα)

end

end Limit

end LandauDamping
