import LandauDamping.Limit.CauchyRepair.RegSymbol
import LandauDamping.Limit.CauchyRepair.Regularizer
import AnalysisBase.Analysis.PolyExpSharp

/-!
# P18 Layer A — the Gaussian order gain

`A3`'s `S_ε` half needs more than "the Gaussian is a contraction". On the coefficient carrier the
streaming bracket `𝒟ₜ` costs one Sobolev order (`Limit.sobolevNormQ_dtMoment_le`), and *nothing*
else in the moment Leibniz expansion of `S_ε` buys that order back at `γ = 0`, where the symbol is
`σ_ε` itself and no derivative has been taken. So the `γ = 0` term has to be priced by the
Gaussian's own decay,

    σ_ε(k,η) = e^{-ε²⟨k,η⟩²} ≤ C_N(ε)·⟨k,η⟩^{-N} ,   C_N(ε) = (N/(2ε²))^{N/2}e^{-N/2} = O(ε^{-N}) ,

which is this layer. The constant is the **sharp** one: `Analysis.rpow_mul_exp_neg_le` gives
`u^p e^{-cu} ≤ (p/c)^p e^{-p}` with equality at `u = p/c`, and at `p := N/2`, `c := ε²`,
`u := ⟨k,η⟩²` that is exactly the display above. No slack is available and none is taken.

**Where the `ε`-dependence of `A3` lives.** `Limit.sobolevNormQ_sepsDerivSymbol_mul_le` already
gains `|γ|` orders with an `ε`-**free** constant `Σ^{(|γ|)}`, so every `γ ≠ 0` term of the Leibniz
expansion is free. This layer is the *only* place a factor `ε^{-N}` enters the packet, and
`Limit.sepsGainConst` is the only `ε`-dependent constant P18 introduces. That is the honest
localization of `rem:P08-eps-dep` on this carrier.

## The `N = 0` consistency check is a theorem, not an inspection

`sepsGainConst 0 ε = 1` and `q - 0 = q`, so item 5 at `N = 0` must *be* the landed contraction
`Limit.sobolevNormQ_Seps_le`. `sobolevNormQ_Seps_le_of_gain` re-derives that landed statement from
the order-gain form, which is a check a wrong constant cannot pass — `AGENTS.md`'s "a check built
from the same assumption as the change cannot falsify it".

## Interval and regime

Every `d`, every real order `q`, every `ε > 0` (items 2–5; item 1 needs no sign condition), every
`N : ℕ`, every lattice mode and velocity frequency. No `t`, no field, no profile.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` (tex :225) — the `S_ε`
half. ⚠ **`eq:P00-Seps-bd`, cited by `RegularizedProfileGWP.lean:163` and by this packet's
blueprint, exists in no file of `IntakeTex/`** (`AGENTS.md`'s fourth measured provenance defect,
re-verified here by grep over all of `IntakeTex/`). The label these declarations carry is
`lem:P00-Smap`, and the bound proved here is the *sharp* form of the domination step inside its
proof (`|p_{α−β}(ε,η)| m_ε(k,η) ≤ C_{ε,α}`, "the Gaussian dominates the polynomial"), not the
lemma's displayed `X_*` conclusion. Recorded as a divergence on the module page.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Item 1 — the sharp order-gain constant -/

/-- **The sharp `N`-th order Gaussian gain constant** `C_N(ε) = (N/(2ε²))^{N/2}·e^{-N/2}`.

This is the exact maximum of `u ↦ u^{N/2}e^{-ε²u}` on `[0,∞)`
(`Analysis.rpow_mul_exp_neg_le`, attained at `u = N/(2ε²)`), so `sepsSymbol_le_gain` carries no
slack. It is `O(ε^{-N})` as `ε ↓ 0` and equals `1` at `N = 0`.

Regime: every `N`, every real `ε` — no sign condition, because `ε` enters only through `ε²`; at
`ε = 0` and `N > 0` the base is the junk value `0`, which is harmless since every consumer carries
`0 < ε`. -/
def sepsGainConst (N : ℕ) (ε : ℝ) : ℝ :=
  ((N : ℝ) / (2 * ε ^ 2)) ^ ((N : ℝ) / 2) * Real.exp (-((N : ℝ) / 2))

theorem sepsGainConst_nonneg (N : ℕ) (ε : ℝ) : 0 ≤ sepsGainConst N ε := by
  have hb : (0 : ℝ) ≤ (N : ℝ) / (2 * ε ^ 2) := by positivity
  rw [sepsGainConst]
  exact mul_nonneg (Real.rpow_nonneg hb _) (Real.exp_pos _).le

/-- **`C_0(ε) = 1`.** `x^0 = 1` for every `Real.rpow` base and `e^0 = 1`.

**Load-bearing.** It is what makes `sobolevNormQ_Seps_le_gain` agree at `N = 0` with the landed
contraction `sobolevNormQ_Seps_le` (constant `1`); see `sobolevNormQ_Seps_le_of_gain`. A mismatch
here would mean one of the two constants is wrong. -/
@[simp]
theorem sepsGainConst_zero (ε : ℝ) : sepsGainConst 0 ε = 1 := by
  rw [sepsGainConst]
  norm_num

/-! ## Item 2 — the pointwise order gain -/

/-- **The Gaussian symbol gains `N` velocity-frequency orders, at the sharp cost `C_N(ε)`:**

    σ_ε(k,η) = e^{-ε²⟨k,η⟩²} ≤ C_N(ε)·⟨k,η⟩^{-N} .

Route: `Analysis.rpow_mul_exp_neg_le` at `p := N/2`, `c := ε²`, `u := ⟨k,η⟩²` reads
`⟨k,η⟩^N·σ_ε(k,η) ≤ (N/(2ε²))^{N/2}e^{-N/2} = C_N(ε)`, after `(⟨k,η⟩²)^{N/2} = ⟨k,η⟩^N`; divide by
`⟨k,η⟩^N > 0`.

Regime: every `ε > 0` (`0 < ε²` is where the sign is spent), every `N`, every `(k, η)`, every `d`.

Faithfulness: the sharp form of the domination step inside `lem:P00-Smap`'s proof, on the
coefficient carrier — see the module docstring's provenance note. -/
theorem sepsSymbol_le_gain (N : ℕ) {ε : ℝ} (hε : 0 < ε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sepsSymbol ε k η ≤ sepsGainConst N ε * mixedBracket k η ^ (-(N : ℝ)) := by
  have hB : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hBN : (0 : ℝ) < mixedBracket k η ^ (N : ℝ) := Real.rpow_pos_of_pos hB _
  -- `(⟨k,η⟩²)^{N/2} = ⟨k,η⟩^N`: the whole reason `p := N/2` is the right exponent
  have hpow : (mixedBracket k η ^ 2) ^ ((N : ℝ) / 2) = mixedBracket k η ^ (N : ℝ) := by
    rw [← Real.rpow_natCast (mixedBracket k η) 2, ← Real.rpow_mul hB.le]
    congr 1
    push_cast
    ring
  have harg : (N : ℝ) / 2 / ε ^ 2 = (N : ℝ) / (2 * ε ^ 2) := by ring
  have hsharp := Analysis.rpow_mul_exp_neg_le (p := (N : ℝ) / 2) (c := ε ^ 2)
    (u := mixedBracket k η ^ 2) (by positivity) (pow_pos hε 2) (sq_nonneg _)
  rw [hpow, harg] at hsharp
  rw [sepsGainConst, Real.rpow_neg hB.le, ← div_eq_mul_inv, le_div_iff₀ hBN]
  calc sepsSymbol ε k η * mixedBracket k η ^ (N : ℝ)
      = mixedBracket k η ^ (N : ℝ) * Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2)) := by
        rw [sepsSymbol_def, neg_mul]
        ring
    _ ≤ ((N : ℝ) / (2 * ε ^ 2)) ^ ((N : ℝ) / 2) * Real.exp (-((N : ℝ) / 2)) := hsharp

/-! ## Item 3 — the same bound in the shape `sobolevNormQ_symbol_mul_le` consumes -/

/-- **Item 2 as a multiplier domination.** `sobolevNormQ_symbol_mul_le`'s `hμ` slot wants a
`ℂ`-valued symbol with `‖μ(k,η)‖ ≤ C·⟨k,η⟩^{n}`; here `n = −N` and `μ = σ_ε` is real and
nonnegative, so the norm is the symbol itself.

Faithfulness: exact (helper). -/
theorem norm_seps_symbol_le_gain (N : ℕ) {ε : ℝ} (hε : 0 < ε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖((sepsSymbol ε k η : ℝ) : ℂ)‖ ≤ sepsGainConst N ε * mixedBracket k η ^ (-(N : ℝ)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sepsSymbol_nonneg ε k η)]
  exact sepsSymbol_le_gain N hε k η

/-! ## Item 5 — `S_ε` gains `N` Sobolev orders on the coefficient carrier -/

/-- **`lem:P00-Smap`'s `S_ε` half, in order-gain form, on the coefficient carrier:**

    ‖S_ε c‖_{H^{q}} ≤ C_N(ε)·‖c‖_{H^{q−N}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_symbol_mul_le` at the negative exponent
`n = −N` and `C = sepsGainConst N ε`, its domination slot discharged by
`norm_seps_symbol_le_gain`.

**This is A3's `S_ε` half at arbitrary order gain**, and it is the estimate whose `Xast` analogue
needs a mixed-transform convolution theorem (`MATH-P16-smoothing-xast`): here the free signed
exponent of `sobolevNormQ_symbol_mul_le` is all that is required.

The `≠ ⊤` conjunct is load-bearing, not decoration — `sobolevNormQ` is a `toReal`, so without it
every downstream triangle inequality is vacuous on the infinite branch.

Regime: every `ε > 0`, every `N`, every real `q`, every `d`, every field with the stated
finiteness at the *lower* order `q − N`.

Faithfulness: `lem:P00-Smap`'s `S_ε` bound, transported to the coefficient carrier and sharpened
to an order gain; see the module docstring. -/
theorem sobolevNormQ_Seps_le_gain (N : ℕ) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight (q - (N : ℝ))) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Seps ε c)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (Seps ε c))
          ≤ sepsGainConst N ε * sobolevNormQ (q - (N : ℝ)) (mixedCoeffUncurry c) := by
  have hshift : q + -(N : ℝ) = q - (N : ℝ) := by ring
  have hfun : Seps ε c
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ((sepsSymbol ε k η : ℝ) : ℂ) * c k η := by
    funext k η
    rw [Seps_apply]
  have hfin' : weightedCoeffSq (sobolevWeight (q + -(N : ℝ))) (mixedCoeffUncurry c) ≠ ⊤ := by
    rw [hshift]; exact hfin
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := -(N : ℝ)) (sepsGainConst_nonneg N ε)
    (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ))
    (fun k η => norm_seps_symbol_le_gain N hε k η) c hfin'
  rw [hshift] at h
  rw [hfun]
  exact h

/-! ## Item 4 — the finiteness half, named -/

/-- **The finiteness half of `sobolevNormQ_Seps_le_gain`, named on its own.**

Stated separately because every downstream triangle inequality and Cauchy–Schwarz on this carrier
is vacuous without it, and a consumer that only needs the `≠ ⊤` side should not have to carry the
inequality — the same reason `sobolevNormQ_symbol_mul_le` puts its `≠ ⊤` in conclusion position.

Faithfulness: exact (helper). -/
theorem weightedCoeffSq_Seps_gain_ne_top (N : ℕ) {ε : ℝ} (hε : 0 < ε) {q : ℝ}
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight (q - (N : ℝ))) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Seps ε c)) ≠ ⊤ :=
  (sobolevNormQ_Seps_le_gain N hε q c hfin).1

/-! ## The `N = 0` consistency check -/

/-- **The `N = 0` consistency check, as a theorem.**

At `N = 0` the order gain is no gain and `sepsGainConst 0 ε = 1`, so
`sobolevNormQ_Seps_le_gain` must reduce to the landed contraction
`Limit.sobolevNormQ_Seps_le` — *this* statement, at constant `1` and equal orders. It is proved
here **from the order-gain form**, not from the landed lemma, so the two constants are genuinely
compared: had `sepsGainConst` been off by any factor the reduction would fail.

`AGENTS.md`: "a check built from the same assumption as the change cannot falsify it". The only
gap between this and the landed statement is the hypothesis `0 < ε`, which the landed contraction
does not need (`σ_ε ≤ 1` holds for every `ε`) and which item 2 spends on `0 < ε²`.

Faithfulness: exact (consistency check; no source label). -/
theorem sobolevNormQ_Seps_le_of_gain {ε : ℝ} (hε : 0 < ε) (q : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    sobolevNormQ q (mixedCoeffUncurry (Seps ε c)) ≤ sobolevNormQ q (mixedCoeffUncurry c) := by
  have hz : q - ((0 : ℕ) : ℝ) = q := by norm_num
  have h := (sobolevNormQ_Seps_le_gain 0 hε q c (by rw [hz]; exact hfin)).2
  rwa [sepsGainConst_zero, one_mul, hz] at h

end

end Limit

end LandauDamping
