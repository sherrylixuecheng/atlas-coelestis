import LandauDamping.Limit.Smoothing.Term
import LandauDamping.Limit.CauchyRepair.UniqData

/-!
# P18 Layer B, part 2 — `A3`'s `S_ε` half at arbitrary velocity-moment budget

The `Finset.Iic` sums over `Limit/Smoothing/Term.lean`'s named summands:

* `sobolevNormQ_sepsMoment_le` — the honest per-index Leibniz price, **`ε`-free**;
* `sobolevNormQ_sepsMoment_le_gain_one` — the same at one Sobolev order gained, where the `γ = 0`
  summand forces the factor `C_1(ε) = O(1/ε)` and every other summand stays free;
* `xlowNorm_sepsMoment_le` — **`A3`'s `S_ε` half at arbitrary budget, `ε`-free**, the estimate
  whose `Xast` analogue is the blocked `MATH-P16-smoothing-xast`.

## `GATE G-C` was answered `N = 1`

The blueprint states the order-gain form at general `N`, with a case split on `N ≤ |γ|`. The
resolution taken is branch (b): **`N = 1` only** (`…_le_gain_one`), which is all Layer C needs and
which removes the case split entirely, because `|γ| ≥ 1` for every `γ ≠ 0`. The general-`N`
statement is deliberately unbuilt and registered as `MATH-P18-sepsMoment-gain-N` in
`_formalization/deferrals.yaml` — **not** left as a `sorry`.

## ⚠ Truncated `ℕ` subtraction, and the reindexing that does **not** close

`α - γ` is truncated on `Fin d → ℕ`. Inside `Finset.Iic α` the order is pointwise, so `α - γ` is
the honest difference, and every finiteness hypothesis here is quantified over `γ ∈ Finset.Iic α`
for exactly that reason — never over all `γ`.

`xlowNorm_sepsMoment_le` carries a **cardinality factor** `N_m = #{α : |α| ≤ ⌊m⌋}` that the
blueprint's displayed statement does not, and this is not slack that better bookkeeping removes:
the clean form `≤ Γ_{⌊m⌋}·‖b‖_{X_low}` is **false**, not merely unproven. Reindexing `α' := α − γ`
turns the double sum into `Σ_{α'} ‖b_{α'}‖·[Σ_{γ : |α'|+|γ| ≤ ⌊m⌋} C(α'+γ,γ)Σ^{(|γ|)}]`; at
`α' = 0` the inner bracket is `Σ_{|γ| ≤ ⌊m⌋} Σ^{(|γ|)}`, which at `d = ⌊m⌋ = 2` equals
`1 + 2Σ^{(1)} + 3Σ^{(2)}` against `Γ_2 = 1 + 2Σ^{(1)} + Σ^{(2)}` — strictly larger whenever
`Σ^{(2)} > 0`, because the three multi-indices of degree 2 in two variables all carry coefficient
`C(γ,γ) = 1` while `Γ_2`'s maximizing bracket sees only one of them. The blueprint's own
pre-approved fallback is therefore taken (risk **P18-R1**); it costs one cardinality factor, which
propagates into `Limit.smoothingConst` and into every Layer D constant, and it is honest.

## Interval and regime

Every `d`, every real order `q`, every `ε > 0`, every multi-index `α` (with `|α| ≤ ⌊P.m⌋` only
where a `Γ_{⌊m⌋}` collapse is performed), every coefficient family with the stated measurability
and finiteness. No `t`, no field.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` (tex :225), `S_ε` half,
transported to the coefficient carrier; `lem:P08-vSeps-norm`
(`Gevrey/Nonlinear/VelocityNorm.lean`) is the same mathematics on the `ℓ²_kL²_η` carrier and is the
proof these scripts are read off. See `Limit/Smoothing/GaussianGain.lean` for the provenance note
on the nonexistent label `eq:P00-Seps-bd`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Item 6 — the honest per-index Leibniz price, `ε`-free -/

/-- **`lem:P00-Smap`'s `S_ε` half at one velocity-moment index, on the coefficient carrier:**

    ‖(S_ε b)_α‖_{H^{q}} ≤ Σ_{γ ≤ α} C(α,γ)·Σ^{(|γ|)}·‖b_{α−γ}‖_{H^{q}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_finsetSum_le` over the `Finset.Iic`
index, then `sobolevNormQ_sepsMomentTerm_le` termwise.

**The constant is `ε`-free**, term by term: `Σ^{(|γ|)}` does not see `ε`, and `0 < ε` is spent only
inside `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`. That `ε`-independence is the
content of this item.

⚠ **Two divergences from the blueprint's displayed signature, disclosed.**
(1) `hmeas` is added. It is not optional: both the `≠ ⊤` conjunct and
`Limit.sobolevNormQ_finsetSum_le` need a.e.-strong measurability of each summand, `∫⁻` being only
subadditive for measurable integrands. It is the same hypothesis, in the same `coeffMeasure`
shape, that `sobolevNormQ_finsetSum_le` itself carries.
(2) The blueprint's `(P : LDParameters d)` and `hα : |α| ≤ ⌊P.m⌋` are **dropped** — no `Γ_{⌊m⌋}`
collapse happens here, so the estimate holds at every multi-index. That makes the statement
strictly stronger, not weaker.

⚠ **Truncated `ℕ` subtraction.** `hfin` is quantified over `γ ∈ Finset.Iic α`, never over all `γ`.

Regime: every `ε > 0`, every real `q`, every `α`, every `d`.

Faithfulness: `lem:P00-Smap`'s `S_ε` bound at one moment index, on the coefficient carrier. -/
theorem sobolevNormQ_sepsMoment_le {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ γ ∈ Finset.Iic α, weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (b (α - γ))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment ε b α)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMoment ε b α))
          ≤ ∑ γ ∈ Finset.Iic α, ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
              * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) := by
  classical
  have hterm : ∀ γ ∈ Finset.Iic α,
      weightedCoeffSq (sobolevWeight q)
          (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ)))) ≠ ⊤
        ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
          ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) :=
    fun γ hγ => sobolevNormQ_sepsMomentTerm_le hε q α γ (b (α - γ)) (hfin γ hγ)
  have hmt : ∀ γ ∈ Finset.Iic α,
      AEStronglyMeasurable (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
        (coeffMeasure d d) :=
    fun γ _ => aestronglyMeasurable_sepsMomentTerm ε α γ (b (α - γ)) (hmeas (α - γ))
  rw [sepsMoment_eq_finsetSum_term ε b α]
  refine ⟨weightedCoeffSq_coeffFinsetSum_ne_top q
    (fun γ => sepsMomentTerm ε α γ (b (α - γ))) (Finset.Iic α) hmt
    (fun γ hγ => (hterm γ hγ).1), ?_⟩
  refine le_trans (sobolevNormQ_finsetSum_le q (Finset.Iic α)
    (fun γ => sepsMomentTerm ε α γ (b (α - γ))) hmt (fun γ hγ => (hterm γ hγ).1)) ?_
  exact Finset.sum_le_sum fun γ hγ => (hterm γ hγ).2

/-- **Item 6 with the constants collapsed into `Γ_{⌊m⌋}`:**

    ‖(S_ε b)_α‖_{H^{q}} ≤ Γ_{⌊m⌋}·Σ_{γ ≤ α} ‖b_{α−γ}‖_{H^{q}} ,   |α| ≤ ⌊m⌋ ,

still `ε`-free. `multiChoose_mul_SigmaConst_le_GammaConst` termwise. This is the shape Layer C's
lower-moment remainder consumes, where no order has to be bought back. -/
theorem sobolevNormQ_sepsMoment_le_gamma (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) {α : Fin d → ℕ} (hα : (∑ j, α j) ≤ Nat.floor P.m)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ γ ∈ Finset.Iic α, weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (b (α - γ))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment ε b α)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMoment ε b α))
          ≤ Nonlinear.GammaConst d (Nat.floor P.m)
              * ∑ γ ∈ Finset.Iic α, sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) := by
  classical
  have hb := sobolevNormQ_sepsMoment_le hε q b α hmeas hfin
  refine ⟨hb.1, le_trans hb.2 ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun γ hγ => ?_
  exact mul_le_mul_of_nonneg_right (multiChoose_mul_SigmaConst_le_GammaConst hα hγ)
    (sobolevNormQ_nonneg _ _)

/-! ## The `Finset.Iic` data sum against `X_low` -/

/-- **A `Finset.Iic` sum of data norms costs one cardinality factor.**

    Σ_{γ ≤ α} ‖b_{α−γ}‖_{H^{q}} ≤ N_m·‖b‖_{X_low(q)} ,   |α| ≤ ⌊m⌋ ,

because `γ ≤ α` forces `|α − γ| ≤ |α| ≤ ⌊m⌋` (`Nonlinear.mem_multiIndexLeDeg_sub`), so each
summand is one term of the `X_low` sum, and `Finset.Iic α ⊆ multiIndexLeDeg d ⌊m⌋` bounds the number
of summands by `N_m = Nonlinear.Nm d ⌊m⌋`.

This is where the cardinality factor of the module docstring enters, and it is the honest price of
the reindexing that does not close. -/
theorem sum_Iic_sobolevNormQ_le (P : LDParameters d) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    (∑ γ ∈ Finset.Iic α, sobolevNormQ q (mixedCoeffUncurry (b (α - γ))))
      ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
          * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
  classical
  have hX0 : (0 : ℝ) ≤ xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) :=
    xlowNorm_nonneg P q _
  have hsub : ∀ γ : Fin d → ℕ, α - γ ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    fun γ => Nonlinear.mem_multiIndexLeDeg_sub γ hα
  have hterm : ∀ γ ∈ Finset.Iic α,
      sobolevNormQ q (mixedCoeffUncurry (b (α - γ)))
        ≤ xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
    intro γ _
    rw [xlowNorm_def]
    exact Finset.single_le_sum
      (f := fun β => sobolevNormQ q (mixedCoeffUncurry (b β)))
      (fun β _ => sobolevNormQ_nonneg _ _) (hsub γ)
  have hcard : (Finset.Iic α).card ≤ Nonlinear.Nm d (Nat.floor P.m) := by
    refine Finset.card_le_card fun γ hγ => ?_
    have hle : ∀ j, γ j ≤ α j := MultiIndex.mem_Iic_pi.mp hγ
    exact mem_multiIndexLeDeg.mpr
      (le_trans (Finset.sum_le_sum fun j _ => hle j) (mem_multiIndexLeDeg.mp hα))
  calc (∑ γ ∈ Finset.Iic α, sobolevNormQ q (mixedCoeffUncurry (b (α - γ))))
      ≤ ∑ _γ ∈ Finset.Iic α, xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Iic α).card : ℝ) * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
          * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hX0

/-! ## Item 7 — the order-gain form, at `N = 1` (`GATE G-C` branch (b)) -/

/-- **`lem:P00-Smap`'s `S_ε` half in order-gain form at `N = 1`:**

    ‖(S_ε b)_α‖_{H^{q}} ≤ (C_1(ε) + Γ_{⌊m⌋})·Σ_{γ ≤ α} ‖b_{α−γ}‖_{H^{q−1}} ,

with finiteness of the left-hand side. **This is the estimate that buys back the order the
streaming bracket `𝒟ₜ` spends**, and without it there is no Picard iteration on this carrier at
all (§4.4(iv) of the endgame strategy document).

## Route — a termwise case split, not a split of the sum

At `γ = 0` the summand is `S_ε (b α)` (`sepsMomentTerm_zero`) and Layer A's
`sobolevNormQ_Seps_le_gain` at `N = 1` gains the order at cost `C_1(ε) = (1/(2ε²))^{1/2}e^{-1/2}`.
At `γ ≠ 0` we have `|γ| ≥ 1`, so `sobolevNormQ_sepsMomentTerm_le_gain` gains `|γ|` orders
**`ε`-free** and `Limit.sobolevNormQ_mono_exponent` spends the surplus `q − |γ| ≤ q − 1` down to
`q − 1`; the constants collapse by `multiChoose_mul_SigmaConst_le_GammaConst`.

Adding `C_1(ε) ≥ 0` to the `γ ≠ 0` branch and `Γ_{⌊m⌋} ≥ 0` to the `γ = 0` branch makes one
constant serve both, at the price recorded in the faithfulness note.

## `GATE G-C`

Branch (b): `N = 1` only. `|γ| ≥ 1` for every `γ ≠ 0` removes the `N ≤ |γ|` case split the
general-`N` form needs. The general-`N` statement is a registered deferral
(`MATH-P18-sepsMoment-gain-N`), not a `sorry`.

⚠ `hmeas` is added for the reason recorded on `sobolevNormQ_sepsMoment_le`.

Regime: every `ε > 0`, every real `q`, every `α` with `|α| ≤ ⌊P.m⌋`, every `d`.

Faithfulness: weaker: the constant is the sum of the two branches' constants rather than a single
closed form, because the `γ = 0` term of the Leibniz expansion is the only one for which the
Gaussian itself must pay for the gained order, at cost `O(ε^{-N})`, while every `γ ≠ 0` term gains
at least one order ε-free. -/
theorem sobolevNormQ_sepsMoment_le_gain_one (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) {α : Fin d → ℕ} (hα : (∑ j, α j) ≤ Nat.floor P.m)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ γ ∈ Finset.Iic α, weightedCoeffSq (sobolevWeight (q - 1))
      (mixedCoeffUncurry (b (α - γ))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment ε b α)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMoment ε b α))
          ≤ (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
              * ∑ γ ∈ Finset.Iic α, sobolevNormQ (q - 1) (mixedCoeffUncurry (b (α - γ))) := by
  classical
  have hg0 : (0 : ℝ) ≤ sepsGainConst 1 ε := sepsGainConst_nonneg 1 ε
  have hG0 : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  -- every summand is bounded by the single constant `C_1(ε) + Γ` times `‖b_{α−γ}‖_{H^{q−1}}`
  have hterm : ∀ γ ∈ Finset.Iic α,
      weightedCoeffSq (sobolevWeight q)
          (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ)))) ≠ ⊤
        ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
          ≤ (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
              * sobolevNormQ (q - 1) (mixedCoeffUncurry (b (α - γ))) := by
    intro γ hγ
    have hn0 : (0 : ℝ) ≤ sobolevNormQ (q - 1) (mixedCoeffUncurry (b (α - γ))) :=
      sobolevNormQ_nonneg _ _
    by_cases hγ0 : γ = 0
    · -- the Gaussian branch: the summand is `S_ε (b α)`, priced at `C_1(ε)`
      subst hγ0
      have hsub : α - (0 : Fin d → ℕ) = α := by funext j; simp
      have hq1 : q - ((1 : ℕ) : ℝ) = q - 1 := by norm_num
      have hfin0 : weightedCoeffSq (sobolevWeight (q - ((1 : ℕ) : ℝ)))
          (mixedCoeffUncurry (b α)) ≠ ⊤ := by
        rw [hq1]
        have h := hfin 0 hγ
        rwa [hsub] at h
      have hA := sobolevNormQ_Seps_le_gain 1 hε q (b α) hfin0
      rw [hq1] at hA
      have hnb : (0 : ℝ) ≤ sobolevNormQ (q - 1) (mixedCoeffUncurry (b α)) :=
        sobolevNormQ_nonneg _ _
      rw [sepsMomentTerm_zero, hsub]
      refine ⟨hA.1, le_trans hA.2 ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith) hnb
    · -- the `ε`-free branch: `|γ| ≥ 1`, so the bracket gain pays for the order
      have hone : 1 ≤ ∑ j, γ j := by
        rcases Nat.eq_zero_or_pos (∑ j, γ j) with h | h
        · exact absurd (funext fun j =>
            (Finset.sum_eq_zero_iff (f := γ) (s := Finset.univ)).mp h j (Finset.mem_univ j)) hγ0
        · exact h
      have hone' : (1 : ℝ) ≤ ((∑ j, γ j : ℕ) : ℝ) := by exact_mod_cast hone
      have hexp : q - ((∑ j, γ j : ℕ) : ℝ) ≤ q - 1 := by linarith
      have hfing : weightedCoeffSq (sobolevWeight (q - ((∑ j, γ j : ℕ) : ℝ)))
          (mixedCoeffUncurry (b (α - γ))) ≠ ⊤ :=
        weightedCoeffSq_ne_top_of_exponent_le hexp _ (hfin γ hγ)
      have hB := sobolevNormQ_sepsMomentTerm_le_gain hε q α γ (b (α - γ)) hfing
      have hmono : sobolevNormQ (q - ((∑ j, γ j : ℕ) : ℝ)) (mixedCoeffUncurry (b (α - γ)))
          ≤ sobolevNormQ (q - 1) (mixedCoeffUncurry (b (α - γ))) :=
        sobolevNormQ_mono_exponent hexp _ (hfin γ hγ)
      have hCle : ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j)
          ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
        multiChoose_mul_SigmaConst_le_GammaConst hα hγ
      have hC0 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * GaussianSymbol.SigmaConst d (∑ j, γ j) :=
        mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
      refine ⟨hB.1, le_trans hB.2 ?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left hmono hC0) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hn0
  have hmt : ∀ γ ∈ Finset.Iic α,
      AEStronglyMeasurable (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
        (coeffMeasure d d) :=
    fun γ _ => aestronglyMeasurable_sepsMomentTerm ε α γ (b (α - γ)) (hmeas (α - γ))
  rw [sepsMoment_eq_finsetSum_term ε b α]
  refine ⟨weightedCoeffSq_coeffFinsetSum_ne_top q
    (fun γ => sepsMomentTerm ε α γ (b (α - γ))) (Finset.Iic α) hmt
    (fun γ hγ => (hterm γ hγ).1), ?_⟩
  refine le_trans (sobolevNormQ_finsetSum_le q (Finset.Iic α)
    (fun γ => sepsMomentTerm ε α γ (b (α - γ))) hmt (fun γ hγ => (hterm γ hγ).1)) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun γ hγ => (hterm γ hγ).2

/-! ## Item 8 — `A3`'s `S_ε` half at arbitrary velocity-moment budget, `ε`-free -/

/-- **`A3`'s `S_ε` half on the coefficient carrier, at arbitrary velocity-moment budget:**

    ‖S_ε b‖_{X_low(q)} ≤ N_m·Γ_{⌊m⌋}·‖b‖_{X_low(q)} .

**This is the estimate whose `Xast` analogue is `MATH-P16-smoothing-xast`**, priced there at
900–1,400 lines across two repositories and needing a mixed-transform convolution theorem present
in neither repository nor in Mathlib. Here it is `Finset.sum_le_sum` against
`sobolevNormQ_sepsMoment_le`, plus one `Finset.single_le_sum`.

**Its constant depends on `(d, ⌊P.m⌋)` and on nothing else — not on `ε`, not on `t`, not on `q`.**
The `ε`-independence is the content of this item, and it is the half of `A3` that this carrier
gives away for free. The `𝒟ₜ S_ε` half is **not** `ε`-free (`Limit.smoothing_bound_xlow`); any
wording that says "`A3` holds with an `ε`-free constant on this carrier" without the `𝒟ₜ`
qualification is false.

⚠ **Divergence from the blueprint's displayed constant, disclosed** — the blueprint's own
pre-approved fallback (risk **P18-R1**). The factor `N_m = Nonlinear.Nm d ⌊P.m⌋` is present because
the clean form `≤ Γ_{⌊m⌋}·‖b‖_{X_low}` is **false**, not merely unproven: see the module docstring
for the `d = ⌊m⌋ = 2` counterexample.

⚠ `hmeas` is added for the reason recorded on `sobolevNormQ_sepsMoment_le`.

Regime: every `ε > 0`, every real `q`, every `d`, every family with order-`q` finiteness on
`multiIndexLeDeg d ⌊P.m⌋`.

Faithfulness: weaker: the constant carries the multi-index count `N_m = #{α : |α| ≤ ⌊P.m⌋}` in
addition to the source's `Γ_{⌊m⌋}`, because the blueprint's reindexing collapse
`Σ_{α}Σ_{γ≤α} → Γ·Σ_{α}` is false for `d ≥ 2` and `⌊m⌋ ≥ 2`; and the norm is the coefficient
carrier's `X_low` rather than the source's Gevrey-weighted `X_*`. -/
theorem xlowNorm_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α)) ≠ ⊤) :
    xlowNorm P q (fun α => mixedCoeffUncurry (sepsMoment ε b α))
      ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
  classical
  have hX0 : (0 : ℝ) ≤ xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
    xlowNorm_nonneg P q _
  have hstep : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry (sepsMoment ε b α))
        ≤ Nonlinear.GammaConst d (Nat.floor P.m)
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
    intro α hα
    have hαsum : (∑ j, α j) ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
    have hsubmem : ∀ γ : Fin d → ℕ, α - γ ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      fun γ => Nonlinear.mem_multiIndexLeDeg_sub γ hα
    have hb := sobolevNormQ_sepsMoment_le hε q b α hmeas (fun γ _ => hfin _ (hsubmem γ))
    refine le_trans hb.2 ?_
    -- each data factor is one term of the `X_low` sum
    have hle : ∀ γ ∈ Finset.Iic α,
        ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * sobolevNormQ q (mixedCoeffUncurry (b (α - γ)))
          ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
      intro γ _
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _))
      rw [xlowNorm_def]
      exact Finset.single_le_sum
        (f := fun β => sobolevNormQ q (mixedCoeffUncurry (b β)))
        (fun β _ => sobolevNormQ_nonneg _ _) (hsubmem γ)
    calc ∑ γ ∈ Finset.Iic α, ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * sobolevNormQ q (mixedCoeffUncurry (b (α - γ)))
        ≤ ∑ γ ∈ Finset.Iic α, ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := Finset.sum_le_sum hle
      _ = (∑ γ ∈ Finset.Iic α, ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j))
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by rw [Finset.sum_mul]
      _ ≤ Nonlinear.GammaConst d (Nat.floor P.m)
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) :=
          mul_le_mul_of_nonneg_right
            (Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst α hαsum) hX0
  rw [xlowNorm_def]
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q (mixedCoeffUncurry (sepsMoment ε b α))
      ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m), Nonlinear.GammaConst d (Nat.floor P.m)
          * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := Finset.sum_le_sum hstep
    _ = ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
          * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nonlinear.Nm]
        ring

end

end Limit

end LandauDamping
