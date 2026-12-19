import LandauDamping.Limit.Smoothing.MomentSum

/-!
# P18 Layer C — `A3` on the coefficient carrier

`A3` is `ImportedRegularizedEstimates.smoothing_bound` (`RegularizedVP/Field.lean:225`):

    ‖S_ε h‖ + ‖𝒟ₜ S_ε h‖  ≤  C^S ‖h‖ ,   t ∈ [0,T] .

`MATH-P16-smoothing-xast` prices it on `Xast d M` at 900–1,400 lines across two repositories,
needing a mixed-transform convolution theorem present in neither repository nor in Mathlib, and
records both available routes as blocked. On the **coefficient carrier** the velocity moments are
explicit indices rather than a weight in the measure, the Leibniz expansion of `S_ε` across them is
the landed `Limit.sepsMoment`, and its per-summand Sobolev prices are landed with `ε`-**free**
constants. What remained was the `Finset.Iic` sum (Layer B) and one Gaussian sup bound (Layer A);
this module assembles them.

## Where the `ε` of `A3` lives, exactly

* `Limit.xlowNorm_sepsMoment_le` (Layer B) — the `S_ε` half. Its constant depends on
  `(d, ⌊P.m⌋)` and on **nothing else**: not on `ε`, not on `t`, not on `q`.
* `xlowNorm_dtMoment_sepsMoment_le` — the `𝒟ₜ S_ε` half. Its constant carries
  `Limit.sepsGainConst 1 ε = (1/(2ε²))^{1/2}e^{-1/2} = O(1/ε)`.

The single place the Gaussian pays is the `γ = 0` summand of the moment Leibniz expansion at the
one order the streaming bracket spends (`Limit.sobolevNormQ_dtMoment_le`). **Any wording that says
"`A3` holds with an `ε`-free constant on this carrier" without the `𝒟ₜ` qualification is false**;
this is `rem:P08-eps-dep` localized to one summand.

## The order collapse is the point

§4.4(iv) of `_formalization/endgame_strategy_2026-08-21.md` measured that every product and
streaming bound on this carrier consumes order `q₀+1` and produces `q₀`, so a Picard iteration does
not close in a single `xlowNorm`. Here the data hypotheses sit at order `q` and **only** at order
`q`: `sobolevNormQ_dtMoment_sepsMoment_le` feeds `Limit.sobolevNormQ_dtMoment_le` at `q+1` and
pays for that order with `Limit.sobolevNormQ_sepsMoment_le_gain_one` at `N = 1`, whose data lands
at `(q+1) − 1 = q`. That collapse is what Layer A buys, and it is what makes existence theory on
this carrier possible at all.

## `GATE G-A`

`DEC-GA-carrier`'s trigger is `Limit.xlowNorm_sepsMoment_le` landing, and its failure condition was
`Limit.sobolevNormQ_sepsMoment_le` exceeding ~200 lines. It is **55 lines including its
docstring**, and the whole packet came in at roughly the blueprint's estimate. The measurement of
§4.2 is confirmed.

## Interval and regime

Every `d`, every real order `q` — **no `q0Admissible` hypothesis is needed anywhere in this
module**, which is a finding: unlike every product estimate on this carrier, `A3` never spends
`d/2 < q₀`. Every real `t` (the constant `1 + |t|` is even in `t`; `0 ≤ t` is needed only by the
horizon corollary), every `ε > 0`, every family with the stated measurability and order-`q`
finiteness on `multiIndexLeDeg d ⌊P.m⌋`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` (tex :225) — both halves,
transported to the coefficient carrier. See `Limit/Smoothing/GaussianGain.lean` for the provenance
note on the nonexistent label `eq:P00-Seps-bd`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Item 9 — the bracket of a smoothed moment, at one index and one component -/

/-- **`lem:P00-Smap`'s `𝒟ₜ S_ε` half at one moment index and one component:**

    ‖(𝒟ₜ S_ε b)_α^j‖_{H^{q}}
      ≤ (1+|t|)(C_1(ε) + Γ_{⌊m⌋})·Σ_{γ ≤ α} ‖b_{α−γ}‖_{H^{q}}
        + α_j·Γ_{⌊m⌋}·Σ_{γ ≤ α−e_j} ‖b_{α−e_j−γ}‖_{H^{q}} .

`Limit.sobolevNormQ_dtMoment_le` at `c := sepsMoment ε b` gives the landed two-term price
`(1+|t|)‖(S_ε b)_α‖_{H^{q+1}} + α_j‖(S_ε b)_{α−e_j}‖_{H^{q}}`. The first summand is bounded by
`Limit.sobolevNormQ_sepsMoment_le_gain_one` at order `q+1` — **the only place in the packet where
the Gaussian pays**, and the reason the constant is `O(1/ε)`; the second by
`Limit.sobolevNormQ_sepsMoment_le_gamma`, with no order to buy back and hence `ε`-free.

**Both data hypotheses sit at order `q`.** The order-gain form consumes `(q+1) − 1 = q`, which is
why `hfin` is at `q` and not at `q+1`. That collapse is the packet's point.

`α - Pi.single j 1` is truncated `ℕ` subtraction; at `α j = 0` the second summand dies by its own
coefficient `(α j : ℝ) = 0` rather than by a case split, exactly as in the landed dep.

⚠ **Divergence from the blueprint's displayed conclusion, disclosed:** the `≠ ⊤` conjunct is
added. The blueprint displays the inequality alone; `sobolevNormQ` is a `toReal`, so Layer D needs
the finiteness of exactly this field to feed `Limit.weightedCoeffSq_shearDot_vector_ne_top`, and it
falls out of the same `Limit.sobolevNormQ_dtMoment_le` call. `hmeas` is added for the reason
recorded on `Limit.sobolevNormQ_sepsMoment_le`.

Regime: every `ε > 0`, every real `q` and `t`, every `α` with `|α| ≤ ⌊P.m⌋`, every `j`, every `d`.

Faithfulness: the honest two-term price, with the `ε`-dependence isolated in the first summand's
`sepsGainConst 1 ε`; on the coefficient carrier rather than the source's `X_*`. -/
theorem sobolevNormQ_dtMoment_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (q t : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    {α : Fin d → ℕ} (hα : (∑ j, α j) ≤ Nat.floor P.m) (j : Fin d)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ α' ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α')) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
        ≤ (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
            * (∑ γ ∈ Finset.Iic α, sobolevNormQ q (mixedCoeffUncurry (b (α - γ))))
          + (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
            * (∑ γ ∈ Finset.Iic (α - Pi.single j 1),
                sobolevNormQ q (mixedCoeffUncurry (b (α - Pi.single j 1 - γ)))) := by
  classical
  have hq1 : q + 1 - 1 = q := by ring
  have hαmem : α ∈ multiIndexLeDeg d (Nat.floor P.m) := mem_multiIndexLeDeg.mpr hα
  have hsubmem : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    Nonlinear.mem_multiIndexLeDeg_sub _ hαmem
  have hαsub : (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i) ≤ Nat.floor P.m :=
    mem_multiIndexLeDeg.mp hsubmem
  -- the order-gain form at `q+1`, whose data lands at `(q+1) − 1 = q`
  have hA := sobolevNormQ_sepsMoment_le_gain_one P hε (q + 1) b hα hmeas
    (fun γ _ => by
      rw [hq1]
      exact hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hαmem))
  rw [hq1] at hA
  -- the `ε`-free form at `q`, at the lower moment index
  have hB := sobolevNormQ_sepsMoment_le_gamma P hε q b hαsub hmeas
    (fun γ _ => hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hsubmem))
  -- the landed two-term price of the bracket
  have hdt := sobolevNormQ_dtMoment_le q t (sepsMoment ε b) α j
    (aestronglyMeasurable_sepsMoment ε b α hmeas)
    (aestronglyMeasurable_sepsMoment ε b (α - Pi.single j 1) hmeas) hA.1 hB.1
  refine ⟨hdt.1, le_trans hdt.2 ?_⟩
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have haj0 : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hA.2 ht0)
    (mul_le_mul_of_nonneg_left hB.2 haj0)) (le_of_eq ?_)
  ring

/-! ## Item 10 — the `𝒟ₜ S_ε` half at arbitrary velocity-moment budget -/

/-- **`A3`'s `𝒟ₜ S_ε` half on the coefficient carrier, at arbitrary velocity-moment budget:**

    Σ_{|α| ≤ ⌊m⌋} Σ_j ‖(𝒟ₜ S_ε b)_α^j‖_{H^{q}}
      ≤ (1+|t|)·N_m·(#α · d · (1+⌊m⌋))·(C_1(ε) + Γ_{⌊m⌋})·‖b‖_{X_low(q)} .

`Finset.sum_le_sum` against `sobolevNormQ_dtMoment_sepsMoment_le` twice over, then
`Limit.sum_Iic_sobolevNormQ_le` on each inner `Finset.Iic` sum and `α_j ≤ ⌊m⌋` on the remainder
coefficient. The counting factor is the landed `Limit.uniqMomentCount d P = #α·d·(1+⌊m⌋)`, reused
rather than respelled.

**`Limit.sum_sobolevNormQ_dtMoment_le`'s route does not apply here, and that is worth recording.**
That landed lemma would give this bound in two lines from a size hypothesis
`xlowNorm P (q+1) (sepsMoment ε b) ≤ M`; but discharging *that* through
`Limit.xlowNorm_sepsMoment_le` needs `xlowNorm P (q+1) b`, i.e. the datum at the **higher** order —
exactly the `q+1 → q` coupling this packet exists to remove. So the induction is run afresh through
item 9 instead, which is what keeps every hypothesis at order `q`.

⚠ **Divergence from the blueprint's displayed constant, disclosed.** The extra factor
`N_m = Nonlinear.Nm d ⌊P.m⌋` is inherited from `Limit.xlowNorm_sepsMoment_le`'s cardinality
factor — see that declaration and `Limit/Smoothing/MomentSum.lean`'s docstring for why the clean
form is false rather than merely unproven. The blueprint predicted exactly this propagation.

Regime: every `ε > 0`, every real `q` and `t`, every `d`.

Faithfulness: weaker: the constant carries the multi-index count `N_m` in addition to the
blueprint's `uniqMomentCount`, for the reason above. -/
theorem xlowNorm_dtMoment_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (q t : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ α' ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α')) ≠ ⊤) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
      ≤ (1 + |t|) * ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
          * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
  classical
  have hX0 : (0 : ℝ) ≤ xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
    xlowNorm_nonneg P q _
  have hNm0 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ sepsGainConst 1 ε := sepsGainConst_nonneg 1 ε
  have hG0 : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hm0 : (0 : ℝ) ≤ (Nat.floor P.m : ℝ) := Nat.cast_nonneg _
  have hNX0 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
      * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := mul_nonneg hNm0 hX0
  have hTg0 : (0 : ℝ) ≤ (1 + |t|)
      * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)) :=
    mul_nonneg ht0 (by linarith)
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
        ≤ (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
            * (1 + (Nat.floor P.m : ℝ))
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
                * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))) := by
    intro α hα j
    have hαsum : (∑ i, α i) ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
    have hsubmem : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      Nonlinear.mem_multiIndexLeDeg_sub _ hα
    have haj0 : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
    have hαj : (α j : ℝ) ≤ (Nat.floor P.m : ℝ) := by
      have h1 : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (f := fun i => α i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast le_trans h1 hαsum
    have h9 := sobolevNormQ_dtMoment_sepsMoment_le P hε q t b hαsum j hmeas hfin
    have hS1 := sum_Iic_sobolevNormQ_le P q b hα
    have hS2 := sum_Iic_sobolevNormQ_le P q b hsubmem
    -- the streaming summand
    have e1 : (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
          * (∑ γ ∈ Finset.Iic α, sobolevNormQ q (mixedCoeffUncurry (b (α - γ))))
        ≤ (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
          * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
              * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))) :=
      mul_le_mul_of_nonneg_left hS1 hTg0
    -- the lower-moment remainder
    have hcoef : (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
        ≤ (Nat.floor P.m : ℝ) * ((1 + |t|)
            * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))) := by
      have t1 : (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
          ≤ (Nat.floor P.m : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m) :=
        mul_le_mul_of_nonneg_right hαj hG0
      have t2 : Nonlinear.GammaConst d (Nat.floor P.m)
          ≤ (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)) := by
        nlinarith [mul_nonneg (abs_nonneg t) hg0, mul_nonneg (abs_nonneg t) hG0]
      nlinarith [t1, mul_le_mul_of_nonneg_left t2 hm0]
    have e2 : (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
          * (∑ γ ∈ Finset.Iic (α - Pi.single j 1),
              sobolevNormQ q (mixedCoeffUncurry (b (α - Pi.single j 1 - γ))))
        ≤ (Nat.floor P.m : ℝ) * ((1 + |t|)
              * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)))
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
                * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))) := by
      have b1 : (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
            * (∑ γ ∈ Finset.Iic (α - Pi.single j 1),
                sobolevNormQ q (mixedCoeffUncurry (b (α - Pi.single j 1 - γ))))
          ≤ (α j : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
                * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))) :=
        mul_le_mul_of_nonneg_left hS2 (mul_nonneg haj0 hG0)
      exact le_trans b1 (mul_le_mul_of_nonneg_right hcoef hNX0)
    linarith [h9.2, e1, e2]
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
      ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + |t|) * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
            * (1 + (Nat.floor P.m : ℝ))
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
                * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))) :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => hterm α hα j
    _ = (1 + |t|) * ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
          * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, uniqMomentCount, Nonlinear.Nm]
        ring

/-! ## Item 11 — `A3` on the coefficient carrier -/

/-- **`A3`'s constant on the coefficient carrier**, `C^S(d, P, ε, t)`:

    N_m·Γ_{⌊m⌋} + (1+|t|)·N_m·(#α·d·(1+⌊m⌋))·(C_1(ε) + Γ_{⌊m⌋}) .

The first summand is the `S_ε` half and is `ε`-free; the second is the `𝒟ₜ S_ε` half and is
`O(1/ε)` through `Limit.sepsGainConst 1 ε`. It is increasing in `|t|`, which is what the horizon
corollary uses. -/
def smoothingConst (d : ℕ) (P : LDParameters d) (ε t : ℝ) : ℝ :=
  ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
    + (1 + |t|) * ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
        * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))

theorem smoothingConst_nonneg (d : ℕ) (P : LDParameters d) (ε t : ℝ) :
    0 ≤ smoothingConst d P ε t := by
  have h1 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have h3 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  have h4 : (0 : ℝ) ≤ sepsGainConst 1 ε := sepsGainConst_nonneg 1 ε
  have h5 : (0 : ℝ) ≤ 1 + |t| := by positivity
  rw [smoothingConst]
  have h6 : (0 : ℝ) ≤ sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m) := by linarith
  positivity

/-- **The constant is monotone along a horizon.** For `0 ≤ t ≤ T` the only `t`-dependence is the
factor `1 + |t|`, so `C^S(t) ≤ C^S(T)` — which is what turns the `t`-dependent bound into the
`T`-uniform form every consumer of `A3` wants. -/
theorem smoothingConst_le_of_le_horizon (d : ℕ) (P : LDParameters d) (ε : ℝ) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    smoothingConst d P ε t ≤ smoothingConst d P ε T := by
  have habs : |t| ≤ |T| := by
    rw [abs_of_nonneg ht, abs_of_nonneg (le_trans ht htT)]
    exact htT
  have h1 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  have h4 : (0 : ℝ) ≤ sepsGainConst 1 ε := sepsGainConst_nonneg 1 ε
  have h2 : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hK : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
      * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)) := by
    have h6 : (0 : ℝ) ≤ sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m) := by linarith
    positivity
  have hstep : (1 + |t|) * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
        * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)))
      ≤ (1 + |T|) * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
        * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))) :=
    mul_le_mul_of_nonneg_right (by linarith) hK
  rw [smoothingConst, smoothingConst]
  linarith [hstep]

/-- **`A3` on the coefficient carrier** — `ImportedRegularizedEstimates.smoothing_bound`, at
arbitrary velocity-moment budget:

    ‖S_ε b‖_{X_low(q)} + Σ_{|α| ≤ ⌊m⌋} Σ_j ‖(𝒟ₜ S_ε b)_α^j‖_{H^{q}}
      ≤ C^S(d,P,ε,t)·‖b‖_{X_low(q)} .

Items 8 and 10 added; the constant is their sum by construction. **Every hypothesis is at order
`q`** — that is the whole content, and it is what `MATH-P16-smoothing-xast`'s `Xast` route cannot
currently deliver.

⚠ **Two divergences from the blueprint's displayed signature, disclosed, both strengthenings.**
The blueprint carries `hq : q0Admissible P q` and `ht : 0 ≤ t`; **neither is used**, and both are
dropped. That `A3` needs no admissibility of the Sobolev order on this carrier is a genuine
finding — every *product* estimate here spends `d/2 < q₀`, and this one never does — and the
constant `1 + |t|` is even in `t`, so no sign condition on `t` is available to spend either.

⚠ `hmeas` is added, and the constant carries the cardinality factor `N_m`; see
`Limit.xlowNorm_sepsMoment_le` for both.

Regime: every `d`, every real `q`, every real `t`, every `ε > 0`.

Faithfulness: weaker: the constant carries the factor `1 + |t|` that `A3`'s `Xast` form absorbs
into a `T`-uniform `C^S`, because `dtMoment`'s streaming symbol is `(1+|t|)⟨k,η⟩` on this carrier
and the source's `X_*` form hides that `t`-dependence inside a horizon-fixed constant; on a bounded
horizon `[0,T]` the two agree at `C^S := smoothingConst d P ε T`
(`smoothing_bound_xlow_of_le_horizon`). It also carries the multi-index count `N_m` of
`Limit.xlowNorm_sepsMoment_le`, and it is stated for the coefficient carrier's `X_low` rather than
the source's Gevrey-weighted `X_*`. -/
theorem smoothing_bound_xlow (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (q t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ α' ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α')) ≠ ⊤) :
    xlowNorm P q (fun α => mixedCoeffUncurry (sepsMoment ε b α))
      + ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
      ≤ smoothingConst d P ε t * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
  have h8 := xlowNorm_sepsMoment_le P hε q b hmeas hfin
  have h10 := xlowNorm_dtMoment_sepsMoment_le P hε q t b hmeas hfin
  rw [smoothingConst]
  linarith [h8, h10]

/-- **`A3` in the `T`-uniform form every consumer wants.** On `0 ≤ t ≤ T` the bound holds with the
horizon-fixed constant `C^S := smoothingConst d P ε T`, by `smoothingConst_le_of_le_horizon`. This
is the shape of the source's `lem:P00-Smap` (`C_{ε,T}` uniform over `t ∈ [0,T]`), and stating it
here is what closes the `t`-dependence divergence recorded on `smoothing_bound_xlow`. -/
theorem smoothing_bound_xlow_of_le_horizon (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d))
    (hfin : ∀ α' ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α')) ≠ ⊤) :
    xlowNorm P q (fun α => mixedCoeffUncurry (sepsMoment ε b α))
      + ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) α j))
      ≤ smoothingConst d P ε T * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
  le_trans (smoothing_bound_xlow P hε q t b hmeas hfin)
    (mul_le_mul_of_nonneg_right (smoothingConst_le_of_le_horizon d P ε ht htT)
      (xlowNorm_nonneg P q _))

end

end Limit

end LandauDamping
