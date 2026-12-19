import LandauDamping.Limit.Existence.Barrier.OrderSup
import LandauDamping.Limit.Existence.Barrier.Unconditional
import LandauDamping.Limit.Existence.Budget

/-!
# P20 graded barrier — the bi-graded barrier constant

`_formalization/p20_apriori_barrier.blueprint.md` §10, items 14 and 15. The constant that
`Limit/Existence/Barrier/GradedGrowth.lean`'s per-order Grönwall lands on, and the two
monotonicities the four `hbarrierHi` consumers ask of a grading.

## The recursion, and why it is *not* `Limit.momentBudget`'s

    B̂(0)     = max 1 B₀
    B̂(n+1)   = max (B̂ n) ( ( S_in(n+1) + step(n+1)·B̂(n)·σ ) · exp( Top·σ ) )

with `step(n) = Limit.rhsMomentTop + Limit.rhsMomentLow n`. The shape — a `Nat.rec` on the total
order reading **one** previous value, with a `max` for free monotonicity — is
`Limit.momentBudget`'s, and for `Limit.momentBudget`'s reason: the collapse
`Limit.rhsMomentEnvConst_le_of_order` reads only one order down. Two differences, and both are
improvements:

* **there is no smallness condition here, at any order or horizon.** `Limit.momentBudget_ball`
  needs `r·Top ≤ 1/2` because a *ball* estimate must reproduce itself; the barrier's step is a
  **Grönwall**, `(S_in + a·σ)·exp(b·σ)`, which absorbs any `Top` at any horizon. Nothing below
  carries a smallness hypothesis.
* `Limit.diffBudget`'s three `max` arms exist to give a *contraction* a ratio `≤ 3/4`. Nothing here
  contracts; the single `max` is only for `hBorder`.

The step's closed form is `Limit.le_mul_exp_of_integral_le`'s conclusion on the nose, which is why
the per-order Grönwall of item 21 needs no new scalar lemma.

## ⚠ Why `max 1 B₀` and not `B₀` at order `0` — a disclosed divergence

`Limit.rhsMomentEnvConst_le_of_order` (`Budget.lean:494`) carries `hone : 1 ≤ Sh 0` — the
background term of the right-hand side carries no budget of its own and is absorbed against it.
`Limit.barrierConst` has no lower bound of `1`, so the clamp is **forced**. It is free (it only
enlarges the constant), but it means the graded headline's order-`0` conclusion will be at
`max 1 (barrierConst …)`, strictly weaker at order `0` than
`Limit.exists_global_regProfileRhsZeroSolution_unconditional`'s.

Blueprint §10.4 and §10.6 item 7 record this and name the register entry
(`DEC-P20-graded-order0-clamp`) that carries it. **The entry is filed with the graded headline, not
here**, and deliberately: nothing in this file concludes anything about a solution, so the weakened
conclusion does not yet exist and there is no `alignment:` row for the divergence to sit on. What
lives here is the definition that forces it, and this paragraph.

## The horizon grading, and the same clamp order `0` already needed

`Limit.barrierHi … σ n` evaluates the recursion at the order-`0` barrier `Limit.barrierConst … σ`,
so it grows in **both** slots: in the order through the recursion, and in the horizon through
`Limit.shearEnvConst`, `Limit.dtTopConst` and `Limit.barrierConst` together. The consumers ask their
grading `B : ℝ → ℕ → ℝ` for `Monotone` in the horizon on **all of `ℝ`**, while every constant here
turns around below `0`; so the grading handed over is the clamp

    Limit.barrierGradeHi … σ n  =  Limit.barrierHi … (max σ 0) n ,

exactly as `Limit.barrierGrade` is at order `0` and for the identical recorded reason
(`Barrier/Unconditional.lean`'s module docstring). Nothing is weakened: `hbarrierHi` is applied only
at `σ ≥ 0` and the conclusion is read only at `(Limit.glueIndex t : ℝ) ≥ 0`.

## Two blueprint items already landed, cited rather than rebuilt

The blueprint's item 15 prints `dtTopConst_mono_of_nonneg` and `quadLowConst_mono_of_nonneg`. Both
**already exist**, under the `Budget.lean` naming convention for horizon monotonicity:
`Limit.dtTopConst_le_of_le` and `Limit.quadLowConst_le_of_le`, with `(ht : 0 ≤ t) (htT : t ≤ T)`
where the blueprint writes `(hσ : 0 ≤ σ) (hle : σ ≤ σ')` — the same statement. They are used
below and no twin is declared. What is genuinely new is the **joint** monotonicity in the horizon
*and* in the order-`0` value `B₀`, which the landed `Limit.rhsMomentTop_le_of_le` /
`Limit.rhsMomentLow_le_of_le` do not provide and which `Limit.barrierHi` needs because its `B₀` is
itself horizon-graded.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`, `γ` arbitrary, `N_in ≥ 0`, nonnegative
`S_{f⁰}` and `S_in`. **Every monotonicity statement is on `[0, ∞)` in the horizon and only there**,
except the clamped `Limit.barrierGradeHi`, which is monotone on all of `ℝ` by construction. The
recursion itself is total: `Limit.barrierHiConst … n` is defined at every `n` with no hypothesis at
all.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:P00-continuation` — the constant of
the continuation criterion, here graded by the velocity-moment order on top of GATE P20-A branch
(A-i)'s horizon grading. The recursion over the order is a construct of the formalization and
carries no separate label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Item 14 — the recursion -/

/-- **The order-`n` coefficient of the graded differential inequality**, `Top + Low(n)`: the sum of
the two coefficients `Limit.rhsMomentEnvConst_le_of_order` collapses the right-hand side onto. It is
what multiplies the *previous* order's barrier value in the Grönwall's forcing.

Interval and regime: every `d`, `0 < ε`, `q₀`, `σ`, `C_W`, `B₀`, `S_{f⁰}`, `n` — the definition is
total; the nonnegativity below is where the regime enters.

Faithfulness: exact (a definition; no source label). -/
def barrierHiStep (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  rhsMomentTop d hε q0 σ C_W B0 + rhsMomentLow d hε q0 σ C_W B0 Sf0 n

variable {ε : ℝ}

/-- The step coefficient is nonnegative on `[0, ∞)`.

Interval and regime: `0 ≤ σ`, `0 ≤ C_W`, `0 ≤ B₀`, `S_{f⁰} ≥ 0` pointwise.

Faithfulness: exact (helper). -/
theorem barrierHiStep_nonneg (d : ℕ) (hε : 0 < ε) {q0 σ C_W B0 : ℝ} {Sf0 : ℕ → ℝ} (hσ : 0 ≤ σ)
    (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hSf0 : ∀ n, 0 ≤ Sf0 n) (n : ℕ) :
    0 ≤ barrierHiStep d hε q0 σ C_W B0 Sf0 n :=
  add_nonneg (rhsMomentTop_nonneg d hε hσ hCW hB0)
    (rhsMomentLow_nonneg d hε hσ hCW hB0 hSf0 n)

/-- **The bi-graded barrier constant, at an abstract order-`0` value `B₀`.**

    B̂(0)   = max 1 B₀
    B̂(n+1) = max (B̂ n) ( ( S_in(n+1) + step(n+1)·B̂(n)·σ ) · exp( Top·σ ) )

A plain structural recursion on the total order, reading **one** previous value — all the collapse
`Limit.rhsMomentEnvConst_le_of_order` needs. The `max` makes it monotone by construction, which is
what the consumers' `hBorder` slot asks for; the `max 1` at the base is forced by that collapse's
own `hone : 1 ≤ Sh 0` — a disclosed divergence, see the module docstring.

**Parameterized by `B₀` rather than by the datum on purpose**: the recursion and its monotonicity
lemmas stay separable from `Limit.barrierConst`, which enters only at `Limit.barrierHi`.

**No smallness condition, at any order or horizon** — unlike `Limit.momentBudget`, whose `max` arm
carries a factor `2` precisely to leave room for one.

Faithfulness: exact (a definition). -/
def barrierHiConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 B0
  | n + 1 =>
      max (barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n)
        ((Sin (n + 1)
            + barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
                * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ)
          * Real.exp (rhsMomentTop d hε q0 σ C_W B0 * σ))

/-- The recursion starts at the clamped order-`0` value. Faithfulness: exact (helper). -/
@[simp]
theorem barrierHiConst_zero (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) :
    barrierHiConst d hε q0 σ C_W B0 Sf0 Sin 0 = max 1 B0 := rfl

/-- One step of the recursion, named so that no proof below unfolds the definition.

Faithfulness: exact (helper). -/
theorem barrierHiConst_succ (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) (n : ℕ) :
    barrierHiConst d hε q0 σ C_W B0 Sf0 Sin (n + 1)
      = max (barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n)
        ((Sin (n + 1)
            + barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
                * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ)
          * Real.exp (rhsMomentTop d hε q0 σ C_W B0 * σ)) := rfl

/-- **The barrier constant is monotone in the order — by construction, from the `max`.** No
hypothesis at all: this is the `hBorder` slot the four `hbarrierHi` consumers ask for.

Faithfulness: exact (helper). -/
theorem barrierHiConst_monotone (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) :
    Monotone (barrierHiConst d hε q0 σ C_W B0 Sf0 Sin) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [barrierHiConst_succ]
  exact le_max_left _ _

/-- **The barrier constant is at least `1` at every order**, from the base clamp and monotonicity.
This is what feeds `Limit.rhsMomentEnvConst_le_of_order`'s `hone`.

Faithfulness: exact (helper). -/
theorem one_le_barrierHiConst (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) (n : ℕ) :
    1 ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n := by
  have h := barrierHiConst_monotone d hε q0 σ C_W B0 Sf0 Sin (Nat.zero_le n)
  rw [barrierHiConst_zero] at h
  exact le_trans (le_max_left 1 B0) h

/-- **The barrier constant is nonnegative**, with no hypothesis: it is at least `1`.

Faithfulness: exact (helper). -/
theorem barrierHiConst_nonneg (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) (n : ℕ) :
    0 ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n :=
  le_trans zero_le_one (one_le_barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n)

/-- **The order-`0` value dominates `B₀`**, which is how the order-`0` barrier of
`Limit.barrier_regProfileRhsZero` enters the graded conclusion.

Faithfulness: exact (helper). -/
theorem barrierHiConst_zero_ge (d : ℕ) (hε : 0 < ε) (q0 σ C_W B0 : ℝ) (Sf0 Sin : ℕ → ℝ) :
    B0 ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin 0 := by
  rw [barrierHiConst_zero]
  exact le_max_right 1 B0

/-- **The datum's own budget sits inside the barrier at every order.** This is the `hSinB` slot the
four `hbarrierHi` consumers ask for, at the abstract `B₀`.

The step is a two-way split rather than a monotonicity argument, and that is what lets it drop the
blueprint's `0 ≤ S_in n`: at order `n + 1` either `S_in(n+1) ≤ 1`, and the base clamp already
covers it, or `S_in(n+1) > 1 > 0`, and the Grönwall arm `(S_in(n+1) + nonneg)·exp(nonneg)` does.

Interval and regime: `0 ≤ σ`, `0 ≤ C_W`, `0 ≤ B₀`, `S_{f⁰} ≥ 0` pointwise, and the order-`0`
placement `S_in 0 ≤ max 1 B₀` — which is the only order at which the split does not apply.

Faithfulness: exact (helper). -/
theorem Sin_le_barrierHiConst (d : ℕ) (hε : 0 < ε) {q0 σ C_W B0 : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hSf0 : ∀ n, 0 ≤ Sf0 n)
    (hSin0 : Sin 0 ≤ max 1 B0) (n : ℕ) : Sin n ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n := by
  cases n with
  | zero =>
      rw [barrierHiConst_zero]
      exact hSin0
  | succ n =>
      rcases le_or_gt (Sin (n + 1)) 1 with hle | hgt
      · exact le_trans hle (one_le_barrierHiConst d hε q0 σ C_W B0 Sf0 Sin (n + 1))
      · have hSnn : (0 : ℝ) ≤ Sin (n + 1) := by linarith
        have hstep : (0 : ℝ) ≤ barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1) :=
          barrierHiStep_nonneg d hε hσ hCW hB0 hSf0 (n + 1)
        have hprev : (0 : ℝ) ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n :=
          barrierHiConst_nonneg d hε q0 σ C_W B0 Sf0 Sin n
        have hP : (0 : ℝ) ≤ barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
            * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ :=
          mul_nonneg (mul_nonneg hstep hprev) hσ
        have hE : (1 : ℝ) ≤ Real.exp (rhsMomentTop d hε q0 σ C_W B0 * σ) :=
          Real.one_le_exp (mul_nonneg (rhsMomentTop_nonneg d hε hσ hCW hB0) hσ)
        have harm : Sin (n + 1)
            ≤ (Sin (n + 1)
                + barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
                    * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ)
              * Real.exp (rhsMomentTop d hε q0 σ C_W B0 * σ) := by
          nlinarith [hP, hE, hSnn]
        rw [barrierHiConst_succ]
        exact le_trans harm (le_max_right _ _)

/-! ## Item 15 — the horizon monotonicity

The two primitives the blueprint prints as new items — `dtTopConst_mono_of_nonneg` and
`quadLowConst_mono_of_nonneg` — are already landed as `Limit.dtTopConst_le_of_le` and
`Limit.quadLowConst_le_of_le` and are used, not re-declared. What is new is the **joint**
monotonicity in the horizon and in `B₀`. -/

/-- **`Limit.rhsMomentTop` is monotone in the order-`0` value `B₀`**, at a fixed horizon: `B₀`
enters as a single nonnegative factor.

Interval and regime: `0 ≤ C_W`, `B₀ ≤ B₀'`, every `σ`, every `q₀`.

Faithfulness: exact (helper). -/
theorem rhsMomentTop_le_of_S0_le (d : ℕ) (hε : 0 < ε) {q0 σ C_W B0 B0' : ℝ} (hσ : 0 ≤ σ)
    (hCW : 0 ≤ C_W) (hB : B0 ≤ B0') :
    rhsMomentTop d hε q0 σ C_W B0 ≤ rhsMomentTop d hε q0 σ C_W B0' := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 σ := shearEnvConst_nonneg d hε q0 σ
  have hK : (0 : ℝ) ≤ dtTopConst σ ε := dtTopConst_nonneg hε hσ
  rw [rhsMomentTop, rhsMomentTop]
  refine mul_le_mul_of_nonneg_left ?_ hSig
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hCW) hK

/-- **`Limit.rhsMomentLow` is monotone in the order-`0` value `B₀`**, at a fixed horizon: `B₀`
enters both summands as a single nonnegative factor.

Interval and regime: `0 ≤ σ`, `0 ≤ C_W`, `B₀ ≤ B₀'`, `S_{f⁰} ≥ 0` pointwise.

Faithfulness: exact (helper). -/
theorem rhsMomentLow_le_of_S0_le (d : ℕ) (hε : 0 < ε) {q0 σ C_W B0 B0' : ℝ} {Sf0 : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hCW : 0 ≤ C_W) (hB : B0 ≤ B0') (hSf0 : ∀ n, 0 ≤ Sf0 n) (n : ℕ) :
    rhsMomentLow d hε q0 σ C_W B0 Sf0 n ≤ rhsMomentLow d hε q0 σ C_W B0' Sf0 n := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 σ := shearEnvConst_nonneg d hε q0 σ
  have hbg : (0 : ℝ) ≤ (1 + (n : ℝ)) * Sf0 n := by
    have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) := by positivity
    exact mul_nonneg h1 (hSf0 n)
  have hq : (0 : ℝ) ≤ quadLowConst d σ ε n := quadLowConst_nonneg d hε hσ n
  have h1 : shearEnvConst d hε q0 σ * (C_W * B0 * ((1 + (n : ℝ)) * Sf0 n))
      ≤ shearEnvConst d hε q0 σ * (C_W * B0' * ((1 + (n : ℝ)) * Sf0 n)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hCW) hbg) hSig
  have h2 : shearEnvConst d hε q0 σ * (C_W * B0 * quadLowConst d σ ε n)
      ≤ shearEnvConst d hε q0 σ * (C_W * B0' * quadLowConst d σ ε n) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hCW) hq) hSig
  rw [rhsMomentLow, rhsMomentLow]
  linarith

/-- **`Limit.rhsMomentTop` grows jointly with the horizon and with `B₀`**, on `[0, ∞)`.

The horizon half is the landed `Limit.rhsMomentTop_le_of_le`; the `B₀` half is
`Limit.rhsMomentTop_le_of_S0_le`. Both are needed because `Limit.barrierHi` evaluates the recursion
at the *horizon-graded* order-`0` barrier `Limit.barrierConst … σ`, so the two slots move together.

Interval and regime: `0 ≤ σ ≤ σ'`, `0 ≤ q₀`, `0 ≤ C_W`, `0 ≤ B₀ ≤ B₀'`.

Faithfulness: exact (helper). -/
theorem rhsMomentTop_mono_of_nonneg (d : ℕ) (hε : 0 < ε) {q0 σ σ' C_W B0 B0' : ℝ} (hq0 : 0 ≤ q0)
    (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hB : B0 ≤ B0') (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    rhsMomentTop d hε q0 σ C_W B0 ≤ rhsMomentTop d hε q0 σ' C_W B0' :=
  le_trans (rhsMomentTop_le_of_le d hε hq0 hσ hle hCW hB0)
    (rhsMomentTop_le_of_S0_le d hε (le_trans hσ hle) hCW hB)

/-- **`Limit.rhsMomentLow` grows jointly with the horizon and with `B₀`**, on `[0, ∞)`. Same two
halves as `Limit.rhsMomentTop_mono_of_nonneg`, and the same reason for needing both.

Interval and regime: `0 ≤ σ ≤ σ'`, `0 ≤ q₀`, `0 ≤ C_W`, `0 ≤ B₀ ≤ B₀'`, `S_{f⁰} ≥ 0` pointwise.

Faithfulness: exact (helper). -/
theorem rhsMomentLow_mono_of_nonneg (d : ℕ) (hε : 0 < ε) {q0 σ σ' C_W B0 B0' : ℝ} {Sf0 : ℕ → ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hB : B0 ≤ B0') (hSf0 : ∀ n, 0 ≤ Sf0 n)
    (hσ : 0 ≤ σ) (hle : σ ≤ σ') (n : ℕ) :
    rhsMomentLow d hε q0 σ C_W B0 Sf0 n ≤ rhsMomentLow d hε q0 σ' C_W B0' Sf0 n :=
  le_trans (rhsMomentLow_le_of_le d hε hq0 hσ hle hCW hB0 hSf0 n)
    (rhsMomentLow_le_of_S0_le d hε (le_trans hσ hle) hCW hB hSf0 n)

/-- **The step coefficient grows jointly with the horizon and with `B₀`**, on `[0, ∞)`.

Faithfulness: exact (helper). -/
theorem barrierHiStep_mono_of_nonneg (d : ℕ) (hε : 0 < ε) {q0 σ σ' C_W B0 B0' : ℝ} {Sf0 : ℕ → ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hB : B0 ≤ B0') (hSf0 : ∀ n, 0 ≤ Sf0 n)
    (hσ : 0 ≤ σ) (hle : σ ≤ σ') (n : ℕ) :
    barrierHiStep d hε q0 σ C_W B0 Sf0 n ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 n := by
  have htop := rhsMomentTop_mono_of_nonneg d hε (q0 := q0) hq0 hCW hB0 hB hσ hle
  have hlow := rhsMomentLow_mono_of_nonneg d hε (q0 := q0) (Sf0 := Sf0) hq0 hCW hB0 hB hSf0 hσ hle n
  rw [barrierHiStep, barrierHiStep]
  linarith

/-- **The bi-graded barrier constant grows with the horizon and with `B₀`**, on `[0, ∞)`, at every
order: a `Nat.rec` over the `max`, with `Real.exp_le_exp` and `mul_le_mul` at every step — exactly
`Limit.barrierConst_mono_of_nonneg`'s shape, one grading up.

⚠ **`0 ≤ S_in n` is genuinely needed here**, unlike in `Limit.Sin_le_barrierHiConst`: the step's
Grönwall arm is a product `(S_in + P)·E` with `E ≥ 1`, and a negative left factor *reverses* under
a larger `E`. It is not decoration.

Interval and regime: `0 ≤ σ ≤ σ'`, `0 ≤ q₀`, `0 ≤ C_W`, `0 ≤ B₀ ≤ B₀'`, `S_{f⁰} ≥ 0` and
`S_in ≥ 0` pointwise.

Faithfulness: exact — the horizon grading of `eq:P00-continuation`'s constant (GATE P20-A branch
(A-i)), carried to every velocity-moment order. -/
theorem barrierHiConst_mono_of_nonneg (d : ℕ) (hε : 0 < ε) {q0 σ σ' C_W B0 B0' : ℝ}
    {Sf0 Sin : ℕ → ℝ} (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hB0 : 0 ≤ B0) (hB : B0 ≤ B0')
    (hSf0 : ∀ n, 0 ≤ Sf0 n) (hSinnn : ∀ n, 0 ≤ Sin n) (hσ : 0 ≤ σ) (hle : σ ≤ σ') (n : ℕ) :
    barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n ≤ barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n := by
  have hσ' : (0 : ℝ) ≤ σ' := le_trans hσ hle
  have hB0' : (0 : ℝ) ≤ B0' := le_trans hB0 hB
  induction n with
  | zero =>
      rw [barrierHiConst_zero, barrierHiConst_zero]
      exact max_le_max (le_refl (1 : ℝ)) hB
  | succ n ih =>
      have hstep : barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
          ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1) :=
        barrierHiStep_mono_of_nonneg d hε hq0 hCW hB0 hB hSf0 hσ hle (n + 1)
      have hstep0 : (0 : ℝ) ≤ barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1) :=
        barrierHiStep_nonneg d hε hσ hCW hB0 hSf0 (n + 1)
      have hstep0' : (0 : ℝ) ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1) :=
        barrierHiStep_nonneg d hε hσ' hCW hB0' hSf0 (n + 1)
      have hprev0 : (0 : ℝ) ≤ barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n :=
        barrierHiConst_nonneg d hε q0 σ C_W B0 Sf0 Sin n
      have hprev0' : (0 : ℝ) ≤ barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n :=
        barrierHiConst_nonneg d hε q0 σ' C_W B0' Sf0 Sin n
      have hmul : barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
            * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n
          ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1)
            * barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n :=
        mul_le_mul hstep ih hprev0 hstep0'
      have hP : barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
            * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ
          ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1)
            * barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n * σ' :=
        mul_le_mul hmul hle hσ (mul_nonneg hstep0' hprev0')
      have hP0' : (0 : ℝ) ≤ barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1)
          * barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n * σ' :=
        mul_nonneg (mul_nonneg hstep0' hprev0') hσ'
      have htop : rhsMomentTop d hε q0 σ C_W B0 ≤ rhsMomentTop d hε q0 σ' C_W B0' :=
        rhsMomentTop_mono_of_nonneg d hε hq0 hCW hB0 hB hσ hle
      have htop0' : (0 : ℝ) ≤ rhsMomentTop d hε q0 σ' C_W B0' :=
        rhsMomentTop_nonneg d hε hσ' hCW hB0'
      have hexp : Real.exp (rhsMomentTop d hε q0 σ C_W B0 * σ)
          ≤ Real.exp (rhsMomentTop d hε q0 σ' C_W B0' * σ') :=
        Real.exp_le_exp.mpr (mul_le_mul htop hle hσ htop0')
      have hlin : Sin (n + 1) + barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1)
              * barrierHiConst d hε q0 σ C_W B0 Sf0 Sin n * σ
          ≤ Sin (n + 1) + barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1)
              * barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n * σ' := by linarith
      have hlin0' : (0 : ℝ) ≤ Sin (n + 1) + barrierHiStep d hε q0 σ' C_W B0' Sf0 (n + 1)
          * barrierHiConst d hε q0 σ' C_W B0' Sf0 Sin n * σ' :=
        add_nonneg (hSinnn (n + 1)) hP0'
      rw [barrierHiConst_succ, barrierHiConst_succ]
      exact max_le_max ih (mul_le_mul hlin hexp (Real.exp_pos _).le hlin0')

/-! ## The datum-facing wrappers, and the global clamp -/

/-- **The bi-graded barrier, at the datum.** `Limit.barrierHiConst` evaluated at the order-`0`
barrier that `Limit.barrier_regProfileRhsZero` proves — so it is built from the parameters and the
datum alone, and it grows in **both** slots: in the order through the recursion, in the horizon
through `Limit.barrierConst` and through the shear and streaming constants inside the step.

Faithfulness: exact (a definition). -/
def barrierHi (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) (n : ℕ) : ℝ :=
  barrierHiConst d hε q0 σ C_W
    (barrierConst d hε q0 σ C_W gamma (Sf0 0) (Sin 0) Nin) Sf0 Sin n

/-- The order-`0` value of the bi-graded barrier is the clamped order-`0` barrier — the disclosed
`max 1` of `DEC-P20-graded-order0-clamp`.

Faithfulness: exact (helper). -/
@[simp]
theorem barrierHi_zero (d : ℕ) (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ) (σ : ℝ) :
    barrierHi d hε q0 C_W gamma Nin Sf0 Sin σ 0
      = max 1 (barrierConst d hε q0 σ C_W gamma (Sf0 0) (Sin 0) Nin) := rfl

/-- The order-`0` barrier sits inside the graded one, which is how
`Limit.barrier_regProfileRhsZero`'s conclusion enters the graded induction's base case.

Faithfulness: exact (helper). -/
theorem barrierConst_le_barrierHi (d : ℕ) (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) :
    barrierConst d hε q0 σ C_W gamma (Sf0 0) (Sin 0) Nin
      ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin σ 0 :=
  barrierHiConst_zero_ge d hε q0 σ C_W _ Sf0 Sin

/-- **The bi-graded barrier, clamped below `0` so that it is monotone in the horizon on all of
`ℝ`** — the shape the four `hbarrierHi` consumers ask of their grading `B : ℝ → ℕ → ℝ`.

The clamp is harmless for exactly `Limit.barrierGrade`'s recorded reason: the consumers read `B`
only at `σ ≥ 0` (in `hbarrierHi`) and at `(Limit.glueIndex t : ℝ) ≥ 0` (in their conclusions), so no
value below `0` is ever used.

Faithfulness: exact (a definition; no source label). -/
def barrierGradeHi (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) (n : ℕ) : ℝ :=
  barrierHi d hε q0 C_W gamma Nin Sf0 Sin (max σ 0) n

/-- On `[0, ∞)` the clamp does nothing. -/
theorem barrierGradeHi_of_nonneg (d : ℕ) (hε : 0 < ε) {q0 C_W gamma Nin σ : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hσ : 0 ≤ σ) (n : ℕ) :
    barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n
      = barrierHi d hε q0 C_W gamma Nin Sf0 Sin σ n := by
  rw [barrierGradeHi, max_eq_left hσ]

/-- **The grading is monotone in the ORDER at every horizon** — the consumers' `hBorder` slot. No
hypothesis: it is `Limit.barrierHiConst_monotone`, which comes from the `max`.

Faithfulness: exact (helper). -/
theorem barrierGradeHi_order (d : ℕ) (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) : Monotone (barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ) :=
  barrierHiConst_monotone d hε q0 (max σ 0) C_W _ Sf0 Sin

/-- **The grading is monotone in the HORIZON on all of `ℝ`, at every order** — the consumers'
`hBhorizon` slot. `max · 0` is monotone into `[0, ∞)`, where
`Limit.barrierHiConst_mono_of_nonneg` and `Limit.barrierConst_mono_of_nonneg` are.

Interval and regime: all of `ℝ`; `0 ≤ q₀`, `0 ≤ C_W`, `0 ≤ N_in`, `S_{f⁰} ≥ 0` and `S_in ≥ 0`
pointwise.

Faithfulness: exact (helper). -/
theorem barrierGradeHi_horizon (d : ℕ) (hε : 0 < ε) {q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : ∀ n, 0 ≤ Sf0 n) (hSinnn : ∀ n, 0 ≤ Sin n)
    (hNin : 0 ≤ Nin) (n : ℕ) :
    Monotone (fun σ : ℝ => barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n) := by
  intro σ σ' hle
  have hcl : (0 : ℝ) ≤ max σ 0 := le_max_right σ 0
  have hclle : max σ 0 ≤ max σ' 0 := max_le_max hle (le_refl (0 : ℝ))
  have hB0 : (0 : ℝ)
      ≤ barrierConst d hε q0 (max σ 0) C_W gamma (Sf0 0) (Sin 0) Nin :=
    barrierConst_nonneg d hε hcl hCW (hSf0 0) (hSinnn 0) hNin
  have hB : barrierConst d hε q0 (max σ 0) C_W gamma (Sf0 0) (Sin 0) Nin
      ≤ barrierConst d hε q0 (max σ' 0) C_W gamma (Sf0 0) (Sin 0) Nin :=
    barrierConst_mono_of_nonneg d hε hq0 hCW (hSf0 0) (hSinnn 0) hNin hcl hclle
  exact barrierHiConst_mono_of_nonneg d hε hq0 hCW hB0 hB hSf0 hSinnn hcl hclle n

/-- **The datum's own budget sits inside the grading at every horizon and every order** — the
consumers' `hSinB` slot, stated here without their `0 ≤ σ` because the clamp makes it superfluous
(a free strengthening).

The order-`0` placement it needs, `S_in 0 ≤ max 1 (barrierConst … (max σ 0) …)`, is not
hypothesized: `Limit.barrierConst_zero` says `barrierConst … 0 … = S_in 0`, and
`Limit.barrierConst_mono_of_nonneg` carries it up to the clamped horizon.

Interval and regime: all of `ℝ`; `0 ≤ q₀`, `0 ≤ C_W`, `0 ≤ N_in`, `S_{f⁰} ≥ 0` and `S_in ≥ 0`
pointwise.

Faithfulness: exact (helper). -/
theorem Sin_le_barrierGradeHi (d : ℕ) (hε : 0 < ε) {q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : ∀ n, 0 ≤ Sf0 n) (hSinnn : ∀ n, 0 ≤ Sin n)
    (hNin : 0 ≤ Nin) (σ : ℝ) (n : ℕ) :
    Sin n ≤ barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n := by
  have hcl : (0 : ℝ) ≤ max σ 0 := le_max_right σ 0
  have hB0 : (0 : ℝ)
      ≤ barrierConst d hε q0 (max σ 0) C_W gamma (Sf0 0) (Sin 0) Nin :=
    barrierConst_nonneg d hε hcl hCW (hSf0 0) (hSinnn 0) hNin
  have hzero : barrierConst d hε q0 0 C_W gamma (Sf0 0) (Sin 0) Nin = Sin 0 :=
    barrierConst_zero d hε q0 C_W gamma (Sf0 0) (Sin 0) Nin
  have hup : Sin 0 ≤ barrierConst d hε q0 (max σ 0) C_W gamma (Sf0 0) (Sin 0) Nin := by
    have h := barrierConst_mono_of_nonneg d hε (q0 := q0) (σ := 0) (σ' := max σ 0)
      (gamma := gamma) hq0 hCW (hSf0 0) (hSinnn 0) hNin (le_refl (0 : ℝ)) hcl
    rwa [hzero] at h
  have hSin0 : Sin 0 ≤ max 1 (barrierConst d hε q0 (max σ 0) C_W gamma (Sf0 0) (Sin 0) Nin) :=
    le_trans hup (le_max_right _ _)
  exact Sin_le_barrierHiConst d hε hcl hCW hB0 hSf0 hSin0 n

/-- **The grading is at least `1`, hence nonnegative, at every horizon and order.**

Faithfulness: exact (helper). -/
theorem one_le_barrierGradeHi (d : ℕ) (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) (n : ℕ) : 1 ≤ barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n :=
  one_le_barrierHiConst d hε q0 (max σ 0) C_W _ Sf0 Sin n

/-- Nonnegativity, the form the `EnvBound` bookkeeping asks for.

Faithfulness: exact (helper). -/
theorem barrierGradeHi_nonneg (d : ℕ) (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (σ : ℝ) (n : ℕ) : 0 ≤ barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n :=
  le_trans zero_le_one (one_le_barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ n)

end

end Limit

end LandauDamping
