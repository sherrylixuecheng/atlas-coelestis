import LandauDamping.Limit.Existence.HiClass
import LandauDamping.Limit.Existence.Local

/-!
# P20b Layer I4, part 2 — the graded Picard setup, and its inhabitants

Blueprint items 24 and 25. `Limit.PicardSetupHi` is the hypothesis bundle of the graded construction
and `Limit.exists_picardSetupHi` is its non-vacuity theorem: `run_acceleration.md` §7, *a hypothesis
bundle whose inhabitants are not exhibited proves nothing*.

## Five fields, and only three of them are new

* `hbase` — the landed `Limit.PicardSetup` verbatim, at the order-`0` slices `Sin 0` / `Sf0 0` of
  the two graded budgets. Everything the order-`0` contraction needs is therefore *literally*
  available on a graded setup, with no restatement.
* `hdata` — `Limit.MomentData`, the graded standing data.
* `htop` — `r · Top ≤ 1/2`, blueprint §0.4's **single** new *contraction-side* smallness condition.
  It is one condition, uniform in the order, and that uniformity is exactly `Limit.rhsMomentTop`'s
  independence of the order.
* `hzero` — the graded order-`0` **ball** condition.
* `hone` — `1 ≤ S0`.

⚠ **Disclosed divergence from the blueprint's item 24, which lists three fields.** `hzero` and
`hone` are added, and *no consumer gains a hypothesis*: both are discharged inside item 25 by two
further minimands in the same `min` (see `Limit.exists_picardSetupHi`), so the entry point still
takes exactly the data item 18 supplies. The reason they are fields rather than arguments is
mechanical. Item 17 (`Limit.momentBudget_ball`) takes the order-`0` ball inequality as an explicit
argument `hzero`, because blueprint §0.4 measures the graded order-`0` constant `Top + Low(0)` to be
strictly *larger* than the landed `Limit.rhsEnvConst`, so `hbase.hball` does **not** imply it; and
the per-order derivative bound of the Duhamel integrand needs `1 ≤ Ŝ(n − 1)` to absorb the
background constant (`Limit.rhsMomentEnvConst_le_of_order`'s `hone`). Threading both through items
26–38 would put two extra hypotheses on roughly ten declarations. Carrying them on the bundle keeps
every downstream signature at one hypothesis, which is what the bundle is for.

The added `hzero` is also the reason `Limit.rhsMomentLow_le_of_le` exists: the base-`0` corollary
pins the horizon equal to the radius and so must coarsen `Low(T, 0)` from `T = 1` too.

## Why `htop` needs `r` and not `T` (blueprint §2, risk R-A0)

`htop` has the shape of the landed `hball`/`hcontr`: an **absolute** constant `Top(T)` times the
**elapsed** factor `r`. Writing `T` in the factor slot yields a strictly stronger smallness
condition that still compiles, and reintroduces P20a §0.1's `2T` collapse — the one failure a
green build cannot catch. The payoff of getting it right is `Limit.PicardSetupHi.mono_radius`: at
a **fixed** absolute horizon the constants do not move, so a setup shrinks freely in the elapsed
radius, which is what any graded restart or continuation consumes.

## The quantifier order, and the degenerate parameter

`Limit.exists_picardSetupHi` is `∃ r, … ∀ t0, |t0| + r ≤ T → …`, never `∀ t0, ∃ r`: `AGENTS.md`'s
constants-uniform-by-type rule, and the shape a continuation induction needs (a step length that
does not shrink as the base point moves). ⚠ At `T := 0` the inner `∀` is **vacuous** — no `t0`
satisfies `|t0| + r ≤ 0` with `r > 0` — so the statement is true and says nothing; every consumer
must pass a `T` strictly larger than the base times it needs (`run_acceleration.md` §8.4, and the
same check P20a made on `Limit.exists_picardSetup`).

The base-`0` corollary `Limit.exists_picardSetupHi_zero` pins the absolute horizon *equal to* the
window radius, which the base-point-uniform statement cannot do; it is therefore proved directly,
coarsening every constant from `T = 1` by `Limit.rhsEnvConst_le_of_le`,
`Limit.rhsLipEnvConst_le_of_le`, `Limit.rhsMomentTop_le_of_le` and
`Limit.rhsMomentLow_le_of_le`. Both forms are landed
deliberately: the blueprint records this as the one place P20a's "do not proliferate `_zero`
corollaries" rule is worth an exception, because it is the entry point of the construction.

## Divergences from the blueprint's item text, disclosed

Item 25's hypothesis `0 ≤ Sin 0` is dropped — it is derivable from
`Limit.MomentData.hinenvZero.nonneg`. Item 25's `hf0env`/`hinenv`/`hf0sm`/monotonicity hypotheses
are carried inside the `Limit.MomentData` argument rather than separately, which is what item 18
exists for.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every ambient absolute horizon
`T` (with the caveat above at `T ≤ 0`), every `W` with `C_W > 0` and `γ ≥ 1`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`. The
bundle and its inhabitation are constructs of the existence proof and carry no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 24 — the graded hypothesis bundle -/

/-- **Blueprint item 24 — the hypotheses of the graded Picard construction, bundled.**

Three fields: the landed order-`0` setup at the order-`0` slices of the two budgets, the graded
standing data, and blueprint §0.4's one new smallness condition. See the module docstring for the
absolute/elapsed role of each time in `htop`.

`hbase.hT`, `hbase.base_mem`, `hbase.abs_le_of_mem` are the derived projections to use for the
horizon's nonnegativity and for window membership; the pre-P20a field `hT : 0 ≤ T` no longer exists.

Faithfulness: exact (a definition; no source label). -/
structure PicardSetupHi (d : ℕ) (ε q0 t0 r T C_W gamma : ℝ) (Sf0 Sin : ℕ → ℝ) (S0 : ℝ)
    (W : LatticeVec d → ℂ) (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- The landed order-`0` setup, at the order-`0` slices of the two graded budgets. -/
  hbase : PicardSetup d ε q0 t0 r T (Sin 0) (Sf0 0) S0 C_W gamma W f0 (f_in 0)
  /-- The graded standing data. -/
  hdata : MomentData d q0 Sf0 Sin f0 f_in
  /-- **The one new smallness condition** — absolute constant `Top(T)`, elapsed factor `r`, uniform
  in the order because `Limit.rhsMomentTop` does not depend on it. -/
  htop : r * rhsMomentTop d hbase.hε q0 T C_W S0 ≤ 1 / 2
  /-- **The graded order-`0` ball condition** — the literal `n = 0` case of
  `Limit.momentBudget_ball`'s conclusion. It is *not* `hbase.hball`: blueprint §0.4's measurement is
  that the graded order-`0` constant `Top + Low(0)` is strictly larger than the landed
  `Limit.rhsEnvConst`, because `Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le`'s `γ ≠ 0` branch is
  invisible at order zero. Same role split as `hbase.hball`: absolute constant, elapsed factor. -/
  hzero : Sin 0 + r * (rhsMomentTop d hbase.hε q0 T C_W S0 * S0
      + rhsMomentLow d hbase.hε q0 T C_W S0 Sf0 0 * S0) ≤ S0
  /-- **The ball radius is at least `1`.** Spent in exactly one place — `Limit.rhsMomentBound`'s
  domination of `Limit.rhsMomentEnvConst`, where the background term carries no budget of its own
  and must be absorbed against `1 ≤ Ŝ(n − 1)` (`Limit.rhsMomentEnvConst_le_of_order`'s `hone`).
  Item 25 supplies it by taking the ball radius `S_in(0) + 1`. -/
  hone : 1 ≤ S0

namespace PicardSetupHi

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- **A graded setup shrinks freely in the elapsed radius, at the same absolute horizon.**

All three smallness conditions read "absolute constant × elapsed factor" with a nonnegative
constant, so decreasing `r` only makes them easier — `hbase` by `Limit.PicardSetup.mono_radius`,
`htop` by `Limit.rhsMomentTop_nonneg`. This is what the absolute/elapsed separation buys, and it
is what a graded restart consumes. -/
theorem mono_radius (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {r' : ℝ}
    (hr' : 0 ≤ r') (hle : r' ≤ r) :
    PicardSetupHi d ε q0 t0 r' T C_W gamma Sf0 Sin S0 W f0 f_in where
  hbase := P.hbase.mono_radius hr' hle
  hdata := P.hdata
  htop := by
    have hA : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0 :=
      rhsMomentTop_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
    have hmul : r' * rhsMomentTop d P.hbase.hε q0 T C_W S0
        ≤ r * rhsMomentTop d P.hbase.hε q0 T C_W S0 := mul_le_mul_of_nonneg_right hle hA
    have h := P.htop
    linarith
  hzero := by
    have hA : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0 :=
      rhsMomentTop_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
    have hB : (0 : ℝ) ≤ rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 0 :=
      rhsMomentLow_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
        (P.hdata.sf0_nonneg) 0
    have hS : (0 : ℝ) ≤ S0 := P.hbase.hS
    have hsum : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0 * S0
        + rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 0 * S0 := by positivity
    have hmul : r' * (rhsMomentTop d P.hbase.hε q0 T C_W S0 * S0
          + rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 0 * S0)
        ≤ r * (rhsMomentTop d P.hbase.hε q0 T C_W S0 * S0
          + rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 0 * S0) :=
      mul_le_mul_of_nonneg_right hle hsum
    have h := P.hzero
    linarith
  hone := P.hone

/-- The graded budget generated by the setup: `Limit.momentBudget` at the setup's own parameters. -/
def budget (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) : ℕ → ℝ :=
  momentBudget d P.hbase.hε q0 r T C_W S0 Sf0 Sin

theorem budget_zero (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) :
    P.budget 0 = S0 := rfl

theorem budget_monotone (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) :
    Monotone P.budget :=
  momentBudget_monotone d P.hbase.hε q0 r T C_W S0 Sf0 Sin

theorem budget_nonneg (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    0 ≤ P.budget n :=
  momentBudget_nonneg d P.hbase.hε q0 r T C_W Sf0 Sin P.hbase.hS n

/-- **The graded ball inequality at the setup's own budget** — `Limit.momentBudget_ball` at the
setup's two smallness fields. The order-`0` case is *not* `hbase.hball` (blueprint §0.4: the graded
order-`0` constant is strictly larger than the landed `Limit.rhsEnvConst`); it is the setup's own
`hzero` field. -/
theorem budget_ball (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    Sin n + r * (rhsMomentTop d P.hbase.hε q0 T C_W S0 * P.budget n
        + rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 n * P.budget (n - 1))
      ≤ P.budget n :=
  momentBudget_ball d P.hbase.hε P.hbase.hS P.htop P.hzero n

/-- The graded budget is at least `1` at every order — `hone` widened by monotonicity. This is what
`Limit.rhsMomentEnvConst_le_of_order`'s absorption of the background constant consumes. -/
theorem one_le_budget (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    1 ≤ P.budget n := le_trans P.hone (P.budget_monotone (Nat.zero_le n))

end PicardSetupHi

/-! ## Item 25 — the graded setup is inhabited -/

/-- **Blueprint item 25 — `Limit.PicardSetupHi` has inhabitants at every graded datum and every base
time, with a window radius `r > 0` depending only on `(ε, q0, T, C_W, S_{f⁰}(0), S_in(0))`.**

The landed `Limit.exists_picardSetup`'s proof with a **third** minimand. Take the ball radius
`S₀ := S_in(0) + 1`; the three constants are evaluated at the fixed absolute horizon `T`, giving
numbers `C₁`, `L₁`, `A₁`, and

    r := min 1 (min (1/(C₁+1)) (min (1/(2(L₁+1))) (1/(2(A₁+1)))))

satisfies all three smallness conditions. **No monotonicity in the horizon is needed** — the
constants already sit at `T`; the `max 0` guards make the choice of `r` legitimate without assuming
`0 ≤ T`, and at `T < 0` the inner quantifier is vacuous anyway.

⚠ Degenerate parameter: at `T = 0` the conclusion is true and empty. See the module docstring.

Faithfulness: exact — an inhabitation statement, in the `∃ δ(R), ∀ t₀` quantifier order of
`AnalysisBase.AbstractODE.UniformLocalExistence`. -/
theorem exists_picardSetupHi {ε q0 C_W gamma T : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 Sin f0 f_in) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin (Sin 0 + 1) W f0 f_in := by
  have hSin0 : (0 : ℝ) ≤ Sin 0 := D.hinenvZero.nonneg
  have hS0 : (0 : ℝ) ≤ Sin 0 + 1 := by linarith
  set C1 := max 0 (rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1)) with hC1def
  set L1 := max 0 (rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1)) with hL1def
  set A1 := max 0 (rhsMomentTop d hε q0 T C_W (Sin 0 + 1)) with hA1def
  set B1 := max 0 (rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
    + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1)) with hB1def
  have hC10 : (0 : ℝ) ≤ C1 := le_max_left _ _
  have hL10 : (0 : ℝ) ≤ L1 := le_max_left _ _
  have hA10 : (0 : ℝ) ≤ A1 := le_max_left _ _
  have hB10 : (0 : ℝ) ≤ B1 := le_max_left _ _
  have hCle : rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) ≤ C1 := le_max_right _ _
  have hLle : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) ≤ L1 :=
    le_max_right _ _
  have hAle : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) ≤ A1 := le_max_right _ _
  have hBle : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
      + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1) ≤ B1 := le_max_right _ _
  set r := min 1 (min (1 / (C1 + 1))
    (min (1 / (2 * (L1 + 1))) (min (1 / (2 * (A1 + 1))) (1 / (B1 + 1))))) with hrdef
  have hr0 : (0 : ℝ) < r := by
    rw [hrdef]
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
    · positivity
    · positivity
    · positivity
    · positivity
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact min_le_left _ _
  have hball : Sin 0 + rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) * r ≤ Sin 0 + 1 := by
    have hrle : r ≤ 1 / (C1 + 1) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) * r ≤ C1 * r :=
      mul_le_mul_of_nonneg_right hCle hr0.le
    have h2 : C1 * r ≤ C1 * (1 / (C1 + 1)) := mul_le_mul_of_nonneg_left hrle hC10
    have h3 : C1 * (1 / (C1 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith : (0 : ℝ) < C1 + 1)]
      linarith
    linarith
  have hcontr : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) * r ≤ 1 / 2 := by
    have hrle : r ≤ 1 / (2 * (L1 + 1)) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) * r ≤ L1 * r :=
      mul_le_mul_of_nonneg_right hLle hr0.le
    have h2 : L1 * r ≤ L1 * (1 / (2 * (L1 + 1))) := mul_le_mul_of_nonneg_left hrle hL10
    have h3 : L1 * (1 / (2 * (L1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (L1 + 1))]
      linarith
    linarith
  have htop : r * rhsMomentTop d hε q0 T C_W (Sin 0 + 1) ≤ 1 / 2 := by
    have hrle : r ≤ 1 / (2 * (A1 + 1)) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * r ≤ A1 * r :=
      mul_le_mul_of_nonneg_right hAle hr0.le
    have h2 : A1 * r ≤ A1 * (1 / (2 * (A1 + 1))) := mul_le_mul_of_nonneg_left hrle hA10
    have h3 : A1 * (1 / (2 * (A1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (A1 + 1))]
      linarith
    linarith
  have hzero : Sin 0 + r * (rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
      + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1)) ≤ Sin 0 + 1 := by
    have hrle : r ≤ 1 / (B1 + 1) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h1 : r * (rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
        + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1)) ≤ r * B1 :=
      mul_le_mul_of_nonneg_left hBle hr0.le
    have h2 : r * B1 ≤ (1 / (B1 + 1)) * B1 := mul_le_mul_of_nonneg_right hrle hB10
    have h3 : (1 / (B1 + 1)) * B1 ≤ 1 := by
      rw [one_div, inv_mul_eq_div, div_le_one (by linarith : (0 : ℝ) < B1 + 1)]
      linarith
    linarith
  refine ⟨r, hr0, hr1, fun t0 hwin => ?_⟩
  have hbase : PicardSetup d ε q0 t0 r T (Sin 0) (Sf0 0) (Sin 0 + 1) C_W gamma W f0 (f_in 0) :=
    ⟨hε, hq0, hr0.le, hwin, hS0, hCW, hgam, hW, D.hf0envZero, D.sf0_nonneg 0, D.hf0cont,
      D.hinenvZero, D.hincont, hball, hcontr⟩
  exact ⟨hbase, D, htop, hzero, by linarith⟩

/-- **The base-time-`0` inhabitation corollary**, mirroring the landed
`Limit.exists_picardSetup_zero`: the absolute horizon is pinned *equal to* the window radius, which
the base-point-uniform statement above cannot deliver (it fixes `T` first and then shrinks `r`).

That pinning is exactly why this is proved directly rather than by specialization: all three
constants must be coarsened from `T = 1`, by `Limit.rhsEnvConst_le_of_le`,
`Limit.rhsLipEnvConst_le_of_le` and `Limit.rhsMomentTop_le_of_le`.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_picardSetupHi_zero {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 Sin f0 f_in) :
    ∃ T : ℝ, 0 < T ∧
      PicardSetupHi d ε q0 0 T T C_W gamma Sf0 Sin (Sin 0 + 1) W f0 f_in := by
  have hSin0 : (0 : ℝ) ≤ Sin 0 := D.hinenvZero.nonneg
  have hS0 : (0 : ℝ) ≤ Sin 0 + 1 := by linarith
  set C1 := rhsEnvConst d hε q0 1 C_W (Sf0 0) (Sin 0 + 1) with hC1def
  set L1 := rhsLipEnvConst d hε q0 1 C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) with hL1def
  set A1 := rhsMomentTop d hε q0 1 C_W (Sin 0 + 1) with hA1def
  set B1 := rhsMomentTop d hε q0 1 C_W (Sin 0 + 1) * (Sin 0 + 1)
    + rhsMomentLow d hε q0 1 C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1) with hB1def
  have hC10 : (0 : ℝ) ≤ C1 := by
    rw [hC1def]
    exact rhsEnvConst_nonneg d hε zero_le_one hCW.le (D.sf0_nonneg 0) hS0
  have hL10 : (0 : ℝ) ≤ L1 := by
    rw [hL1def]
    exact rhsLipEnvConst_nonneg d hε zero_le_one hCW.le (D.sf0_nonneg 0) hS0 hS0
  have hA10 : (0 : ℝ) ≤ A1 := by
    rw [hA1def]
    exact rhsMomentTop_nonneg d hε zero_le_one hCW.le hS0
  have hB10 : (0 : ℝ) ≤ B1 := by
    rw [hB1def]
    refine add_nonneg (mul_nonneg ?_ hS0) (mul_nonneg ?_ hS0)
    · exact rhsMomentTop_nonneg d hε zero_le_one hCW.le hS0
    · exact rhsMomentLow_nonneg d hε zero_le_one hCW.le hS0 D.sf0_nonneg 0
  set T := min 1 (min (1 / (C1 + 1))
    (min (1 / (2 * (L1 + 1))) (min (1 / (2 * (A1 + 1))) (1 / (B1 + 1))))) with hTdef
  have hT0 : (0 : ℝ) < T := by
    rw [hTdef]
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
    · positivity
    · positivity
    · positivity
    · positivity
  have hT1 : T ≤ 1 := by
    rw [hTdef]
    exact min_le_left _ _
  have hwin : |(0 : ℝ)| + T ≤ T := by
    rw [abs_zero]
    linarith
  have hball : Sin 0 + rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) * T ≤ Sin 0 + 1 := by
    have hmono : rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) ≤ C1 := by
      rw [hC1def]
      exact rhsEnvConst_le_of_le d hε hq0 hT0.le hT1 hCW.le (D.sf0_nonneg 0) hS0
    have hTle : T ≤ 1 / (C1 + 1) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : rhsEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) * T ≤ C1 * (1 / (C1 + 1)) :=
      mul_le_mul hmono hTle hT0.le hC10
    have h2 : C1 * (1 / (C1 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith : (0 : ℝ) < C1 + 1)]
      linarith
    linarith
  have hcontr : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) * T ≤ 1 / 2 := by
    have hmono : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) ≤ L1 := by
      rw [hL1def]
      exact rhsLipEnvConst_le_of_le d hε hq0 hT0.le hT1 hCW.le (D.sf0_nonneg 0) hS0 hS0
    have hTle : T ≤ 1 / (2 * (L1 + 1)) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : rhsLipEnvConst d hε q0 T C_W (Sf0 0) (Sin 0 + 1) (Sin 0 + 1) * T
        ≤ L1 * (1 / (2 * (L1 + 1))) := mul_le_mul hmono hTle hT0.le hL10
    have h2 : L1 * (1 / (2 * (L1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (L1 + 1))]
      linarith
    linarith
  have htop : T * rhsMomentTop d hε q0 T C_W (Sin 0 + 1) ≤ 1 / 2 := by
    have hmono : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) ≤ A1 := by
      rw [hA1def]
      exact rhsMomentTop_le_of_le d hε hq0 hT0.le hT1 hCW.le hS0
    have hTle : T ≤ 1 / (2 * (A1 + 1)) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * T ≤ A1 * (1 / (2 * (A1 + 1))) :=
      mul_le_mul hmono hTle hT0.le hA10
    have h2 : A1 * (1 / (2 * (A1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (A1 + 1))]
      linarith
    linarith
  have hzero : Sin 0 + T * (rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
      + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1)) ≤ Sin 0 + 1 := by
    have hmonoTop : rhsMomentTop d hε q0 T C_W (Sin 0 + 1)
        ≤ rhsMomentTop d hε q0 1 C_W (Sin 0 + 1) :=
      rhsMomentTop_le_of_le d hε hq0 hT0.le hT1 hCW.le hS0
    have hmonoLow : rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0
        ≤ rhsMomentLow d hε q0 1 C_W (Sin 0 + 1) Sf0 0 :=
      rhsMomentLow_le_of_le d hε hq0 hT0.le hT1 hCW.le hS0 D.sf0_nonneg 0
    have hmono : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
        + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1) ≤ B1 := by
      rw [hB1def]
      have e1 : rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
          ≤ rhsMomentTop d hε q0 1 C_W (Sin 0 + 1) * (Sin 0 + 1) :=
        mul_le_mul_of_nonneg_right hmonoTop hS0
      have e2 : rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1)
          ≤ rhsMomentLow d hε q0 1 C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1) :=
        mul_le_mul_of_nonneg_right hmonoLow hS0
      linarith
    have hnn : (0 : ℝ) ≤ rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
        + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1) := by
      refine add_nonneg (mul_nonneg ?_ hS0) (mul_nonneg ?_ hS0)
      · exact rhsMomentTop_nonneg d hε hT0.le hCW.le hS0
      · exact rhsMomentLow_nonneg d hε hT0.le hCW.le hS0 D.sf0_nonneg 0
    have hTle : T ≤ 1 / (B1 + 1) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h1 : T * (rhsMomentTop d hε q0 T C_W (Sin 0 + 1) * (Sin 0 + 1)
        + rhsMomentLow d hε q0 T C_W (Sin 0 + 1) Sf0 0 * (Sin 0 + 1))
        ≤ (1 / (B1 + 1)) * B1 := mul_le_mul hTle hmono hnn (by positivity)
    have h2 : (1 / (B1 + 1)) * B1 ≤ 1 := by
      rw [one_div, inv_mul_eq_div, div_le_one (by linarith : (0 : ℝ) < B1 + 1)]
      linarith
    linarith
  refine ⟨T, hT0, ?_⟩
  have hbase : PicardSetup d ε q0 0 T T (Sin 0) (Sf0 0) (Sin 0 + 1) C_W gamma W f0 (f_in 0) :=
    ⟨hε, hq0, hT0.le, hwin, hS0, hCW, hgam, hW, D.hf0envZero, D.sf0_nonneg 0, D.hf0cont,
      D.hinenvZero, D.hincont, hball, hcontr⟩
  exact ⟨hbase, D, htop, hzero, by linarith⟩

end

end Limit

end LandauDamping
