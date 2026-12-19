import LandauDamping.Limit.Existence.HiPicard

/-!
# P20b Layer I5, part 2 — the graded contraction

Blueprint item 30, and the two constants it needs. The Picard increments' moments contract
geometrically **at every velocity-moment order**, with a ratio that does not depend on the order.

## Risk R-A4 fired, and this is the pre-approved repair

The blueprint's item 30 states the bound with a per-order ratio `thetaMom n := r·(Top + Low n)`, and
its own risk note R-A4 says: *if `thetaMom n ≥ 1` for large `n`, this item fails as stated.*
**Measured here: it does.** The Lipschitz constant at order `n` contains the solution budget `Ŝ(n)`
(the differenced *field* multiplies the un-differenced *data*, and the data's budget is read at
order `n`), and `Ŝ` grows with the order by construction. At a fixed elapsed radius `r` the product
`r·(Top + Low n)` therefore exceeds `1` for all large `n`, and a bound `D(n)·θ(n)^i` is then not
summable in `i` — which is precisely what item 32 needs it for.

The repair is the one the blueprint pre-approved, verbatim in intent: *"absorb the growth into the
budget instead of the ratio … The budget is not required to be sharp; it is required to be finite at
each order and to give a ratio ≤ 1/2 at each order."* Here:

* the ratio is the **constant** `3/4`, the same at every order;
* the growth is absorbed by `Limit.diffBudget`, a second plain `Nat.rec` on the total order with a
  `max`, exactly like `Limit.momentBudget`.

⚠ **One deviation from the repair note's own arithmetic, disclosed.** The note writes the ratio as
`1/2`. A ratio of `1/2` needs `r·Top ≤ 1/4`; the landed `Limit.PicardSetupHi.htop` — which is
blueprint item 24's field, verbatim — gives `r·Top ≤ 1/2`, leaving exactly `1/4` of headroom for the
lower-order term. So the ratio realized here is `3/4` rather than `1/2`. Nothing downstream can tell
the difference: item 32 needs only summability in the iterate index at each fixed order, and both
`(1/2)^i` and `(3/4)^i` are summable. Choosing `3/4` keeps item 24's field at the
constant the blueprint states rather than silently tightening a smallness condition.

## The order-`0` case is the landed contraction, not a special case of this one

At total order `0` the lower-order slot `Ŝ_δ(n − 1)` is `Ŝ_δ(0)` again — the recursion does not
descend — so the step would need its own smallness condition at order `0`. It does not need one,
because at order `0` the moments *are* the field (`Limit.momentOf_zero`) and the landed
`Limit.picardIterZero_diff_env` is exactly the statement, with ratio `P.hbase.theta ≤ 1/2 ≤ 3/4`.
The induction below therefore splits on `∑ j, β j = 0` and defers that branch to the landed
order-`0` development. This is why no third smallness field appears on `Limit.PicardSetupHi`.

## Interval and regime

Every `d`, every graded setup, every window time. **Role check (blueprint §2, risk R-A0):** the two
elapsed factors are `Limit.envBound_intervalIntegral`'s `|t − t0| ≤ r` and the `r` in
`Limit.diffBudget`'s recursion, and both are the elapsed radius. Every constant inside
`Limit.rhsMomentLipLow` sits at the absolute horizon `T`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`; the contraction is a
construct of the existence proof and carries no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The Lipschitz constant, collapsed to the total order -/

/-- **The collected coefficient of `Ŝ_δ(n − 1)` in `Limit.rhsMomentLipConst`'s collapse.**

Three contributions, all of them terms in which the *differenced* factor is the field rather than
the data, hence carries the difference budget at order `0` — bounded by `Ŝ_δ(n − 1)` by
monotonicity, which is what puts them here rather than in the top coefficient:

* the background leg's `(1 + n)·S_{f⁰}(n)`;
* the quadratic leg with differenced data, at its own lower-order coefficient `S_0·quadLow(n)`;
* the quadratic leg with differenced field, whose *whole* constant `dtTop·Ŝ(n) + quadLow(n)·Ŝ(n−1)`
  lands here — and it is this term, growing with the order through the solution budget `Ŝ`, that
  makes the per-order ratio of blueprint item 30 unbounded (risk R-A4).

Faithfulness: exact (a definition). -/
def rhsMomentLipLow (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) (Sf0 Sh : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * (S0 * quadLowConst d T ε n + (1 + (n : ℝ)) * Sf0 n
    + dtTopConst T ε * Sh n + quadLowConst d T ε n * Sh (n - 1)))

theorem rhsMomentLipLow_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} {Sf0 Sh : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n) (hSh : ∀ n, 0 ≤ Sh n)
    (n : ℕ) : 0 ≤ rhsMomentLipLow d hε q0 T C_W S0 Sf0 Sh n := by
  have hE : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hq : (0 : ℝ) ≤ quadLowConst d T ε n := quadLowConst_nonneg d hε hT n
  have hK : (0 : ℝ) ≤ dtTopConst T ε := dtTopConst_nonneg hε hT
  have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) := by positivity
  refine mul_nonneg hE (mul_nonneg hCW ?_)
  have e1 : (0 : ℝ) ≤ S0 * quadLowConst d T ε n := mul_nonneg hS0 hq
  have e2 : (0 : ℝ) ≤ (1 + (n : ℝ)) * Sf0 n := mul_nonneg h1 (hSf0 n)
  have e3 : (0 : ℝ) ≤ dtTopConst T ε * Sh n := mul_nonneg hK (hSh n)
  have e4 : (0 : ℝ) ≤ quadLowConst d T ε n * Sh (n - 1) := mul_nonneg hq (hSh _)
  linarith

/-- **The collapse of the whole per-order Lipschitz constant.**

    L(β; S_δ, S) ≤ Top · Ŝ_δ(|β|) + LipLow(|β|) · Ŝ_δ(|β| − 1) ,

with **the same `Limit.rhsMomentTop` as the ball estimate**: the only term whose differenced factor
is the *data* at the top order is the quadratic leg with un-differenced field, whose top coefficient
is `Σ_ε·C_W·S₀·dtTop` — item 15's `Top`, verbatim. Everything else carries `Ŝ_δ(0)`, which
monotonicity sends to `Ŝ_δ(|β| − 1)`.

Faithfulness: exact (helper). -/
theorem rhsMomentLipConst_le_of_order (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ}
    {Sf0 Sh Shd : ℕ → ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n)
    (hmono : Monotone Sh) (hnn : ∀ n, 0 ≤ Sh n)
    (hmonod : Monotone Shd) (hnnd : ∀ n, 0 ≤ Shd n) (β : Fin d → ℕ) :
    rhsMomentLipConst d hε q0 T C_W S0 Sf0 (fun γ => Shd (∑ j, γ j)) (fun γ => Sh (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * Shd ((∑ j, γ j) - 1))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1)) β
      ≤ rhsMomentTop d hε q0 T C_W S0 * Shd (∑ j, β j)
        + rhsMomentLipLow d hε q0 T C_W S0 Sf0 Sh (∑ j, β j) * Shd ((∑ j, β j) - 1) := by
  have hE : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hd0 : Shd (∑ j, (0 : Fin d → ℕ) j) = Shd 0 := by
    rw [MomentData.sum_zero_multiIndex d]
  have hlow : Shd 0 ≤ Shd ((∑ j, β j) - 1) := hmonod (Nat.zero_le _)
  have hq1 := regQuadMomentEnv_le_of_order d hε (q0 := q0) (C_W := C_W) (M := S0) hT hCW hS0
    hmonod hnnd β
  have hq2 := regQuadMomentEnv_le_of_order d hε (q0 := q0) (C_W := C_W) (M := Shd 0) hT hCW
    (hnnd 0) hmono hnn β
  have hbgnn : (0 : ℝ)
      ≤ shearEnvConst d hε q0 T * (C_W * ((1 + ((∑ j, β j : ℕ) : ℝ)) * Sf0 (∑ j, β j))) := by
    have h1 : (0 : ℝ) ≤ 1 + ((∑ j, β j : ℕ) : ℝ) := by positivity
    exact mul_nonneg hE (mul_nonneg hCW (mul_nonneg h1 (hSf0 _)))
  have hq2nn : (0 : ℝ) ≤ shearEnvConst d hε q0 T
      * (C_W * (dtTopConst T ε * Sh (∑ j, β j)
          + quadLowConst d T ε (∑ j, β j) * Sh ((∑ j, β j) - 1))) := by
    have hK : (0 : ℝ) ≤ dtTopConst T ε := dtTopConst_nonneg hε hT
    have hq : (0 : ℝ) ≤ quadLowConst d T ε (∑ j, β j) := quadLowConst_nonneg d hε hT _
    exact mul_nonneg hE (mul_nonneg hCW
      (add_nonneg (mul_nonneg hK (hnn _)) (mul_nonneg hq (hnn _))))
  rw [rhsMomentLipConst, rhsMomentTop, rhsMomentLipLow, hd0]
  nlinarith [hq1, hq2, hlow, hbgnn, hq2nn, hnnd 0, hnnd ((∑ j, β j) - 1)]

/-! ## The difference budget -/

/-- **The order-indexed difference budget.**

A second plain `Nat.rec` on the total order beside `Limit.momentBudget`, with the same `max`
construction and therefore the same two free facts (monotone, nonnegative). Its three arms are
exactly the three things the contraction needs at order `n + 1`:

* it dominates the previous order (monotonicity, which is what lets `Ŝ_δ(0)` be sent to
  `Ŝ_δ(n − 1)` in `Limit.rhsMomentLipConst_le_of_order`);
* it dominates `r · Bmom(n + 1)`, which is the **first increment** `a^{(1)} − a^{(0)}`;
* it dominates `4 · r · LipLow(n + 1) · Ŝ_δ(n)`, which is the **recursion step**: with
  `r · Top ≤ 1/2` from `htop`, that is exactly the headroom needed for a ratio `3/4`.

Faithfulness: exact (a definition). -/
def diffBudget (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 r T C_W S0 D0 : ℝ) (Sf0 Sh : ℕ → ℝ) : ℕ → ℝ
  | 0 => D0
  | n + 1 =>
      max (max (diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n)
        (r * rhsMomentBound d hε q0 T C_W S0 Sf0 Sh (n + 1)))
        (4 * r * rhsMomentLipLow d hε q0 T C_W S0 Sf0 Sh (n + 1)
          * diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n)

variable {ε : ℝ}

@[simp]
theorem diffBudget_zero (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 D0 : ℝ) (Sf0 Sh : ℕ → ℝ) :
    diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh 0 = D0 := rfl

theorem diffBudget_succ (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 D0 : ℝ) (Sf0 Sh : ℕ → ℝ) (n : ℕ) :
    diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh (n + 1)
      = max (max (diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n)
        (r * rhsMomentBound d hε q0 T C_W S0 Sf0 Sh (n + 1)))
        (4 * r * rhsMomentLipLow d hε q0 T C_W S0 Sf0 Sh (n + 1)
          * diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n) := rfl

/-- Monotone by construction, from the `max`. No hypothesis at all. -/
theorem diffBudget_monotone (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 D0 : ℝ) (Sf0 Sh : ℕ → ℝ) :
    Monotone (diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [diffBudget_succ]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem diffBudget_nonneg (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 : ℝ) {D0 : ℝ} (Sf0 Sh : ℕ → ℝ)
    (hD0 : 0 ≤ D0) (n : ℕ) : 0 ≤ diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n := by
  have h := diffBudget_monotone d hε q0 r T C_W S0 D0 Sf0 Sh (Nat.zero_le n)
  rw [diffBudget_zero] at h
  linarith

/-- **The first-increment arm**, at every order: `r · Bmom(n) ≤ Ŝ_δ(n)`. At `n = 0` it is the
hypothesis `hD0`, which the setup-level instance discharges by seeding at a `max`. -/
theorem diffBudget_first (d : ℕ) (hε : 0 < ε) {q0 r T C_W S0 D0 : ℝ} {Sf0 Sh : ℕ → ℝ}
    (hD0 : r * rhsMomentBound d hε q0 T C_W S0 Sf0 Sh 0 ≤ D0) (n : ℕ) :
    r * rhsMomentBound d hε q0 T C_W S0 Sf0 Sh n
      ≤ diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n := by
  cases n with
  | zero => simpa using hD0
  | succ n =>
      rw [diffBudget_succ]
      exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- **The recursion arm**: `4·r·LipLow(n+1)·Ŝ_δ(n) ≤ Ŝ_δ(n+1)`. Stated only at a successor,
because at order `0` the recursion does not descend — see the module docstring. -/
theorem diffBudget_step (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 D0 : ℝ) (Sf0 Sh : ℕ → ℝ) (n : ℕ) :
    4 * r * rhsMomentLipLow d hε q0 T C_W S0 Sf0 Sh (n + 1)
        * diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh n
      ≤ diffBudget d hε q0 r T C_W S0 D0 Sf0 Sh (n + 1) := by
  rw [diffBudget_succ]
  exact le_max_right _ _

/-! ## The graded contraction -/

section Graded

variable {q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin L : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

namespace PicardSetupHi

/-- The graded difference budget generated by the setup: `Limit.diffBudget` at the setup's own
parameters, seeded at the **larger** of the landed order-`0` increment constant `C_ball·r` and the
first graded increment `r·Bmom(0)`. -/
def diffBudget (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) : ℕ → ℝ :=
  Limit.diffBudget d P.hbase.hε q0 r T C_W S0
    (max (P.hbase.ballConst * r) (r * P.rhsBound 0)) Sf0 P.budget

theorem diffBudget_nonneg (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (n : ℕ) : 0 ≤ P.diffBudget n :=
  Limit.diffBudget_nonneg d P.hbase.hε q0 r T C_W S0 Sf0 P.budget
    (le_max_of_le_left (mul_nonneg P.hbase.ballConst_nonneg P.hbase.hr)) n

theorem diffBudget_monotone (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) :
    Monotone P.diffBudget :=
  Limit.diffBudget_monotone d P.hbase.hε q0 r T C_W S0 _ Sf0 P.budget

theorem diffBudget_first (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (n : ℕ) : r * P.rhsBound n ≤ P.diffBudget n :=
  Limit.diffBudget_first d P.hbase.hε (le_max_right _ _) n

theorem ballConst_mul_le_diffBudget
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    P.hbase.ballConst * r ≤ P.diffBudget n :=
  le_trans (le_max_left _ _) (P.diffBudget_monotone (Nat.zero_le n))

end PicardSetupHi

/-- **The Lipschitz envelope of the graded Duhamel integrand between two iterates.**

Item 11 (`Limit.envBound_regProfileRhs_sub`) at the graded class's data, then the collapse
`Limit.rhsMomentLipConst_le_of_order`.

Faithfulness: exact (helper). -/
theorem envBound_regProfileRhs_momentOf_sub
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    {c c' : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 P.budget L t0 r c)
    (hc' : RegIterHi q0 P.budget L t0 r c') {Sd : ℕ → ℝ} (hSdmono : Monotone Sd)
    (hSdnn : ∀ n, 0 ≤ Sd n) {s : ℝ} (hs : s ∈ Set.Icc (t0 - r) (t0 + r))
    (hdiff : ∀ β : Fin d → ℕ,
      EnvBound q0 (Sd (∑ j, β j)) (fun k η => momentOf c s β k η - momentOf c' s β k η))
    (β : Fin d → ℕ) :
    EnvBound q0
      (rhsMomentTop d P.hbase.hε q0 T C_W S0 * Sd (∑ j, β j)
        + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, β j)
            * Sd ((∑ j, β j) - 1))
      (fun k η => regProfileRhs ε W f0 s (momentOf c s) β k η
        - regProfileRhs ε W f0 s (momentOf c' s) β k η) := by
  have hsT : |s| ≤ T := abs_le_of_mem_window P.hbase.hwin hs
  have hb0 : EnvBound q0 S0 (momentOf c s 0) := by
    have h := hc.henv s hs 0
    rw [MomentData.sum_zero_multiIndex d, P.budget_zero] at h
    exact h
  have hRd0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * Sd ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (hSdnn _)
  have hRd : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => Sd (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * Sd ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d hSdmono hSdnn γ i hi
  have hRp0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (P.budget_nonneg _)
  have hRp : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => P.budget (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d P.budget_monotone P.budget_nonneg γ i hi
  have hlip := envBound_regProfileRhs_sub (t := s) (T := T) (S0 := S0) P.hbase.hε P.hbase.hq0
    hsT P.hbase.hCW P.hbase.hgam W P.hbase.hW P.hdata.hf0mono P.hdata.hf0env hb0
    (hc'.henv s hs) hdiff (fun k => hc.aemeas hs 0 k) (fun k => hc'.aemeas hs 0 k)
    hRd0 hRd hRp0 hRp β
  refine hlip.mono ?_
  exact rhsMomentLipConst_le_of_order d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
    P.hdata.sf0_nonneg P.budget_monotone P.budget_nonneg hSdmono hSdnn β

/-- **Blueprint item 30 — the graded Picard increments contract, at every velocity-moment order.**

    ⟨k,η⟩^{q0} ‖∂_η^β(a^{(i+1)}(t) − a^{(i)}(t))(k,η)‖ ≤ Ŝ_δ(|β|) · (3/4)^i .

Induction on the iterate index, uniformly in the multi-index. At `i = 0` the increment is the first
Duhamel integral (item 26 at the constant seed, whose moments are the datum), bounded by
`r·Bmom(|β|)`, which is `Limit.diffBudget`'s first arm. At `i + 1` the increment is the integral of
the *difference* of the vector field, contracted by `Limit.envBound_regProfileRhs_momentOf_sub` and
multiplied by `|t − t0| ≤ r`; at total order `0` the step is instead the landed
`Limit.picardIterZero_diff_env`, whose ratio `P.hbase.theta ≤ 1/2` is below `3/4`.

See the module docstring for risk R-A4 and the constant `3/4`.

Faithfulness: exact, with the disclosed change of ratio (blueprint item 30's per-order
`thetaMom n` is replaced by the constant `3/4`, its pre-approved repair). -/
theorem envBound_momentOf_picardIterZero_diff
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (β : Fin d → ℕ) :
    EnvBound q0 (P.diffBudget (∑ j, β j) * (3 / 4 : ℝ) ^ i)
      (fun k η => momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) t β k η
        - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) t β k η) := by
  suffices h : ∀ (i : ℕ) (u : ℝ), u ∈ Set.Icc (t0 - r) (t0 + r) → ∀ γ : Fin d → ℕ,
      EnvBound q0 (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
        (fun k η => momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u γ k η
          - momentOf (picardIterZero ε W f0 t0 (f_in 0) i) u γ k η) from h i t ht β
  clear ht β
  intro i
  induction i with
  | zero =>
      intro u hu γ
      have hcls := picardIterZero_mem_classHi P 0
      have hmom : ∀ (v : ℝ) (δ : Fin d → ℕ),
          momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) v δ = f_in δ := fun v δ =>
        momentOf_const_of_isVelocityMomentFamily P.hdata.hinvel v δ
      intro k η
      have hval : momentOf (picardIterZero ε W f0 t0 (f_in 0) 1) u γ k η
            - momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) u γ k η
          = ∫ s in t0..u,
              regProfileRhs ε W f0 s (momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) s) γ k η := by
        rw [picardIterZero_succ, momentOf_duhamelMapZero P hcls hu γ k η, hmom u γ]
        ring
      have hint : mixedBracket k η ^ q0
          * ‖∫ s in t0..u,
              regProfileRhs ε W f0 s (momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) s) γ k η‖
          ≤ P.rhsBound (∑ j, γ j) * |u - t0| :=
        envBound_intervalIntegral
          (F := fun s => regProfileRhs ε W f0 s
            (momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) s) γ)
          (fun s hs => RegIterHi.envBound_regProfileRhs_momentOf P hcls
            (uIoc_subset_window P.hbase.hr hu hs) γ) k η
      have helap : |u - t0| ≤ r := abs_sub_base_le_of_mem_window hu
      have hB0 : (0 : ℝ) ≤ P.rhsBound (∑ j, γ j) := P.rhsBound_nonneg _
      have hmono : P.rhsBound (∑ j, γ j) * |u - t0| ≤ r * P.rhsBound (∑ j, γ j) := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left helap hB0
      have hfirst : r * P.rhsBound (∑ j, γ j) ≤ P.diffBudget (∑ j, γ j) := P.diffBudget_first _
      change mixedBracket k η ^ q0
          * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) 1) u γ k η
              - momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) u γ k η‖
        ≤ P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ 0
      rw [hval, pow_zero, mul_one]
      linarith
  | succ i ih =>
      intro u hu γ
      rcases Nat.eq_zero_or_pos (∑ j, γ j) with hγ0 | hγpos
      · -- total order zero: the landed contraction, at ratio `theta` below `3/4`
        have hzeroγ : γ = 0 := by
          funext j
          exact Finset.sum_eq_zero_iff.mp hγ0 j (Finset.mem_univ j)
        subst hzeroγ
        have hland := picardIterZero_diff_env P.hbase (i + 1) hu
        intro k η
        have hval : momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1)) u 0 k η
              - momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u 0 k η
            = (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1) u
                - picardIterZero ε W f0 t0 (f_in 0) (i + 1) u) k η := by
          rw [momentOf_zero, momentOf_zero]
          rfl
        have hth : P.hbase.theta ^ (i + 1) ≤ (3 / 4 : ℝ) ^ (i + 1) :=
          pow_le_pow_left₀ P.hbase.theta_nonneg
            (le_trans P.hbase.theta_le_half (by norm_num)) _
        have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (i + 1) := by positivity
        have hbr : (0 : ℝ) ≤ P.hbase.ballConst * r :=
          mul_nonneg P.hbase.ballConst_nonneg P.hbase.hr
        have h1 : P.hbase.ballConst * r * P.hbase.theta ^ (i + 1)
            ≤ P.hbase.ballConst * r * (3 / 4 : ℝ) ^ (i + 1) :=
          mul_le_mul_of_nonneg_left hth hbr
        have h2 : P.hbase.ballConst * r * (3 / 4 : ℝ) ^ (i + 1)
            ≤ P.diffBudget (∑ j, (0 : Fin d → ℕ) j) * (3 / 4 : ℝ) ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (P.ballConst_mul_le_diffBudget _) hpow
        change mixedBracket k η ^ q0
            * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1)) u 0 k η
                - momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u 0 k η‖
          ≤ P.diffBudget (∑ j, (0 : Fin d → ℕ) j) * (3 / 4 : ℝ) ^ (i + 1)
        rw [hval]
        exact le_trans (hland k η) (by linarith)
      · -- positive total order: the recursion descends
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (∑ j, γ j) = m + 1 := ⟨(∑ j, γ j) - 1, by omega⟩
        have hclsi := picardIterZero_mem_classHi P (i + 1)
        have hclsi' := picardIterZero_mem_classHi P i
        have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ i := by positivity
        have hSdnn : ∀ n : ℕ, 0 ≤ P.diffBudget n * (3 / 4 : ℝ) ^ i := fun n =>
          mul_nonneg (P.diffBudget_nonneg n) hpow
        have hSdmono : Monotone (fun n : ℕ => P.diffBudget n * (3 / 4 : ℝ) ^ i) :=
          fun a b hab => mul_le_mul_of_nonneg_right (P.diffBudget_monotone hab) hpow
        have hLb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0
            (rhsMomentTop d P.hbase.hε q0 T C_W S0 * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
              + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                  * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i))
            (fun k η => regProfileRhs ε W f0 s
                (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) s) γ k η
              - regProfileRhs ε W f0 s
                (momentOf (picardIterZero ε W f0 t0 (f_in 0) i) s) γ k η) := fun s hs =>
          envBound_regProfileRhs_momentOf_sub P hclsi hclsi'
            (Sd := fun n => P.diffBudget n * (3 / 4 : ℝ) ^ i) hSdmono hSdnn hs
            (fun δ => ih s hs δ) γ
        intro k η
        have hval : momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1)) u γ k η
              - momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u γ k η
            = ∫ s in t0..u,
                (regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) s) γ k η
                  - regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) i) s) γ k η) := by
          -- `picardIterZero (i+2) = duhamelMapZero … (picardIterZero (i+1))` by `rfl`, so item 26
          -- is quoted at each level directly; rewriting by `picardIterZero_succ` first would
          -- unfold **both** levels and leave item 26 inapplicable.
          have e1 : momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1)) u γ k η
              = f_in γ k η + ∫ s in t0..u,
                  regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) s) γ k η :=
            momentOf_duhamelMapZero P hclsi hu γ k η
          have e2 : momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u γ k η
              = f_in γ k η + ∫ s in t0..u,
                  regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) i) s) γ k η :=
            momentOf_duhamelMapZero P hclsi' hu γ k η
          rw [e1, e2,
            intervalIntegral.integral_sub
              (RegIterHi.intervalIntegrable_regProfileRhs_momentOf P.hbase.hε P.hbase.hq0
                P.hbase.hr W hclsi P.hdata.hf0contAll γ k η hu)
              (RegIterHi.intervalIntegrable_regProfileRhs_momentOf P.hbase.hε P.hbase.hq0
                P.hbase.hr W hclsi' P.hdata.hf0contAll γ k η hu)]
          ring
        have hint : mixedBracket k η ^ q0
            * ‖∫ s in t0..u,
                (regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) s) γ k η
                  - regProfileRhs ε W f0 s
                    (momentOf (picardIterZero ε W f0 t0 (f_in 0) i) s) γ k η)‖
            ≤ (rhsMomentTop d P.hbase.hε q0 T C_W S0
                  * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
                + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                    * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i)) * |u - t0| :=
          envBound_intervalIntegral
            (F := fun s => fun k η => regProfileRhs ε W f0 s
                (momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) s) γ k η
              - regProfileRhs ε W f0 s
                (momentOf (picardIterZero ε W f0 t0 (f_in 0) i) s) γ k η)
            (fun s hs => hLb s (uIoc_subset_window P.hbase.hr hu hs)) k η
        have helap : |u - t0| ≤ r := abs_sub_base_le_of_mem_window hu
        have hTopnn : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0 :=
          rhsMomentTop_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
        have hLownn : (0 : ℝ)
            ≤ rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j) :=
          rhsMomentLipLow_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
            P.hdata.sf0_nonneg P.budget_nonneg _
        have hDnn : (0 : ℝ) ≤ P.diffBudget (∑ j, γ j) := P.diffBudget_nonneg _
        have hDnn' : (0 : ℝ) ≤ P.diffBudget ((∑ j, γ j) - 1) := P.diffBudget_nonneg _
        have hstep : 4 * r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
              * P.diffBudget ((∑ j, γ j) - 1)
            ≤ P.diffBudget (∑ j, γ j) := by
          have h := Limit.diffBudget_step d P.hbase.hε q0 r T C_W S0
            (max (P.hbase.ballConst * r) (r * P.rhsBound 0)) Sf0 P.budget m
          rw [hm]
          simpa [PicardSetupHi.diffBudget] using h
        have hstep' : r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
              * P.diffBudget ((∑ j, γ j) - 1)
            ≤ 1 / 4 * P.diffBudget (∑ j, γ j) := by
          have hass : 4 * (r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                * P.diffBudget ((∑ j, γ j) - 1))
              = 4 * r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                * P.diffBudget ((∑ j, γ j) - 1) := by ring
          linarith [hstep, hass]
        have htop' : r * rhsMomentTop d P.hbase.hε q0 T C_W S0 * P.diffBudget (∑ j, γ j)
            ≤ 1 / 2 * P.diffBudget (∑ j, γ j) :=
          mul_le_mul_of_nonneg_right P.htop hDnn
        have hbrnn : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0
              * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
            + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i) :=
          add_nonneg (mul_nonneg hTopnn (hSdnn _)) (mul_nonneg hLownn (hSdnn _))
        have hcoarse : (rhsMomentTop d P.hbase.hε q0 T C_W S0
                * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
              + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                  * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i)) * |u - t0|
            ≤ (rhsMomentTop d P.hbase.hε q0 T C_W S0
                * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
              + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                  * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i)) * r :=
          mul_le_mul_of_nonneg_left helap hbrnn
        have hfold : (rhsMomentTop d P.hbase.hε q0 T C_W S0
                * (P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i)
              + rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                  * (P.diffBudget ((∑ j, γ j) - 1) * (3 / 4 : ℝ) ^ i)) * r
            = (r * rhsMomentTop d P.hbase.hε q0 T C_W S0 * P.diffBudget (∑ j, γ j)
                + r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                    * P.diffBudget ((∑ j, γ j) - 1)) * (3 / 4 : ℝ) ^ i := by ring
        have hsum : r * rhsMomentTop d P.hbase.hε q0 T C_W S0 * P.diffBudget (∑ j, γ j)
              + r * rhsMomentLipLow d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, γ j)
                  * P.diffBudget ((∑ j, γ j) - 1)
            ≤ 3 / 4 * P.diffBudget (∑ j, γ j) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hsum hpow
        have hrw : 3 / 4 * P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ i
            = P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ (i + 1) := by
          rw [pow_succ]
          ring
        change mixedBracket k η ^ q0
            * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1 + 1)) u γ k η
                - momentOf (picardIterZero ε W f0 t0 (f_in 0) (i + 1)) u γ k η‖
          ≤ P.diffBudget (∑ j, γ j) * (3 / 4 : ℝ) ^ (i + 1)
        rw [hval]
        linarith [hint, hcoarse, hfold, hmul, hrw]

end Graded

end

end Limit

end LandauDamping
