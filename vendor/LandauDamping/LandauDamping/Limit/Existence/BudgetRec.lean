import LandauDamping.Limit.Existence.Budget

/-!
# P20b Layer I3, part 2 — the graded budget, and "one horizon serves every order"

Blueprint items 16 and 17. `Limit/Existence/Budget.lean` collapsed the per-order envelope constant
of `eq:reg-profile`'s right-hand side to

    Top · Ŝ(n) + Low(n) · Ŝ(n − 1) ,

with `Limit.rhsMomentTop` **independent of the order**. This file builds the budget `Ŝ` that closes
that inequality at every order simultaneously, and proves it does.

## Why a plain `Nat.rec` suffices (blueprint §0.3)

The collapse reads only **one** previous value, so the budget is a structural recursion on the total
order — no well-founded recursion over `Fin d → ℕ`, no factorial or Gevrey-algebra ansatz. Taking a
`max` with the previous value makes it monotone by construction, which is what
`Limit.sepsMomentEnv_le_of_order` consumes on the way back in; taking the factor `2` leaves exactly
half of each level free for the top-order term, which is what `htop` fills.

## The one smallness condition, and its role (blueprint §0.4, §2)

`Limit.momentBudget_ball` needs `r · Top ≤ 1/2` and nothing else about the order. That is the whole
content of "one horizon serves every order": `Low(n)` may grow as fast as it likes — the recursion
absorbs it into `Ŝ(n+1)` — but a single `r` beating `Top(n)` at every `n` is possible only because
`Top` does not depend on `n`.

⚠ **Role separation (blueprint §2, the one convention a green build cannot check).** In this file
the **elapsed** radius `r` appears only as a *factor multiplying* a constant (it is what the
Duhamel integral contributes, `Limit.envBound_intervalIntegral`'s `B · |t − t0| ≤ B · r`), and the
**absolute** horizon `T` appears only *inside* `Limit.rhsMomentTop` / `Limit.rhsMomentLow` (the
shear is non-autonomous, so its constants are evaluated at `|s| ≤ T`). Writing `T` in a factor
slot would be *stronger* than needed, would compile, and would silently reintroduce P20a §0.1's
`2T` collapse. Both `htop` and `hzero` below have the shape "absolute constant × elapsed factor",
exactly as the landed `Limit.PicardSetup.hball` / `hcontr` do.

## Divergences from the blueprint's item text, disclosed

Item 17's `hzero` is stated here as the order-`0` instance of the conclusion,

    Sin 0 + r · (Top · S₀ + Low 0 · S₀) ≤ S₀ ,

rather than as the blueprint's `Sin 0 + r · rhsEnvConst d hε q0 T C_W (Sf0 0) S₀ ≤ S₀`. **The
blueprint's form does not imply the base case and the theorem is false with it.** The reason is
blueprint §0.4 itself: the graded top constant carries the extra factor `jbr T` that the landed
order-`0` constant `Limit.rhsEnvConst` does not (the price of
`Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le`'s `γ ≠ 0` branch, invisible at order zero), and
the graded low constant carries `Limit.quadLowConst 0` on top of the background term; so
`rhsEnvConst d hε q0 T C_W (Sf0 0) S₀ < (Top + Low 0) · S₀` in general and the landed `hball` is
strictly too weak to serve as the base case. The present `hzero` is the *literal* `n = 0` case of
the conclusion, which is what the blueprint's sketch says it is ("`n = 0` is `hzero`"); it is
discharged downstream exactly as `hball` is, by shrinking the elapsed radius `r`. This makes item
17's hypothesis stronger, hence the theorem weaker than the blueprint's text; no source label is
attached to the item, so no `alignment:` row changes.

Item 17's `hSin`, `hSf0` and `hr` are also omitted: the induction uses none of them, and only
`0 ≤ S₀` is needed (through `Limit.momentBudget_nonneg`). Dropping an unused hypothesis strengthens
the statement.

## Interval and regime

Every `d`, every `0 < ε`, every `q0`, every `0 ≤ S₀`, every real elapsed radius `r` and absolute
horizon `T` — the two smallness hypotheses carry all the restriction there is. The budget itself is
total: `momentBudget … n` is defined for every `n`, with no smallness at all.

## Source

The budget is a construct of the existence proof and carries no source label. `IntakeTex/P08_*`:
`eq:P08-Gamma`, `eq:P08-symbol-pays` for the constants it is built from.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 16 — the graded budget -/

/-- **Blueprint item 16 — the order-indexed envelope budget.**

    Ŝ(0)   = S₀
    Ŝ(n+1) = max (Ŝ n) (2 · (S_in(n+1) + r · Low(n+1) · Ŝ n))

A plain structural recursion reading **one** previous value, which is all the collapse of
`Limit/Existence/Budget.lean` needs (blueprint §0.3). Two design choices carry the whole proof of
`Limit.momentBudget_ball`:

* the `max` with the previous value makes `Ŝ` monotone *by construction* — no growth estimate on
  `Low` is ever needed;
* the factor `2` leaves half of `Ŝ(n+1)` unspent, and `htop : r · Top ≤ 1/2` fills exactly that
  half — which is why one elapsed radius serves every order.

**Role check (blueprint §2):** the `r` is the **elapsed** factor the Duhamel integral contributes;
the `T` inside `Limit.rhsMomentLow` is **absolute** and must not become `r`.

Faithfulness: exact (a definition). -/
def momentBudget (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 r T C_W S0 : ℝ) (Sf0 Sin : ℕ → ℝ) : ℕ → ℝ
  | 0 => S0
  | n + 1 =>
      max (momentBudget d hε q0 r T C_W S0 Sf0 Sin n)
        (2 * (Sin (n + 1)
          + r * rhsMomentLow d hε q0 T C_W S0 Sf0 (n + 1)
              * momentBudget d hε q0 r T C_W S0 Sf0 Sin n))

variable {ε : ℝ}

/-- The budget starts at the ball radius. Faithfulness: exact (helper). -/
@[simp]
theorem momentBudget_zero (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 : ℝ) (Sf0 Sin : ℕ → ℝ) :
    momentBudget d hε q0 r T C_W S0 Sf0 Sin 0 = S0 := rfl

/-- One step of the recursion, named so that no proof below unfolds the definition.

Faithfulness: exact (helper). -/
theorem momentBudget_succ (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 : ℝ) (Sf0 Sin : ℕ → ℝ) (n : ℕ) :
    momentBudget d hε q0 r T C_W S0 Sf0 Sin (n + 1)
      = max (momentBudget d hε q0 r T C_W S0 Sf0 Sin n)
        (2 * (Sin (n + 1)
          + r * rhsMomentLow d hε q0 T C_W S0 Sf0 (n + 1)
              * momentBudget d hε q0 r T C_W S0 Sf0 Sin n)) := rfl

/-- **The budget is monotone — by construction, from the `max`.** No hypothesis at all: this is why
the recursion was written with a `max` rather than as a sharp bound.

Faithfulness: exact (helper). -/
theorem momentBudget_monotone (d : ℕ) (hε : 0 < ε) (q0 r T C_W S0 : ℝ) (Sf0 Sin : ℕ → ℝ) :
    Monotone (momentBudget d hε q0 r T C_W S0 Sf0 Sin) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [momentBudget_succ]
  exact le_max_left _ _

/-- **The budget is nonnegative**, from `0 ≤ S₀` alone: every later value dominates `S₀` by
monotonicity.

Faithfulness: exact (helper). -/
theorem momentBudget_nonneg (d : ℕ) (hε : 0 < ε) (q0 r T C_W : ℝ) {S0 : ℝ} (Sf0 Sin : ℕ → ℝ)
    (hS0 : 0 ≤ S0) (n : ℕ) : 0 ≤ momentBudget d hε q0 r T C_W S0 Sf0 Sin n := by
  have h := momentBudget_monotone d hε q0 r T C_W S0 Sf0 Sin (Nat.zero_le n)
  rw [momentBudget_zero] at h
  linarith

/-! ## Item 17 — one horizon serves every order -/

/-- **Blueprint item 17 — the graded ball inequality, at every order, on one elapsed radius.**

    S_in(n) + r · (Top · Ŝ(n) + Low(n) · Ŝ(n − 1)) ≤ Ŝ(n)   for every `n`,

from the single order-independent smallness condition `htop : r · Top ≤ 1/2` plus the order-`0`
instance `hzero`. **This is the whole content of "one horizon serves every order."**

The step is two halves of `Ŝ(n+1)`:

* the recursion gives `2·(S_in(n+1) + r·Low(n+1)·Ŝ(n)) ≤ Ŝ(n+1)`, i.e. the datum and the
  lower-order term together spend at most half;
* `htop` gives `r·Top·Ŝ(n+1) ≤ Ŝ(n+1)/2`, and this is where `Top`'s independence of the order is
  spent — a single `r` cannot beat a growing `Top(n)`.

Under the base-time generalization (GATE P20b-E branch (E-i)) this says something sharper than its
pre-P20a form: the smallness is on the **elapsed** radius at a **fixed absolute** horizon `T`, so
one budget serves every order *and* every base time sharing `T` — which is what
`Limit.PicardSetup.mono_radius` makes usable.

**Role check (blueprint §2, risk R-A0):** `htop` and `hzero` both read "absolute constant × elapsed
factor `r`". Writing `T` in either factor slot gives a stronger-than-needed condition that still
compiles and silently reintroduces P20a §0.1's `2T` collapse.

Faithfulness: exact, with `hzero` stated as the literal order-`0` case of the conclusion rather than
in terms of the landed order-`0` constant `Limit.rhsEnvConst` — see the module docstring's disclosed
divergence, and blueprint §0.4 for why the two differ. -/
theorem momentBudget_ball (d : ℕ) (hε : 0 < ε) {q0 r T C_W S0 : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hS0 : 0 ≤ S0)
    (htop : r * rhsMomentTop d hε q0 T C_W S0 ≤ 1 / 2)
    (hzero : Sin 0 + r * (rhsMomentTop d hε q0 T C_W S0 * S0
        + rhsMomentLow d hε q0 T C_W S0 Sf0 0 * S0) ≤ S0)
    (n : ℕ) :
    Sin n + r * (rhsMomentTop d hε q0 T C_W S0 * momentBudget d hε q0 r T C_W S0 Sf0 Sin n
        + rhsMomentLow d hε q0 T C_W S0 Sf0 n
            * momentBudget d hε q0 r T C_W S0 Sf0 Sin (n - 1))
      ≤ momentBudget d hε q0 r T C_W S0 Sf0 Sin n := by
  cases n with
  | zero => simpa using hzero
  | succ n =>
      have hnn : (0 : ℝ) ≤ momentBudget d hε q0 r T C_W S0 Sf0 Sin (n + 1) :=
        momentBudget_nonneg d hε q0 r T C_W Sf0 Sin hS0 (n + 1)
      -- half of the level is left free by the recursion's factor `2`
      have hhalf : 2 * (Sin (n + 1)
            + r * rhsMomentLow d hε q0 T C_W S0 Sf0 (n + 1)
                * momentBudget d hε q0 r T C_W S0 Sf0 Sin n)
          ≤ momentBudget d hε q0 r T C_W S0 Sf0 Sin (n + 1) := by
        rw [momentBudget_succ]
        exact le_max_right _ _
      -- and `htop` fills exactly that half, because `Top` does not depend on the order
      have htophalf : r * rhsMomentTop d hε q0 T C_W S0
            * momentBudget d hε q0 r T C_W S0 Sf0 Sin (n + 1)
          ≤ 1 / 2 * momentBudget d hε q0 r T C_W S0 Sf0 Sin (n + 1) :=
        mul_le_mul_of_nonneg_right htop hnn
      have hidx : (n + 1) - 1 = n := Nat.succ_sub_one n
      rw [hidx]
      nlinarith [hhalf, htophalf]

end

end Limit

end LandauDamping
