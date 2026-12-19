import Mathlib
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities

/-!
# One-dimensional Gevrey/polynomial-versus-exponential suprema (P10 Layer B.1)

Two elementary one-variable `Real.rpow` inequalities, both with **closed-form constants**, that
P10's kernel majorization spends against the resolvent's exponential decay:

* `GevreyScalarInequalities.supGevrey c mu s = c(1-s)(cs/mu)^{s/(1-s)}` is the exact supremum of
  `x ↦ c·x^s - mu·x` on `[0,∞)` for `c, mu > 0` and `s ∈ (0,1)` (`lem:P10-sup-gevrey`,
  `eq:P10-sup-gevrey`), and `exp_gevrey_mul_exp_neg_le` is the inequality form
  `e^{c x^s}e^{-2mu x} ≤ e^{Λ}e^{-mu x}` (`eq:P10-sup-gevrey-use`) that the majorization uses.
* `GevreyScalarInequalities.polyExpSupConst p beta = max 1 ((p/beta)^p e^{beta-p})` **bounds**
  `sup_{x≥0}(1+x)^p e^{-beta x}` (`lem:P10-sup-poly`, `eq:P10-sup-poly`).

## Two things the source is careful about, and so is this file

**`polyExpSupConst` is not the supremum.** `rem:P10-P-not-sup`: for `p < beta` the true supremum
is `1` while `(p/beta)^p e^{beta-p} > 1` (at `p = 1`, `beta = 2` the values are `1` and
`e/2 ≈ 1.36`; at `p = 0` they are `1` and `e^beta`). Only the *inequality* `polyExpSup_le` is
stated and only the inequality is ever used, so the constants `C₁`, `C₂` of `eq:P10-C1C2` — and
hence `C₀` and `C_res` — are explicit **upper bounds**, never sharp constants. No later packet may
quote them as sharp.

**The `c > 0` of `lem:P10-sup-gevrey` versus the `λ̄ ≥ 0` of `ass:P10-lambda`.** The source's
`lem:P10-kernel-major` step (1) applies `lem:P10-sup-gevrey` at `c = λ̄ = λ(0)`, but
`ass:P10-lambda` only gives `λ̄ < ∞` and `λ ≥ 0`, so `λ̄ = 0` is permitted while
`lem:P10-sup-gevrey` requires `c > 0`. The repair is the split used here: the *upper-bound half*
`rpow_mul_le_add_supGevrey` is proved for `c ≥ 0` (at `c = 0` both `supGevrey` and the left side
degenerate correctly), `isGreatest_supGevrey` keeps the source's `c > 0` because attainment needs
it, and the only consumer downstream is `exp_gevrey_mul_exp_neg_le`, stated at `c ≥ 0`.

## Route

Neither proof uses calculus. Both are tangent-line bounds obtained from the two-point weighted
AM–GM inequality `Real.geom_mean_le_arith_mean2_weighted`, resp. from `Real.log_le_sub_one_of_pos`,
at the *optimal* tangency point — which is what makes the constants come out in the source's exact
closed form rather than with an unnamed multiplier.

## Placement

Namespace `GevreyScalarInequalities`, matching `AnalysisBase/FunctionSpaces/`'s file of the same
name: these are pure one-dimensional `rpow` inequalities with no Landau-damping content, and they
are earmarked for promotion to the base library (`_formalization/deferrals.yaml#PROM-P10-scalars`).
Writing them in the destination namespace makes that move textual — per
`_formalization/run_acceleration.md` §1.3 a promotion cannot be staged in two commits, so it is
budgeted as one cross-repo unit and not attempted here.
-/

namespace GevreyScalarInequalities

/-! ## The Gevrey-versus-exponential supremum (`lem:P10-sup-gevrey`) -/

/-- **`eq:P10-sup-gevrey`, the closed form** `Λ(c,μ,s) = c(1-s)(cs/μ)^{s/(1-s)}`. Real powers are
`Real.rpow` throughout. Regime: the constant is *named* for all real `c, μ, s`; it equals the
supremum of `x ↦ c x^s - μ x` on `[0,∞)` exactly when `0 < c`, `0 < μ`, `0 < s < 1`
(`isGreatest_supGevrey`), and it is a valid upper bound already for `c ≥ 0`
(`rpow_mul_le_add_supGevrey`). -/
noncomputable def supGevrey (c mu s : ℝ) : ℝ := c * (1 - s) * (c * s / mu) ^ (s / (1 - s))

theorem supGevrey_def (c mu s : ℝ) :
    supGevrey c mu s = c * (1 - s) * (c * s / mu) ^ (s / (1 - s)) := rfl

/-- `Λ(0,μ,s) = 0`: the degenerate value at `c = 0`, which is what makes the split of
`lem:P10-sup-gevrey` into `isGreatest_supGevrey` (`c > 0`) and `rpow_mul_le_add_supGevrey`
(`c ≥ 0`) close the gap in `lem:P10-kernel-major` step (1). -/
@[simp] theorem supGevrey_zero (mu s : ℝ) : supGevrey 0 mu s = 0 := by
  simp [supGevrey]

/-- `Λ(c,μ,s) ≥ 0` for `c ≥ 0`, `0 ≤ s ≤ 1`, `0 ≤ μ`: a product of three nonnegative factors
(the `rpow` base `cs/μ` is nonnegative). Consumed wherever `e^{Λ}` is compared with `1`. -/
theorem supGevrey_nonneg {c mu s : ℝ} (hc : 0 ≤ c) (hmu : 0 ≤ mu) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ supGevrey c mu s := by
  have hbase : (0 : ℝ) ≤ c * s / mu := div_nonneg (mul_nonneg hc hs0) hmu
  exact mul_nonneg (mul_nonneg hc (by linarith)) (Real.rpow_nonneg hbase _)

/-- **The tangent-line/AM–GM core.** For `θ > 0`, `x ≥ 0` and `0 < s < 1`,
`x^s ≤ s·(x/θ) + (1-s)·θ^{s/(1-s)}`, i.e. the concave power lies below its tangent at the point
where the two weighted AM–GM factors balance. Taking `θ = cs/μ` turns this into
`rpow_mul_le_add_supGevrey` with the source's exact constant. -/
theorem rpow_le_weighted_tangent {s theta x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (htheta : 0 < theta)
    (hx : 0 ≤ x) :
    x ^ s ≤ s * (x / theta) + (1 - s) * theta ^ (s / (1 - s)) := by
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have h1sne : (1 : ℝ) - s ≠ 0 := ne_of_gt h1s
  have hp1 : (0 : ℝ) ≤ x / theta := div_nonneg hx htheta.le
  have hp2 : (0 : ℝ) ≤ theta ^ (s / (1 - s)) := Real.rpow_nonneg htheta.le _
  have hamgm :=
    Real.geom_mean_le_arith_mean2_weighted hs0.le h1s.le hp1 hp2 (by ring)
  have hkey : (x / theta) ^ s * (theta ^ (s / (1 - s))) ^ (1 - s) = x ^ s := by
    rw [← Real.rpow_mul htheta.le, div_mul_cancel₀ s h1sne, ← Real.mul_rpow hp1 htheta.le,
      div_mul_cancel₀ x (ne_of_gt htheta)]
  rwa [hkey] at hamgm

/-- **`lem:P10-sup-gevrey`, the upper-bound half, at `c ≥ 0`.** For `μ > 0`, `s ∈ (0,1)` and
`x ≥ 0`, `c·x^s - μ·x ≤ Λ(c,μ,s)`.

This is the half `lem:P10-kernel-major` actually spends, and it is stated at `c ≥ 0` rather than
the source's `c > 0` precisely because `ass:P10-lambda` permits `λ̄ = 0`. At `c = 0` the left side
is `-μx ≤ 0 = Λ(0,μ,s)`. -/
theorem rpow_mul_le_add_supGevrey {c mu s x : ℝ} (hc : 0 ≤ c) (hmu : 0 < mu) (hs0 : 0 < s)
    (hs1 : s < 1) (hx : 0 ≤ x) :
    c * x ^ s - mu * x ≤ supGevrey c mu s := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · -- `c = 0`: the left side is `-μx ≤ 0 = Λ(0,μ,s)`, which is the `λ̄ = 0` case of
    -- `lem:P10-kernel-major` that the source's `c > 0` excludes.
    subst hc0
    have : (0 : ℝ) ≤ mu * x := mul_nonneg hmu.le hx
    simpa [supGevrey_zero] using by linarith
  · have htheta : (0 : ℝ) < c * s / mu := div_pos (mul_pos hcpos hs0) hmu
    have hcsne : c * s ≠ 0 := ne_of_gt (mul_pos hcpos hs0)
    have htan := rpow_le_weighted_tangent hs0 hs1 htheta hx
    have hmul := mul_le_mul_of_nonneg_left htan hc
    have hid : c * (s * (x / (c * s / mu)) + (1 - s) * (c * s / mu) ^ (s / (1 - s)))
        = mu * x + supGevrey c mu s := by
      rw [supGevrey_def]
      field_simp
    rw [hid] at hmul
    linarith

/-- **`lem:P10-sup-gevrey` / `eq:P10-sup-gevrey`.** For `c > 0`, `μ > 0` and `s ∈ (0,1)`,
`Λ(c,μ,s)` is the *greatest* element of the range of `x ↦ c x^s - μ x` on `[0,∞)`: it is attained
(at `x_* = (cs/μ)^{1/(1-s)}`) and it dominates every value.

`c > 0` is load-bearing for attainment: at `c = 0` the value `Λ = 0` is only a supremum, not a
maximum, unless `x = 0` is admitted — which it is, so `IsGreatest` would still hold, but the
witness computation divides by `c`. The `s ≥ 1` sentences of the source lemma are
`rem:P10-s-sharp` and are deliberately not formalized. -/
theorem isGreatest_supGevrey {c mu s : ℝ} (hc : 0 < c) (hmu : 0 < mu) (hs0 : 0 < s) (hs1 : s < 1) :
    IsGreatest {y : ℝ | ∃ x : ℝ, 0 ≤ x ∧ y = c * x ^ s - mu * x} (supGevrey c mu s) := by
  have hB : (0 : ℝ) < c * s / mu := div_pos (mul_pos hc hs0) hmu
  have h1sne : (1 : ℝ) - s ≠ 0 := by
    have : (0 : ℝ) < 1 - s := by linarith
    exact ne_of_gt this
  refine ⟨⟨(c * s / mu) ^ (1 / (1 - s)), Real.rpow_nonneg hB.le _, ?_⟩, ?_⟩
  · -- the value at the maximizer `x_* = (cs/μ)^{1/(1-s)}`
    have e1 : ((c * s / mu) ^ (1 / (1 - s))) ^ s = (c * s / mu) ^ (s / (1 - s)) := by
      rw [← Real.rpow_mul hB.le]
      congr 1
      field_simp
    have e2 : (c * s / mu) ^ (1 / (1 - s))
        = (c * s / mu) ^ (s / (1 - s)) * (c * s / mu) := by
      have hexp : s / (1 - s) + 1 = 1 / (1 - s) := by
        field_simp
        ring
      rw [← hexp, Real.rpow_add hB, Real.rpow_one]
    rw [supGevrey_def, e1, e2]
    field_simp
  · rintro y ⟨x, hx, rfl⟩
    exact rpow_mul_le_add_supGevrey hc.le hmu hs0 hs1 hx

/-- **`eq:P10-sup-gevrey-use`.** For `c ≥ 0`, `μ > 0`, `s ∈ (0,1)` and `x ≥ 0`,
`e^{c x^s}·e^{-2μx} ≤ e^{Λ(c,μ,s)}·e^{-μx}`: half of the available exponential decay pays for the
Gevrey gain and half survives.

This is the **only** form of `lem:P10-sup-gevrey` that `lem:P10-kernel-major` consumes, and the
reason it is stated at `c ≥ 0` is the `λ̄ = 0` gap recorded in the module docstring. -/
theorem exp_gevrey_mul_exp_neg_le {c mu s x : ℝ} (hc : 0 ≤ c) (hmu : 0 < mu) (hs0 : 0 < s)
    (hs1 : s < 1) (hx : 0 ≤ x) :
    Real.exp (c * x ^ s) * Real.exp (-(2 * mu * x))
      ≤ Real.exp (supGevrey c mu s) * Real.exp (-(mu * x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := rpow_mul_le_add_supGevrey hc hmu hs0 hs1 hx
  linarith

/-! ## The polynomial-versus-exponential supremum bound (`lem:P10-sup-poly`) -/

/-- **`eq:P10-sup-poly`, the constant** `P(p,β) = max{1, (p/β)^p e^{β-p}}`. Real powers are
`Real.rpow`.

⚠️ This is an **upper bound for** `sup_{x≥0}(1+x)^p e^{-βx}`, not that supremum: for `p < β` the
supremum is `1` while `(p/β)^p e^{β-p} > 1` (`rem:P10-P-not-sup`). Only `polyExpSup_le` is stated.
Named `polyExpSupConst` rather than `Pconst`, which `Gevrey/Nonlinear/Constants.lean` already
takes. -/
noncomputable def polyExpSupConst (p beta : ℝ) : ℝ :=
  max 1 ((p / beta) ^ p * Real.exp (beta - p))

theorem polyExpSupConst_def (p beta : ℝ) :
    polyExpSupConst p beta = max 1 ((p / beta) ^ p * Real.exp (beta - p)) := rfl

/-- `1 ≤ P(p,β)`, immediate from the `max`. Unconditional in `p, β`. -/
theorem one_le_polyExpSupConst (p beta : ℝ) : 1 ≤ polyExpSupConst p beta := le_max_left _ _

/-- `0 < P(p,β)`. Unconditional. -/
theorem polyExpSupConst_pos (p beta : ℝ) : 0 < polyExpSupConst p beta :=
  lt_of_lt_of_le zero_lt_one (one_le_polyExpSupConst p beta)

/-- **`lem:P10-sup-poly` / `eq:P10-sup-poly`.** For `p ≥ 0`, `β > 0` and every `x ≥ 0`,
`(1+x)^p·e^{-βx} ≤ P(p,β)`.

Deliberately an inequality (`rem:P10-P-not-sup`). Route: for `p = 0` the left side is
`e^{-βx} ≤ 1`; for `p > 0`, `Real.log_le_sub_one_of_pos` at `y = β(1+x)/p` is the tangent bound
`log(1+x) ≤ log(p/β) + β(1+x)/p - 1`, which multiplied by `p` and exponentiated gives exactly
`(p/β)^p e^{β-p}`. The tangency point `x = p/β - 1` is the source's `x_*`. -/
theorem polyExpSup_le {p beta x : ℝ} (hp : 0 ≤ p) (hbeta : 0 < beta) (hx : 0 ≤ x) :
    (1 + x) ^ p * Real.exp (-(beta * x)) ≤ polyExpSupConst p beta := by
  have h1x : (0 : ℝ) < 1 + x := by linarith
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · -- `p = 0`: the source's `P(0,β) = e^β`, and the true supremum is `1`
    subst hp0
    rw [Real.rpow_zero, one_mul]
    refine le_trans ?_ (one_le_polyExpSupConst 0 beta)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · refine le_trans ?_ (le_max_right 1 ((p / beta) ^ p * Real.exp (beta - p)))
    have hpb : (0 : ℝ) < p / beta := div_pos hppos hbeta
    have hy : (0 : ℝ) < (1 + x) / (p / beta) := div_pos h1x hpb
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (ne_of_gt h1x) (ne_of_gt hpb)] at hlog
    have hyval : (1 + x) / (p / beta) = beta * (1 + x) / p := by
      field_simp
    rw [hyval] at hlog
    -- multiply the tangent bound by `p > 0` and clear the denominator
    have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
    have hcancel : p * (beta * (1 + x) / p - 1) = beta * (1 + x) - p := by
      field_simp
    rw [hcancel] at hmul
    rw [Real.rpow_def_of_pos h1x, Real.rpow_def_of_pos hpb, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hmul]

/-! ## The four-way exponential budget of `lem:P10-kernel-major` -/

/-- **The arithmetic core of `lem:P10-kernel-major`** (`eq:P10-major`'s constant), isolated as a
pure scalar statement. For `0 ≤ u ≤ x`, `c ≥ 0`, `β > 0`, `0 < s < 1` and `p, q ≥ 0`,

`(1+u)^q·(e^{c x^s}(1+x)^p)·e^{-βx}
   ≤ e^{Λ(c,β/2,s)}·P(p,β/4)·P(q,β/8)·e^{-(β/8)x}`.

The source's budget split `e^{-βx} = e^{-βx/2}·e^{-βx/4}·e^{-βx/8}·e^{-βx/8}` — exponents summing
to `1`, sympy-checked — spending the four pieces on, in order: the Gevrey gain
(`exp_gevrey_mul_exp_neg_le` at `μ = β/2`, which consumes the *whole* `e^{-βx}` and returns
`e^{-βx/2}`), the `x`-polynomial (`polyExpSup_le` at `β/4`), the `u`-polynomial (`polyExpSup_le` at
`β/8`, reached through `u ≤ x`), and one retained factor `e^{-(β/8)x}`.

`u ≤ x` is where `lem:P10-lattice`'s `|k| ≥ 1` enters `lem:P10-kernel-major`: there `u = t−τ` and
`x = |k|(t−τ)`, and the step is **false** for `|k| < 1` (`rem:P10-Rd`). `s < 1` is used exactly
once, in the Gevrey step, and sharply (`rem:P10-s-sharp`). -/
theorem gevrey_poly_budget_le {c beta s p q u x : ℝ} (hc : 0 ≤ c) (hbeta : 0 < beta)
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hux : u ≤ x) :
    (1 + u) ^ q * (Real.exp (c * x ^ s) * (1 + x) ^ p) * Real.exp (-(beta * x))
      ≤ Real.exp (supGevrey c (beta / 2) s) * polyExpSupConst p (beta / 4)
          * polyExpSupConst q (beta / 8) * Real.exp (-(beta / 8 * x)) := by
  have hx0 : (0 : ℝ) ≤ x := le_trans hu hux
  have hPu0 : (0 : ℝ) ≤ (1 + u) ^ q := Real.rpow_nonneg (by linarith) _
  have hPx0 : (0 : ℝ) ≤ (1 + x) ^ p := Real.rpow_nonneg (by linarith) _
  -- (1) the Gevrey gain, paid for by half of the decay
  have hgev : Real.exp (c * x ^ s) * Real.exp (-(beta * x))
      ≤ Real.exp (supGevrey c (beta / 2) s) * Real.exp (-(beta / 2 * x)) := by
    have h := exp_gevrey_mul_exp_neg_le (c := c) (mu := beta / 2) (s := s) (x := x)
      hc (by linarith) hs0 hs1 hx0
    rw [show (2 : ℝ) * (beta / 2) * x = beta * x by ring] at h
    exact h
  -- (2) the `x`-polynomial
  have hpoly1 : (1 + x) ^ p * Real.exp (-(beta / 4 * x)) ≤ polyExpSupConst p (beta / 4) :=
    polyExpSup_le hp (by linarith) hx0
  -- (3) the `u`-polynomial, reached through `u ≤ x`
  have hpoly2 : (1 + u) ^ q * Real.exp (-(beta / 8 * x)) ≤ polyExpSupConst q (beta / 8) := by
    have hmono : Real.exp (-(beta / 8 * x)) ≤ Real.exp (-(beta / 8 * u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 + u) ^ q * Real.exp (-(beta / 8 * x))
        ≤ (1 + u) ^ q * Real.exp (-(beta / 8 * u)) := mul_le_mul_of_nonneg_left hmono hPu0
      _ ≤ polyExpSupConst q (beta / 8) := polyExpSup_le hq (by linarith) hu
  -- the residual budget `1/2 = 1/4 + 1/8 + 1/8`
  have hsplit : Real.exp (-(beta / 2 * x))
      = Real.exp (-(beta / 4 * x)) * Real.exp (-(beta / 8 * x))
        * Real.exp (-(beta / 8 * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (1 + u) ^ q * (Real.exp (c * x ^ s) * (1 + x) ^ p) * Real.exp (-(beta * x))
      = ((1 + u) ^ q * (1 + x) ^ p) * (Real.exp (c * x ^ s) * Real.exp (-(beta * x))) := by ring
    _ ≤ ((1 + u) ^ q * (1 + x) ^ p)
          * (Real.exp (supGevrey c (beta / 2) s) * Real.exp (-(beta / 2 * x))) :=
        mul_le_mul_of_nonneg_left hgev (mul_nonneg hPu0 hPx0)
    _ = Real.exp (supGevrey c (beta / 2) s)
          * (((1 + x) ^ p * Real.exp (-(beta / 4 * x)))
              * ((1 + u) ^ q * Real.exp (-(beta / 8 * x))))
          * Real.exp (-(beta / 8 * x)) := by rw [hsplit]; ring
    _ ≤ Real.exp (supGevrey c (beta / 2) s)
          * (polyExpSupConst p (beta / 4) * polyExpSupConst q (beta / 8))
          * Real.exp (-(beta / 8 * x)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          (Real.exp_pos _).le
        exact mul_le_mul hpoly1 hpoly2 (mul_nonneg hPu0 (Real.exp_pos _).le)
          (le_trans zero_le_one (one_le_polyExpSupConst _ _))
    _ = Real.exp (supGevrey c (beta / 2) s) * polyExpSupConst p (beta / 4)
          * polyExpSupConst q (beta / 8) * Real.exp (-(beta / 8 * x)) := by ring

/-! ## The exponential-beats-a-real-power bound (`lem:P11-exp-poly`)

P11 item 4, joining the same promotion batch: a third one-dimensional `rpow` inequality with a
closed-form constant, of exactly the shape of the two above, and used by `lem:P11-timegap` to
convert the Gevrey time-gap `e^{-Δ⟨K⟩^s}` into the polynomial decay `⟨t⟩^{-2}` the column Schur
bound needs.

The nearest landed statement is `AnalysisBase`'s `pow_mul_exp_neg_sq_profile_le`, which is the
`α ∈ ½ℕ`, Gaussian-exponent case; the general real-`α`, plain-exponent `rpow` form below is new
in both repositories. -/

/-- **`lem:P11-exp-poly`, the closed-form constant** `(α/e)^α = α^α e^{-α}` — the maximum of
`φ(y) = y^α e^{-y}` on `(0,∞)`, attained at `y = α`.

Named for every real `α`; it is the sharp constant of
`exp_neg_le_expNegPolyConst_mul_rpow_neg` exactly in the regime `0 < α` that lemma carries. -/
noncomputable def expNegPolyConst (al : ℝ) : ℝ := (al / Real.exp 1) ^ al

/-- `0 < (α/e)^α` for `α > 0`. -/
theorem expNegPolyConst_pos {al : ℝ} (hal : 0 < al) : 0 < expNegPolyConst al :=
  Real.rpow_pos_of_pos (div_pos hal (Real.exp_pos 1)) al

/-- **`lem:P11-exp-poly`.** The exponential beats every real power: for `α > 0` and `y > 0`,

`e^{-y} ≤ (α/e)^α · y^{-α}`.

Equivalently `y^α e^{-y} ≤ α^α e^{-α}`, i.e. `φ(y) = y^α e^{-y}` is maximized at `y = α`
(`φ'(y) = y^{α-1}e^{-y}(α - y)`, sympy-checked at `sec:P11-machine`(1)).

**No calculus.** Taking logarithms turns the claim into `α·log(y/α) ≤ y - α`, which is Mathlib's
tangent-line bound `Real.log_le_sub_one_of_pos` at `y/α` scaled by `α > 0`. Both real powers are
`Real.rpow`; the base `y` is strictly positive, so no side condition survives. -/
theorem exp_neg_le_expNegPolyConst_mul_rpow_neg {al y : ℝ} (hal : 0 < al) (hy : 0 < y) :
    Real.exp (-y) ≤ expNegPolyConst al * y ^ (-al) := by
  have hyal : (0 : ℝ) < y ^ al := Real.rpow_pos_of_pos hy al
  -- Step 1: the tangent-line bound `log(y/α) ≤ y/α - 1`, scaled by `α > 0`.
  have hlog : al * Real.log (y / al) ≤ y - al := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hal)
    have := mul_le_mul_of_nonneg_left h hal.le
    calc al * Real.log (y / al) ≤ al * (y / al - 1) := this
      _ = y - al := by field_simp
  -- Step 2: `α log y - y ≤ α log α - α`.
  have hlogsplit : Real.log (y / al) = Real.log y - Real.log al :=
    Real.log_div (ne_of_gt hy) (ne_of_gt hal)
  have hkey : al * Real.log y - y ≤ al * Real.log al - al := by
    rw [hlogsplit] at hlog
    nlinarith
  -- Step 3: exponentiate. `y^α = exp(α log y)` and `α^α = exp(α log α)` for positive bases.
  have hyrpow : y ^ al = Real.exp (al * Real.log y) := by
    rw [Real.rpow_def_of_pos hy]; ring_nf
  have halrpow : al ^ al = Real.exp (al * Real.log al) := by
    rw [Real.rpow_def_of_pos hal]; ring_nf
  have hexp : y ^ al * Real.exp (-y) ≤ al ^ al * Real.exp (-al) := by
    rw [hyrpow, halrpow, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Step 4: `(α/e)^α = α^α e^{-α}`, and divide by `y^α > 0`.
  have hconst : expNegPolyConst al = al ^ al * Real.exp (-al) := by
    rw [expNegPolyConst, Real.div_rpow hal.le (Real.exp_pos 1).le, Real.exp_one_rpow,
      Real.exp_neg, div_eq_mul_inv]
  have hcancel : y ^ (-al) * y ^ al = 1 := by
    rw [← Real.rpow_add hy]; simp
  calc Real.exp (-y) = (y ^ al * Real.exp (-y)) * y ^ (-al) := by
        rw [mul_comm (y ^ al) (Real.exp (-y)), mul_assoc, mul_comm (y ^ al) (y ^ (-al)),
          hcancel, mul_one]
    _ ≤ (al ^ al * Real.exp (-al)) * y ^ (-al) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hy.le _)
    _ = expNegPolyConst al * y ^ (-al) := by rw [hconst]

/-! ## The `t e^{-ct}` supremum (`eq:P10a-step2`, P10a machine item S2)

The `α = 1` face of `exp_neg_le_expNegPolyConst_mul_rpow_neg`, in the multiplied-out form the
P10a kernel majorant spends. Stated separately only because the `rpow`-to-`inv` and
`expNegPolyConst 1 = e⁻¹` rewrites are otherwise repeated at every use site. -/

/-- **`eq:P10a-step2`, the supremum half.** For `c > 0` and `t ≥ 0`,

`t · e^{-ct} ≤ (e·c)⁻¹`,

i.e. `sup_{t ≥ 0} t e^{-ct} = 1/(ec)` as an inequality. The source proves this by calculus (the
critical point `t = 1/c`); here it is **reused, not re-proved** — it is
`exp_neg_le_expNegPolyConst_mul_rpow_neg` at `al = 1`, `y = ct`, where
`expNegPolyConst 1 = (1/e)^1 = e⁻¹` and `(ct)^{-1} = (ct)⁻¹`.

The full display `eq:P10a-step2` — `t e^{-λ₀|k|t} ≤ (eμ|k|)⁻¹ e^{-ν|k|t}` at a split
`λ₀ = μ + ν` — is assembled from this at its single use site,
`Volterra.Resolvent.norm_kernP10_le_split`.

Regime: every `c > 0`, every `t ≥ 0`; at `t = 0` both sides are trivially ordered. -/
theorem mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t * Real.exp (-(c * t)) ≤ (Real.exp 1 * c)⁻¹ := by
  have hec : (0 : ℝ) < Real.exp 1 * c := mul_pos (Real.exp_pos 1) hc
  rcases eq_or_lt_of_le ht with h | ht'
  · rw [← h, zero_mul]
    exact (inv_pos.mpr hec).le
  · have hct : (0 : ℝ) < c * t := mul_pos hc ht'
    have hbase := exp_neg_le_expNegPolyConst_mul_rpow_neg (al := 1) one_pos hct
    have hconst : expNegPolyConst 1 = (Real.exp 1)⁻¹ := by
      rw [expNegPolyConst, Real.rpow_one, one_div]
    have hrpow : (c * t) ^ (-(1 : ℝ)) = (c * t)⁻¹ := Real.rpow_neg_one _
    rw [hconst, hrpow] at hbase
    calc t * Real.exp (-(c * t))
        ≤ t * ((Real.exp 1)⁻¹ * (c * t)⁻¹) := mul_le_mul_of_nonneg_left hbase ht
      _ = (Real.exp 1 * c)⁻¹ := by field_simp

/-! ## A Gaussian is exponentially localized at every rate (P10a Layer 5)

The one scalar computation behind `Volterra.Resolvent.perturbative_hypotheses_nonvacuous`: the
Gaussian `e^{-x²/2}` satisfies the pure-exponential bound `ass:P10a-analytic` for **every**
`λ₀ > 0`, with the closed-form constant `C_{f⁰} = e^{λ₀²/2}`. Generic one-variable analysis with
no Landau-damping content, so it is written here with its siblings and joins
`_formalization/deferrals.yaml#PROM-P10-scalars`'s promotion inventory. -/

/-- **The Gaussian-versus-exponential comparison.** For every real `λ₀` and every `x ≥ 0`,

`e^{-x²/2} ≤ e^{λ₀²/2}·e^{-λ₀x}`.

Equivalently `0 ≤ (x − λ₀)²/2` after taking logarithms — a completed square, no calculus.

The hypothesis `0 ≤ x` is **not needed** (the inequality holds for every real `x`) and is retained
only because every call site supplies it: the argument is a norm.

This is what discharges the `(P0-analytic)` half of a Gaussian equilibrium's hypotheses. The
Gevrey/moment half (`ass:P07-f0`) is untouched, and the physical Maxwellian witness remains open
(`_formalization/deferrals.yaml#MATH-P07-maxwellian`). -/
theorem exp_neg_sq_le_exp_neg_linear {lam0 x : ℝ} (_hx : 0 ≤ x) :
    Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (lam0 ^ 2 / 2) * Real.exp (-(lam0 * x)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (x - lam0)]

end GevreyScalarInequalities
