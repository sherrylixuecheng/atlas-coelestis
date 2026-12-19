import Mathlib
import AnalysisBase.Analysis.PolyExpSharp
import LandauDamping.Limit.FieldUniform
import LandauDamping.Limit.Existence.Barrier.L2Class

/-!
# Gevrey-exponent tail facts: `e^{-c x^s}` beats every polynomial, for every `s > 0`

## What this module is

The `s`-exponent analogues of the two tail facts that
`ClassicalReconstruction/Decay.lean` proves at the **analytic endpoint** `s = 1`:

* the lattice sum `∑ₖ e^{-c⟨k⟩^s} < ∞` (`summable_exp_neg_mul_latticeBracket_rpow`), the analogue
  of `Decay.lean`'s `summable_exp_neg_mul_latticeNorm` (`∑ₖ e^{-c|k|} < ∞`);
* the velocity moments `∫‖η‖ⁿe^{-c⟨η⟩^s}dη < ∞`
  (`integrable_pow_norm_mul_exp_neg_mul_jbr_rpow`), the analogue of
  `integrable_pow_norm_mul_exp_neg_mul_jbr` (`∫‖η‖ⁿe^{-c⟨η⟩}dη < ∞`).

## Why it exists

This project's Gevrey weight is `exp (lam * ⟨k,η⟩^{P.s})` with the exponent `P.s` **strictly**
below `1`: `LDParameters` carries `hs_lo : 1/3 < P.s` together with `hs : P.s < P.sstar` and
`hsstar : P.sstar ≤ 1`, so `P.s < 1` is forced and the analytic endpoint `s = 1` is simply **not
available** as a hypothesis anywhere downstream of the parameter record. Every consumer that wants
a tail bound out of the project's own weight therefore needs the `s`-exponent statement, not the
`s = 1` one; `Decay.lean`'s own scope note ("a `s < 1` version would need their `e^{-c⟨·⟩^s}`
analogues and nothing else") names exactly this module as the missing piece.

## The mechanism: one landed scalar bound, spent twice

The scalar content is **not** proved here. It is the base library's

    Analysis.rpow_mul_exp_neg_rpow_le :
      u^p · e^{-λu^s} ≤ ((p/s)/λ)^{p/s} · e^{-p/s}      for `p ≥ 0`, `λ > 0`, `s > 0`, `u ≥ 0`

(`AnalysisBase/Analysis/PolyExpSharp.lean`, promoted out of this repo at
`PROM-P20-gaussian-gevrey` and already consumed by five modules here), whose right-hand side is the
**attained maximum** of the left — sharper than any rounded-up factorial, and valid on all of
`[0,∞)` rather than on a ray. `gevreyTailConst` below is exactly that maximum, named so consumers
never have to spell it; `exp_neg_mul_rpow_le_rpow_neg` is the same inequality divided by `x^q`,
i.e. read as **arbitrary polynomial decay**

    e^{-c x^s} ≤ K(c,s,q) · x^{-q}          for every order `q ≥ 0`, at every `x > 0`,

and that is the form that converts each of the two landed `p`-series facts of
`Limit/Existence/Barrier/L2Class.lean` — the lattice sum `summable_latticeBracket_rpow_neg_of_lt`
and the fibre integral `integrable_jbr_rpow_neg`, both at the threshold `q₀ > d` — into its
Gevrey-exponential counterpart. Both are spent at the concrete order `q₀ = d + 1`.

The lattice statement is deliberately phrased at `latticeBracket k = ⟨k⟩ = √(1 + |k|²)` and **not**
at `latticeNorm k = |k|`, unlike its analytic-endpoint predecessor: `⟨k⟩` is the base of the landed
lattice `p`-series, so the comparison is direct rather than through a second estimate, and it is
the form consumers want, since `latticeBracket k ≤ mixedBracket k η` splits the project's joint
weight into its lattice slot with no loss.

## Regimes

Every estimate below holds for **every** `c > 0` and **every** `s > 0` — in particular on all of
`0 < s ≤ 1`, so it subsumes the analytic endpoint rather than replacing it — the scalar decay
statement on `x > 0`, and the two summability/integrability statements on the full lattice `ℤ^d`
and the full velocity-frequency space `ℝ^d`. The polynomial order `q` is unrestricted above
`q = 0`. Nothing here is uniform in `s` as `s ↓ 0`: `K(c,s,q) = ((q/s)/c)^{q/s}e^{-q/s}` blows up,
which is the honest content of a Gevrey-order tail bound and is why the constant is a named `def`.

## Source

No source label: these are elementary calculus facts, stated in the shape this project's Gevrey
weight needs. The mathematical content is the `s < 1` remark in `Decay.lean`'s "Why exponential
decay, and not a general Gevrey exponent" section, discharged.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The tail constant -/

/-- **The Gevrey tail constant** `K(c,s,q) = ((q/s)/c)^{q/s}·e^{-q/s}`: the exact maximum of
`x ↦ x^q e^{-c x^s}` on `[0,∞)`, from `Analysis.rpow_mul_exp_neg_rpow_le`.

A named constant, never evaluated. It is *not* uniform in `s` as `s ↓ 0`, nor in `q` — that is the
true content of a Gevrey-order tail bound. -/
def gevreyTailConst (c s q : ℝ) : ℝ := (q / s / c) ^ (q / s) * Real.exp (-(q / s))

/-- The tail constant is positive.  At `q = 0` it is `1` (the `Real.rpow` convention `0 ^ 0 = 1`);
above it the base `q/s/c` is positive and `Real.rpow_pos_of_pos` applies. -/
theorem gevreyTailConst_pos {c s q : ℝ} (hc : 0 < c) (hs : 0 < s) (hq : 0 ≤ q) :
    0 < gevreyTailConst c s q := by
  rcases eq_or_lt_of_le hq with h | h
  · rw [gevreyTailConst, ← h]
    simp
  · have hbase : (0 : ℝ) < q / s / c := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- **A sub-exponential of any Gevrey order beats every polynomial**, read as a decay bound:

    e^{-c x^s} ≤ K(c,s,q)·x^{-q}          for `c > 0`, `s > 0`, `q ≥ 0`, `x > 0`.

This is `Analysis.rpow_mul_exp_neg_rpow_le` divided by `x^q > 0`.  It is the form the two
comparison arguments below consume: it turns a Gevrey-exponential bound into a `p`-series
comparand at whatever order the convergence threshold demands.

Regime: every `x > 0` (positivity only, because the base-library bound is not restricted to a
ray); both brackets `⟨k⟩` and `⟨η⟩` are `≥ 1`, so no restriction survives at the call sites. All
powers are `Real.rpow`. -/
theorem exp_neg_mul_rpow_le_rpow_neg {c s : ℝ} (hc : 0 < c) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q)
    {x : ℝ} (hx : 0 < x) :
    Real.exp (-(c * x ^ s)) ≤ gevreyTailConst c s q * x ^ (-q) := by
  have hxq : (0 : ℝ) < x ^ q := Real.rpow_pos_of_pos hx q
  have hsharp : x ^ q * Real.exp (-(c * x ^ s)) ≤ gevreyTailConst c s q :=
    Analysis.rpow_mul_exp_neg_rpow_le hq hc hs hx.le
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ hxq]
  calc Real.exp (-(c * x ^ s)) * x ^ q = x ^ q * Real.exp (-(c * x ^ s)) := by ring
    _ ≤ gevreyTailConst c s q := hsharp

/-! ## The lattice tail -/

/-- **`∑_{k ∈ ℤ^d} e^{-c⟨k⟩^s} < ∞`, for every `c > 0` and every Gevrey order `s > 0`.**

Regime: the full lattice `ℤ^d`, every dimension `d`, no threshold on `s` beyond positivity — in
particular the whole Gevrey range `1/3 < P.s < 1` this project's `LDParameters` inhabits, where
the analytic-endpoint `summable_exp_neg_mul_latticeNorm` says nothing.

Stated at the bracket `⟨k⟩ = √(1 + |k|²)` rather than at `|k|`, because `⟨k⟩` is already the base
of the landed lattice `p`-series.  Comparison with `summable_latticeBracket_rpow_neg_of_lt` at the
concrete order `q₀ = d + 1 > d`. -/
theorem summable_exp_neg_mul_latticeBracket_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Summable (fun k : LatticeVec d => Real.exp (-(c * latticeBracket k ^ s))) := by
  have hq : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hsum : Summable (fun k : LatticeVec d =>
      gevreyTailConst c s ((d : ℝ) + 1) * latticeBracket k ^ (-((d : ℝ) + 1))) :=
    (summable_latticeBracket_rpow_neg_of_lt (d := d) hd).mul_left _
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hsum
  exact exp_neg_mul_rpow_le_rpow_neg hc hs hq
    (lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k))

/-! ## The velocity-frequency tail -/

/-- **`∫_{ℝ^d} ‖η‖ⁿ e^{-c⟨η⟩^s} dη < ∞`, for every `c > 0`, every Gevrey order `s > 0` and every
polynomial moment `n : ℕ`.**

Regime: the full velocity-frequency space `ℝ^d` with Lebesgue measure, every `d`, every `n`; no
threshold on `s` beyond positivity.  This is the family of hypotheses `Real.contDiff_fourier`
consumes, so it is what a `v`-smoothness argument needs once the weight is genuinely Gevrey rather
than analytic.

Two pointwise steps: `‖η‖ ≤ ⟨η⟩` (`norm_le_jbr`) trades the norm for the bracket, and then
`exp_neg_mul_rpow_le_rpow_neg` at the order `q = n + d + 1` pays for the moment `⟨η⟩ⁿ` *and* leaves
`⟨η⟩^{-(d+1)}` over — the exact comparand of the landed `integrable_jbr_rpow_neg` at `q₀ = d+1`. -/
theorem integrable_pow_norm_mul_exp_neg_mul_jbr_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (n : ℕ) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ‖eta‖ ^ n * Real.exp (-(c * jbr eta ^ s))) volume := by
  have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hmajor : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) * jbr eta ^ (-((d : ℝ) + 1))) volume :=
    (integrable_jbr_rpow_neg (d := d) hd).const_mul _
  have hcj : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => jbr eta) := by
    unfold jbr
    exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_norm).pow 2))
  have hcjs : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => jbr eta ^ s) :=
    hcj.rpow_const (fun eta => Or.inl (ne_of_gt (jbr_pos eta)))
  have hmeas : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ‖eta‖ ^ n * Real.exp (-(c * jbr eta ^ s))) volume := by
    have h1 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n) :=
      (continuous_norm).pow n
    have h2 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
        Real.exp (-(c * jbr eta ^ s))) :=
      Real.continuous_exp.comp (hcjs.const_mul c).neg
    exact (h1.mul h2).aestronglyMeasurable
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards with eta
  have hj : (0 : ℝ) < jbr eta := jbr_pos eta
  have hjn : (0 : ℝ) ≤ jbr eta ^ n := pow_nonneg hj.le n
  have hnorm : ‖eta‖ ^ n * Real.exp (-(c * jbr eta ^ s))
      ≤ jbr eta ^ n * Real.exp (-(c * jbr eta ^ s)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_jbr eta) n)
      (Real.exp_pos _).le
  have hexp : Real.exp (-(c * jbr eta ^ s))
      ≤ gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) *
        jbr eta ^ (-((n : ℝ) + (d : ℝ) + 1)) :=
    exp_neg_mul_rpow_le_rpow_neg hc hs (by positivity) hj
  have hcast : jbr eta ^ n = jbr eta ^ ((n : ℕ) : ℝ) := (Real.rpow_natCast (jbr eta) n).symm
  have hsum : ((n : ℕ) : ℝ) + (-((n : ℝ) + (d : ℝ) + 1)) = -((d : ℝ) + 1) := by ring
  have hkey : jbr eta ^ n * Real.exp (-(c * jbr eta ^ s))
      ≤ gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) * jbr eta ^ (-((d : ℝ) + 1)) := by
    calc jbr eta ^ n * Real.exp (-(c * jbr eta ^ s))
        ≤ jbr eta ^ n * (gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) *
            jbr eta ^ (-((n : ℝ) + (d : ℝ) + 1))) := mul_le_mul_of_nonneg_left hexp hjn
      _ = gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) *
            (jbr eta ^ ((n : ℕ) : ℝ) * jbr eta ^ (-((n : ℝ) + (d : ℝ) + 1))) := by
          rw [hcast]; ring
      _ = gevreyTailConst c s ((n : ℝ) + (d : ℝ) + 1) * jbr eta ^ (-((d : ℝ) + 1)) := by
          rw [← Real.rpow_add hj, hsum]
  have hnn : (0 : ℝ) ≤ ‖eta‖ ^ n * Real.exp (-(c * jbr eta ^ s)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hnorm.trans hkey

/-- **`∫_{ℝ^d} e^{-c⟨η⟩^s} dη < ∞`** — the `n = 0` case of
`integrable_pow_norm_mul_exp_neg_mul_jbr_rpow`, in the shape dominated-convergence bounds actually
want (no spurious `‖η‖^0` factor).

Regime: identical — every `c > 0`, every `s > 0`, all of `ℝ^d`. -/
theorem integrable_exp_neg_mul_jbr_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) => Real.exp (-(c * jbr eta ^ s))) volume := by
  have h := integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d) hc hs 0
  refine h.congr ?_
  filter_upwards with eta
  rw [pow_zero, one_mul]

end

end Limit

end LandauDamping
