import Mathlib

/-!
# The sharp polynomial-versus-exponential bound

`u ↦ u^p e^{-c u}` on `[0, ∞)` has maximum `(p/c)^p e^{-p}`, attained at `u = p/c`. This module
proves exactly that inequality, with the **sharp** constant.

Sharpness is the point. The crude siblings that bound a shifted polynomial `(1 + u)^p` cost a
`max 1 (·)` and an extra exponential factor; a consumer that must reach a *limit* — a reverse
triangle inequality whose limsup has to vanish, say — cannot absorb any constant `> 1` and needs
the true maximum. Equality holds at `u = p/c`, so no smaller right-hand side is available.

The proof is the standard tangent-line bound: taking logarithms reduces the claim to
`log y ≤ y - 1` (`Real.log_le_sub_one_of_pos`) at `y = c u / p`, after which `Real.exp_le_exp`
closes it. The degenerate corners are split off first: `p = 0` makes the left side `e^{-cu} ≤ 1`
and the right side `1`; `u = 0` with `p > 0` makes the left side `0`.

All powers are `Real.rpow`, so `p` ranges over the reals, not just the naturals.

## The stretched-exponential generalization

`Analysis.rpow_mul_exp_neg_rpow_le` is the same sharp maximum for `u ↦ u^p·e^{-λ u^{s}}`, the
**stretched** exponential `e^{-λ u^s}` in place of the plain `e^{-cu}`. The substitution
`v := u^s` turns it into `rpow_mul_exp_neg_le` at exponent `p/s`, constant `λ`, so it is a strict
generalization: setting `s = 1` recovers `rpow_mul_exp_neg_le` exactly (`c := λ`), and the sharp
constant is inherited unchanged — no new slack is introduced by the stretch.

Promoted 2026-08-28 from `LandauDamping/Limit/Existence/Rhs.lean` (register entry
`PROM-P20-gaussian-gevrey`), where it carried no Landau-damping content: it is what makes an
equilibrium's Gevrey-decaying velocity fibre free from a new class field at every derivative
order (`Limit.envBound_equilibrium_zero`), and is spent again through the P20b Gevrey chain.

Main declarations:

* `Analysis.rpow_mul_exp_neg_le`.
* `Analysis.rpow_mul_exp_neg_rpow_le`.
-/

namespace Analysis

/-- **The sharp polynomial-versus-exponential bound.**

For `0 ≤ p`, `0 < c` and `0 ≤ u`,

`u ^ p · e^{-c u} ≤ (p / c) ^ p · e^{-p}`,

with equality at `u = p / c` (for `p > 0`). The right-hand side is the exact maximum of the
left-hand side over `u ∈ [0, ∞)`; in particular the estimate carries no slack constant.

Proof: for `p = 0` both powers are `1` and the claim is `e^{-cu} ≤ 1`. For `p > 0` and `u = 0`
the left-hand side is `0`. For `p > 0` and `u > 0`, the tangent-line bound
`log y ≤ y - 1` at `y = u / (p/c) = c u / p`, multiplied by `p > 0`, is exactly
`p log u - p log (p/c) ≤ c u - p`, which is the claim after writing both sides as `exp` of their
logarithms. -/
theorem rpow_mul_exp_neg_le {p c u : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ p * Real.exp (-(c * u)) ≤ (p / c) ^ p * Real.exp (-p) := by
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · -- `p = 0`: both powers are `1`, and the claim is `e^{-cu} ≤ 1`.
    subst hp0
    rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, neg_zero, Real.exp_zero,
      Real.exp_le_one_iff]
    nlinarith [mul_nonneg hc.le hu]
  · have hpc : (0 : ℝ) < p / c := div_pos hppos hc
    rcases eq_or_lt_of_le hu with hu0 | hupos
    · -- `u = 0` with `p > 0`: the left-hand side vanishes.
      subst hu0
      rw [Real.zero_rpow hppos.ne', zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hpc.le p) (Real.exp_pos _).le
    · -- The tangent-line bound `log y ≤ y - 1` at `y = u / (p/c) = c u / p`.
      have hy : (0 : ℝ) < u / (p / c) := div_pos hupos hpc
      have hlog := Real.log_le_sub_one_of_pos hy
      rw [Real.log_div (ne_of_gt hupos) (ne_of_gt hpc)] at hlog
      have hyval : u / (p / c) = c * u / p := by field_simp
      rw [hyval] at hlog
      -- Multiply the tangent bound by `p > 0` and clear the denominator.
      have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
      have hcancel : p * (c * u / p - 1) = c * u - p := by field_simp
      rw [hcancel] at hmul
      rw [Real.rpow_def_of_pos hupos, Real.rpow_def_of_pos hpc, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hmul]

/-- **The stretched-exponential generalization.**

For `0 ≤ p`, `0 < λ`, `0 < s` and `0 ≤ u`,

`u ^ p · e^{-λ u^{s}} ≤ ((p/s)/λ)^{p/s} · e^{-p/s}`,

the sharp polynomial-versus-*stretched*-exponential bound: `e^{-c u}` above is replaced by the
stretched exponential `e^{-λ u^{s}}`. It is a strict generalization of `rpow_mul_exp_neg_le`
(recovered exactly at `s = 1`, with `c := λ`), obtained from it by the substitution `v := u^{s}`
at exponent `p / s` — the identity `(u^s)^{p/s} = u^p` (`Real.rpow_mul`) undoes the substitution
on the right, so the constant is inherited unchanged and remains the exact maximum. -/
theorem rpow_mul_exp_neg_rpow_le {p lam s u : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) (hs : 0 < s)
    (hu : 0 ≤ u) :
    u ^ p * Real.exp (-(lam * u ^ s)) ≤ (p / s / lam) ^ (p / s) * Real.exp (-(p / s)) := by
  have hps : 0 ≤ p / s := div_nonneg hp hs.le
  have hv : (0 : ℝ) ≤ u ^ s := Real.rpow_nonneg hu s
  have hpow : (u ^ s) ^ (p / s) = u ^ p := by
    rw [← Real.rpow_mul hu]
    congr 1
    field_simp
  have h := rpow_mul_exp_neg_le (p := p / s) (c := lam) (u := u ^ s) hps hlam hv
  rwa [hpow] at h

end Analysis
