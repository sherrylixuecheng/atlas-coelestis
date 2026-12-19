import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scalar absorption of a sub-linear `rpow` by a Gaussian

Two one-line-statement scalar facts, both about the same phenomenon: a real power `t ^ ρ` with
`ρ < 1` is *sub-linear*, so it can be absorbed into an arbitrarily small multiple of `t` at the
cost of an additive constant, and therefore the Gevrey exponential `exp (lam · (c + r²)^ρ)` can be
absorbed into a Gaussian `exp (-τ r²)` at the cost of a multiplicative constant, leaving half the
Gaussian behind.

## Why this file exists — the `s ≤ 1` ceiling

`AnalysisBase` already has a scalar Gevrey/Gaussian absorption bound with an explicit constant:
`GevreyScalarInequalities.gevrey_pow_mul_exp_bound`, which reads

`x ^ N · exp (r · x^s − ε² x²) ≤ exp (r + r²/(2ε²)) · (N/(e ε²))^{N/2}`   for `1 ≤ x`, `0 < s ≤ 1`.

Its `hs1 : s ≤ 1` is not incidental: its step (1) is `x^s ≤ x`, which is false for `s > 1`. But the
Gevrey weight `⟨k, η⟩^s` composed with a Gaussian `exp(-τ‖η‖²)` is absorbable for every `s < 2`,
because `⟨k, η⟩^s = (1 + |k|² + ‖η‖²)^{s/2}` is sub-linear in `‖η‖²` exactly when `s/2 < 1`. The
present file supplies that range. It does **not** re-prove `gevrey_pow_mul_exp_bound`, which keeps
its sharp constant on its own smaller range; the two are complementary, and the constant here is
existential on purpose (nothing downstream reads it).

## Sign conventions

Both statements hold at **every real `lam`**, not merely `0 ≤ lam`: the sign case-split is avoided
by the single step `lam · u ≤ |lam| · u` for `u ≥ 0`. This is deliberate — the downstream Schwartz
construction is then hypothesis-free in the Gevrey radius.
-/

namespace GevreyGaussianScalar

/-- **Sub-linear absorption.**  For `0 ≤ ρ < 1` and any `δ > 0` there is a constant `C ≥ 0` with

`t ^ ρ ≤ δ · t + C`   for every `t ≥ 0`.

The threshold is `T = (1/δ)^{1/(1-ρ)}`, the unique point where `t^{ρ-1} = δ`: below it the bound is
monotonicity of `rpow` against the constant `T^ρ`, above it one writes `t^ρ = t · t^{ρ-1}` and uses
that `t ↦ t^{ρ-1}` is non-increasing (the exponent `ρ - 1` is negative).

Both exponents are `Real.rpow`. -/
theorem rpow_le_mul_add_const {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ ρ ≤ δ * t + C := by
  set T : ℝ := (1 / δ) ^ (1 / (1 - ρ)) with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hTρ : 0 ≤ T ^ ρ := Real.rpow_nonneg hTpos.le ρ
  refine ⟨T ^ ρ, hTρ, fun t ht => ?_⟩
  rcases le_or_gt t T with h | h
  · have hmono : t ^ ρ ≤ T ^ ρ := Real.rpow_le_rpow ht h hρ0
    nlinarith [mul_nonneg hδ.le ht]
  · have ht0 : 0 < t := lt_trans hTpos h
    have hstep : t ^ ρ = t * t ^ (ρ - 1) := by
      have h1 : t ^ (1 : ℝ) * t ^ (ρ - 1) = t ^ ρ := by
        rw [← Real.rpow_add ht0]
        ring_nf
      rw [Real.rpow_one] at h1
      exact h1.symm
    have hle : t ^ (ρ - 1) ≤ T ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_nonpos hTpos h.le (by linarith)
    have hne : (1 : ℝ) - ρ ≠ 0 := by linarith
    have hexp : 1 / (1 - ρ) * (ρ - 1) = -1 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hne]; ring
    have hTval : T ^ (ρ - 1) = δ := by
      rw [hT, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / δ), hexp,
        Real.rpow_neg_one, one_div, inv_inv]
    have hlt : t ^ (ρ - 1) ≤ δ := hTval ▸ hle
    rw [hstep]
    nlinarith [hlt, ht0.le, hTρ]

/-- **A Gaussian absorbs a Gevrey exponential, with half the Gaussian left over.**  For `0 ≤ c`,
`0 ≤ ρ < 1`, `0 < τ` and **any** real `lam` there is `K > 0` with

`exp (lam · (c + r²)^ρ) · exp (-τ r²) ≤ K · exp (-(τ/2) r²)`   for every real `r`.

This is the "since `s < 2`, `(1+‖η‖²)^{s/2}` is dominated by `τ‖η‖²` for large `‖η‖`, so the
Gaussian wins with room" step, made quantitative and uniform: `ρ < 1` is exactly `s < 2` after the
substitution `ρ = s/2`, and the leftover `exp(-(τ/2) r²)` is the "room", which downstream is what
kills every polynomial factor coming from the iterated derivatives.

Proof: `lam · u^ρ ≤ |lam| · u^ρ ≤ |lam| · (δ u + C)` by `rpow_le_mul_add_const` at
`δ = τ / (2(|lam| + 1))`, evaluated at `u = c + r² ≥ 0`; the `δ`-term is at most `(τ/2) r²` plus a
constant, and the constants exponentiate into `K`. -/
theorem exists_exp_rpow_mul_gaussian_le {c lam ρ τ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ,
      Real.exp (lam * (c + r ^ 2) ^ ρ) * Real.exp (-τ * r ^ 2)
        ≤ K * Real.exp (-(τ / 2) * r ^ 2) := by
  have hlam0 : (0 : ℝ) ≤ |lam| := abs_nonneg lam
  have hden : (0 : ℝ) < 2 * (|lam| + 1) := by linarith
  set δ : ℝ := τ / (2 * (|lam| + 1)) with hδdef
  have hδ : 0 < δ := div_pos hτ hden
  obtain ⟨C, hC0, hC⟩ := rpow_le_mul_add_const hρ0 hρ1 hδ
  refine ⟨Real.exp (|lam| * (δ * c + C)), Real.exp_pos _, fun r => ?_⟩
  have hu : (0 : ℝ) ≤ c + r ^ 2 := by positivity
  have hupow : (0 : ℝ) ≤ (c + r ^ 2) ^ ρ := Real.rpow_nonneg hu ρ
  -- `lam · u^ρ ≤ |lam| · (δ u + C)`
  have h1 : lam * (c + r ^ 2) ^ ρ ≤ |lam| * (δ * (c + r ^ 2) + C) := by
    have hstep : lam * (c + r ^ 2) ^ ρ ≤ |lam| * (c + r ^ 2) ^ ρ :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) hupow
    exact hstep.trans (mul_le_mul_of_nonneg_left (hC _ hu) hlam0)
  -- the `δ`-term costs at most half the Gaussian
  have hδmul : δ * (2 * (|lam| + 1)) = τ := by
    rw [hδdef]; field_simp
  have h2 : |lam| * δ ≤ τ / 2 := by
    have hexpand : |lam| * δ * (2 * (|lam| + 1)) = |lam| * τ := by
      rw [← hδmul]; ring
    have hgoal : |lam| * δ * (2 * (|lam| + 1)) ≤ τ / 2 * (2 * (|lam| + 1)) := by
      rw [hexpand]; nlinarith [hτ.le, hlam0]
    exact le_of_mul_le_mul_right hgoal hden
  have h3 : |lam| * (δ * (c + r ^ 2) + C) + -τ * r ^ 2
      ≤ |lam| * (δ * c + C) + -(τ / 2) * r ^ 2 := by
    have hr2 : (0 : ℝ) ≤ r ^ 2 := sq_nonneg r
    nlinarith [mul_le_mul_of_nonneg_right h2 hr2]
  calc Real.exp (lam * (c + r ^ 2) ^ ρ) * Real.exp (-τ * r ^ 2)
      = Real.exp (lam * (c + r ^ 2) ^ ρ + -τ * r ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (|lam| * (δ * c + C) + -(τ / 2) * r ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [h1, h3])
    _ = Real.exp (|lam| * (δ * c + C)) * Real.exp (-(τ / 2) * r ^ 2) := Real.exp_add _ _

end GevreyGaussianScalar
