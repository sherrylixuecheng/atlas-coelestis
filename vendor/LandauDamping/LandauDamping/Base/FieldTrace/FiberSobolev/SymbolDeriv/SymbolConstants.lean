import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.Hermite

/-!
# `eq:P08-Sigma`: the Gaussian moment `μ_n` and the derivative constant `Σ^{(n)}`

The two constants of `eq:P08-Sigma` that the symbol-derivative bound needs, in closed form:

* **`μ_n = sup_{u ≥ 0} uⁿ e^{−u²/2} = n^{n/2} e^{−n/2}`** (Step 2 of the proof of
  `lem:P08-sigma-deriv`), both as the pointwise bound every estimate consumes and as an
  `IsGreatest` statement identifying the closed form with the supremum;
* **`Σ^{(n)} = max_{|β| = n} κ_β μ_n`**, which is the constant of `eq:P08-sigma-deriv` itself.

Both depend on `(d, n)` alone — **never on `ε`**. That `ε`-independence is the entire content of
`lem:P08-sigma-deriv` and of `rem:P08-P04-gap`, and it is type-level visible here: neither
signature has an `ε` slot.

The third constant of the same display, `κ_β`, is `Hermite.hermiteSupConst` in
`SymbolDeriv/Hermite.lean`.

## `μ_n`: the maximum without the monotonicity analysis

The source computes `sup_{u≥0} uⁿe^{−u²/2}` from the sign of
`φ'(u) = u^{n−1}e^{−u²/2}(n−u²)`. The proof here squares instead: with `w = u²` the claim is the
`ℕ`-power inequality `wⁿe^{−w} ≤ nⁿe^{−n}`, which follows from `1 + x ≤ e^x` applied at
`x = w/n − 1` and raised to the `n`-th power. Same constant, same equality case `u = √n`, and no
interval-monotonicity argument.

## The maximum is `Finset.fold max 0`

`Σ^{(n)}`'s max is spelled `Finset.fold max 0`, which is total: it needs no nonemptiness side
condition, and since every summand is nonnegative it agrees with the source's `max` wherever the
source's `max` is defined (the exact-degree index set is empty only at `d = 0`, `n > 0`).

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-Sigma` (the `μ_n` and `Σ^{(n)}`
clauses), Step 2 of the proof of `lem:P08-sigma-deriv`.
-/

namespace GaussianSymbol

open Hermite

/-! ## `eq:P08-Sigma`'s `μ_n` -/

/-- **`eq:P08-Sigma`, the constant `μ_n`.** `μ_n = sup_{u ≥ 0} uⁿ e^{−u²/2} = n^{n/2} e^{−n/2}`,
transcribed as the closed form. Real (`rpow`) exponents, so `μ_0 = 1` holds by
`Real.rpow_zero`. -/
noncomputable def muConst (n : ℕ) : ℝ := (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)

@[simp]
theorem muConst_zero : muConst 0 = 1 := by
  rw [muConst]
  norm_num

theorem muConst_nonneg (n : ℕ) : 0 ≤ muConst n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_pos _).le

/-- The squared form of `μ_n`'s maximality: `wⁿ e^{−w} ≤ nⁿ e^{−n}` for `w ≥ 0`, a pure `ℕ`-power
inequality. At `n = 0` both sides read `e^{−w} ≤ 1`; for `n ≥ 1` it is `1 + x ≤ e^x` at
`x = w/n − 1`, raised to the `n`-th power. -/
theorem pow_mul_exp_neg_le (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    w ^ n * Real.exp (-w) ≤ (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simpa using h
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set c : ℝ := w / (n : ℝ) with hc
    have hc0 : 0 ≤ c := div_nonneg hw hnpos.le
    have hnc : (n : ℝ) * c = w := by rw [hc]; field_simp
    have hcle : c ≤ Real.exp (c - 1) := by
      have := Real.add_one_le_exp (c - 1)
      linarith
    have hcpow : c ^ n ≤ Real.exp (w - (n : ℝ)) := by
      calc c ^ n ≤ (Real.exp (c - 1)) ^ n := by gcongr
        _ = Real.exp ((n : ℝ) * (c - 1)) := by rw [Real.exp_nat_mul]
        _ = Real.exp (w - (n : ℝ)) := by rw [mul_sub, hnc, mul_one]
    have hwpow : w ^ n = (n : ℝ) ^ n * c ^ n := by rw [← mul_pow, hnc]
    calc w ^ n * Real.exp (-w) = (n : ℝ) ^ n * c ^ n * Real.exp (-w) := by rw [hwpow]
      _ ≤ (n : ℝ) ^ n * Real.exp (w - (n : ℝ)) * Real.exp (-w) := by
          have h1 : (0 : ℝ) ≤ (n : ℝ) ^ n := by positivity
          have h2 : (0 : ℝ) < Real.exp (-w) := Real.exp_pos _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow h1) h2.le
      _ = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf

/-- `μ_n² = nⁿ e^{−n}`: the closed form of `eq:P08-Sigma` squared, with the real exponent `n/2`
turned into the `ℕ` exponent `n`. -/
theorem muConst_sq (n : ℕ) : muConst n ^ 2 = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hn0]
    rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring]
    exact Real.rpow_natCast (n : ℝ) n
  have hexp : Real.exp (-(n : ℝ) / 2) ^ 2 = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [muConst, mul_pow, hpow, hexp]

/-- **`eq:P08-Sigma`'s `μ_n`, the pointwise bound.** `uⁿ e^{−u²/2} ≤ μ_n` for every `u ≥ 0`.

This is the form every estimate consumes — `lem:P08-sigma-deriv` at `u = ε⟨k,η⟩`, and
`lem:P08-H1` at `n = 1`. -/
theorem pow_mul_gaussian_le_muConst (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n * Real.exp (-u ^ 2 / 2) ≤ muConst n := by
  have hlhs : 0 ≤ u ^ n * Real.exp (-u ^ 2 / 2) :=
    mul_nonneg (pow_nonneg hu n) (Real.exp_pos _).le
  have hsq : (u ^ n * Real.exp (-u ^ 2 / 2)) ^ 2 = (u ^ 2) ^ n * Real.exp (-u ^ 2) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hcore : (u ^ n * Real.exp (-u ^ 2 / 2)) ^ 2 ≤ muConst n ^ 2 := by
    rw [hsq, muConst_sq]
    exact pow_mul_exp_neg_le n (sq_nonneg u)
  have h1 : u ^ n * Real.exp (-u ^ 2 / 2) = Real.sqrt ((u ^ n * Real.exp (-u ^ 2 / 2)) ^ 2) :=
    (Real.sqrt_sq hlhs).symm
  have h2 : muConst n = Real.sqrt (muConst n ^ 2) := (Real.sqrt_sq (muConst_nonneg n)).symm
  rw [h1, h2]
  exact Real.sqrt_le_sqrt hcore

/-- **`eq:P08-Sigma`'s `μ_n`, as a supremum.** `μ_n = max_{u ≥ 0} uⁿ e^{−u²/2}`, attained at
`u = √n` — the source's own display, with the maximum *attained* rather than merely bounded.

Stated for every `n`, `n = 0` included: there `μ_0 = 0^0 e^0 = 1` under the real-exponent
convention and the maximum of `e^{−u²/2}` on `[0,∞)` is `1` at `u = 0`, so the tex's separate
stipulation `μ_0 := 1` is the same number rather than an extra definition. -/
theorem muConst_isGreatest (n : ℕ) :
    IsGreatest ((fun u : ℝ => u ^ n * Real.exp (-u ^ 2 / 2)) '' Set.Ici 0) (muConst n) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
    have hpow : Real.sqrt (n : ℝ) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hn0]
      congr 1
      ring
    simp only []
    rw [hsq, hpow, muConst]
  · rintro x ⟨u, hu, rfl⟩
    exact pow_mul_gaussian_le_muConst n hu

/-! ## `eq:P08-Sigma`'s `Σ^{(n)}` -/

/-- **`eq:P08-Sigma`, the constant `Σ^{(n)}`.** `Σ^{(n)} = max_{|β| = n} κ_β · μ_n`.

**Depends only on `(d, n)` — never on `ε`.** That ε-independence *is* `lem:P08-sigma-deriv`'s
content and the whole reason P04's `O(ε)` commutator bound is useless here
(`rem:P08-P04-gap`): the commutator is always composed with `𝒟ₜ S_ε`, whose norm is `O(ε^{-1})`. -/
noncomputable def SigmaConst (d n : ℕ) : ℝ :=
  (Finset.Nat.antidiagonalTuple d n).fold max 0 fun β => hermiteSupConst β * muConst n

theorem SigmaConst_nonneg (d n : ℕ) : 0 ≤ SigmaConst d n :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- `Σ^{(n)}` dominates each of its terms — the form every estimate consumes. -/
theorem le_SigmaConst {d n : ℕ} {β : Fin d → ℕ} (hβ : ∑ j, β j = n) :
    hermiteSupConst β * muConst n ≤ SigmaConst d n :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨β, Finset.Nat.mem_antidiagonalTuple.mpr hβ, le_rfl⟩)

/-- **`Σ^{(0)} = 1`.** The exact-degree-zero index set is the single zero multi-index, `κ_0 = 1` and
`μ_0 = 1`. This is what makes `Γ_0 = 1` and hence `C_♯ = M₁` at `m = 0`, the normalization
`prop:P08-t0-failure` assumes. -/
theorem SigmaConst_zero (d : ℕ) : SigmaConst d 0 = 1 := by
  have hset : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext β
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton]
    constructor
    · intro h
      funext j
      have := (Finset.sum_eq_zero_iff (f := β) (s := Finset.univ)).mp h j (Finset.mem_univ j)
      simpa using this
    · intro h
      subst h
      simp
  rw [SigmaConst, hset, Finset.fold_singleton, hermiteSupConst_zero, muConst_zero]
  norm_num

end GaussianSymbol
