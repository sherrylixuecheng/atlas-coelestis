import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import LandauDamping.Parameters

/-!
# P07 slice 1 — the scalar gap-fillers

Four scalar inequalities that P07 (`IntakeTex/P07_energy_linear_background_pedantic.tex`)
uses and that neither this repo nor `AnalysisBase` already carried:

* the punctured-lattice half of `lem:P07-moving`, `⟨k⟩ ≤ √2 |k|` for `k ≠ 0`
  (`latticeBracket_le_sqrt_two_mul_latticeNorm`) and its moving-frequency consequence
  `eq:P07-moving-k`, `⟨k, tk⟩ ≤ √2 |k| ⟨t⟩`
  (`mixedBracket_onLine_le_sqrt_two_mul_latticeNorm_mul_jbr`);
* `lem:P07-exp-poly`, "exponential beats polynomial with an explicit constant":
  `A R^p + N log R ≤ μ R^q + C_ep` on `R ≥ 1` for `0 < p < q`, with `C_ep` given by the
  closed form `expPolyConst` transcribed verbatim from `eq:P07-exp-poly`
  (`rpow_add_natLog_le_rpow_add_expPolyConst`), and its Gevrey corollary
  `e^{λ⟨ξ⟩^s}⟨ξ⟩^N ≤ C e^{μ⟨ξ⟩^{s'}}` for `0 < s < s' ≤ 1` (`gevrey_rpow_mul_le_exp`).

## Regimes

Every statement below carries its regime in its own docstring. The two bracket lemmas are
**punctured**: they are false at `k = 0` (`⟨0⟩ = 1 > 0 = √2·|0|`). The `exp`-beats-poly
lemma is stated **on `R ≥ 1` only** — the logarithm term makes it false near `R = 0` — while its
weighted-AM–GM half (`rpow_le_half_mul_rpow_add_youngConst`) holds for all `R ≥ 0`.

## Proof route: no calculus

`eq:P07-exp-poly`'s tex proof locates two critical points by differentiation. The formalization
takes the equivalent route through two Mathlib inequalities, which reproduces **the same closed
form** `expPolyConst`:

* the `A R^p` term: weighted AM–GM (`Real.geom_mean_le_arith_mean2_weighted`) at weights
  `(p/q, 1 - p/q)`, evaluated at `x = (R/B)^q`, `y = 1`, with
  `B = (2Ap/(μq))^{1/(q-p)}` — i.e. the tex's critical point `R₁`;
* the `N log R` term: `Real.log_le_sub_one_of_pos` applied to `R^q / c` with
  `c = 2N/(μq)` — i.e. `R₂^q`, the tex's second critical point.

## Promotion status

**None of this is Landau-damping-specific.** The blueprint proposes items 1–2 for
`AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket` and items 3–4 for a new
`AnalysisBase.Analysis.ExpBeatsPoly`; they land here because the cross-repo round trip is a
scheduled batch (register entry `M-batch`), not because they belong to the paper layer. The
module is written to the promotion standard: nothing below mentions `LDParameters`, `lam`,
or any P0x object.
-/

namespace LandauDamping.Background

open CylinderFourier

/-! ## Item 1 — `lem:P07-moving`, `eq:P07-moving-k` (second half) -/

/-- **`lem:P07-moving`, `eq:P07-moving-k` (second half).** On the *punctured* lattice,
`⟨k⟩ ≤ √2 |k|`.

Regime: `k ≠ 0` only. It fails at `k = 0`, where the left side is `1` and the right side `0`.
The mechanism is that a nonzero integer vector has `|k|² ≥ 1`
(`CylinderFourier.one_le_latticeNorm_sq`), so `1 + |k|² ≤ 2|k|²`. -/
theorem latticeBracket_le_sqrt_two_mul_latticeNorm {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    latticeBracket k ≤ Real.sqrt 2 * latticeNorm k := by
  have h1 : (1 : ℝ) ≤ latticeNorm k ^ 2 := one_le_latticeNorm_sq hk
  have hnn : 0 ≤ latticeNorm k := latticeNorm_nonneg k
  have hsq : 1 + latticeNorm k ^ 2 ≤ 2 * latticeNorm k ^ 2 := by linarith
  calc latticeBracket k = Real.sqrt (1 + latticeNorm k ^ 2) := latticeBracket_eq_sqrt k
    _ ≤ Real.sqrt (2 * latticeNorm k ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * latticeNorm k := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hnn]

/-! ## Item 2 — `lem:P07-moving`, `eq:P07-moving-k` -/

/-- **`lem:P07-moving`, `eq:P07-moving-k`.** The bracket of the moving frequency on the
*punctured* lattice: `⟨k, tk⟩ ≤ √2 |k| ⟨t⟩`, with `⟨t⟩ = √(1 + t²)`.

Regime: `k ≠ 0`, every real `t` (the source states `t ≥ 0`; positivity of `t` is not used,
so the Lean statement holds on all of `ℝ`). Chains item 1 into the base's unpunctured
`CylinderFourier.mixedBracket_onLine_le_latticeBracket_mul` (`⟨k,tk⟩ ≤ ⟨k⟩⟨t⟩`). -/
theorem mixedBracket_onLine_le_sqrt_two_mul_latticeNorm_mul_jbr {d : ℕ} {k : Fin d → ℤ}
    (hk : k ≠ 0) (t : ℝ) :
    mixedBracket k (t • latticeToEuclidean k)
      ≤ Real.sqrt 2 * latticeNorm k * Real.sqrt (1 + t ^ 2) := by
  have hjbr : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  calc mixedBracket k (t • latticeToEuclidean k)
      ≤ latticeBracket k * Real.sqrt (1 + t ^ 2) :=
        mixedBracket_onLine_le_latticeBracket_mul t k
    _ ≤ Real.sqrt 2 * latticeNorm k * Real.sqrt (1 + t ^ 2) :=
        mul_le_mul_of_nonneg_right (latticeBracket_le_sqrt_two_mul_latticeNorm hk) hjbr

/-! ## Item 3 — `lem:P07-exp-poly`, `eq:P07-exp-poly` -/

/-- **`eq:P07-exp-poly`'s constant `C_ep`, transcribed verbatim.**

`C_ep(p, q, A, N, μ) := A(1 - p/q)(2Ap/(μq))^{p/(q-p)} + [N/q · log(2N/(μq)) - N/q]_+`

with `[·]_+ = max 0 ·`. The tex's parenthetical "the bracket is read as `0` if `N = 0`" is
automatic here: at `N = 0` Mathlib's `Real.log 0 = 0`, so the bracketed expression is `0` and
`max 0 0 = 0`.

Total in all five arguments — the source's ranges `0 < p < q`, `A > 0`, `N ≥ 0`, `μ > 0` enter
only as hypotheses of the lemmas that use it. -/
noncomputable def expPolyConst (p q A N μ : ℝ) : ℝ :=
  A * (1 - p / q) * (2 * A * p / (μ * q)) ^ (p / (q - p))
    + max 0 (N / q * Real.log (2 * N / (μ * q)) - N / q)

/-- `0 ≤ C_ep`.

Regime: `0 < p ≤ q`, `0 ≤ A`, `0 < μ`. The second summand is a `max 0`, hence nonnegative
unconditionally; the first needs `p ≤ q` (for `1 - p/q ≥ 0`) and a nonnegative rpow base,
which is what `0 ≤ A`, `0 < p`, `0 < μ`, `0 < q` supply. -/
theorem expPolyConst_nonneg {p q A N μ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hA : 0 ≤ A)
    (hmu : 0 < μ) : 0 ≤ expPolyConst p q A N μ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hbase : 0 ≤ 2 * A * p / (μ * q) := by positivity
  have h1 : 0 ≤ 1 - p / q := by
    have : p / q ≤ 1 := (div_le_one hq).mpr hpq
    linarith
  have hfirst : 0 ≤ A * (1 - p / q) * (2 * A * p / (μ * q)) ^ (p / (q - p)) :=
    mul_nonneg (mul_nonneg hA h1) (Real.rpow_nonneg hbase _)
  have hsecond : 0 ≤ max 0 (N / q * Real.log (2 * N / (μ * q)) - N / q) := le_max_left _ _
  exact add_nonneg hfirst hsecond

/-- **`eq:P07-exp-poly`, half (i)** — the power term, by weighted AM–GM.

`A R^p ≤ (μ/2) R^q + A(1 - p/q)(2Ap/(μq))^{p/(q-p)}` for **every `R ≥ 0`**.

Regime: `0 < p < q`, `0 < A`, `0 < μ`; no lower bound on `R` is needed. The tex maximizes
`ψ₁(R) = AR^p - (μ/2)R^q` at `R₁ = (2Ap/(μq))^{1/(q-p)}`; here `R₁` appears as `B` and the
maximization is replaced by `Real.geom_mean_le_arith_mean2_weighted` at weights
`(p/q, 1 - p/q)` evaluated at `((R/B)^q, 1)`. Both routes yield the same constant
`A(1 - p/q)B^p`. -/
theorem rpow_le_half_mul_rpow_add_youngConst {p q A μ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hA : 0 < A) (hmu : 0 < μ) {R : ℝ} (hR : 0 ≤ R) :
    A * R ^ p ≤ μ / 2 * R ^ q + A * (1 - p / q) * (2 * A * p / (μ * q)) ^ (p / (q - p)) := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  set c : ℝ := 2 * A * p / (μ * q) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set B : ℝ := c ^ (1 / (q - p)) with hBdef
  have hB : 0 < B := Real.rpow_pos_of_pos hc _
  -- `B^(q-p) = c` and `B^p = c^(p/(q-p))`
  have hBqp : B ^ (q - p) = c := by
    rw [hBdef, ← Real.rpow_mul hc.le, one_div_mul_cancel (ne_of_gt hqp), Real.rpow_one]
  have hBp : B ^ p = c ^ (p / (q - p)) := by
    rw [hBdef, ← Real.rpow_mul hc.le]
    congr 1
    field_simp
  -- weighted AM–GM at `x = (R/B)^q`, `y = 1`, weights `(p/q, 1 - p/q)`
  set x : ℝ := (R / B) ^ q with hxdef
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hw1 : 0 ≤ p / q := by positivity
  have hw2 : 0 ≤ 1 - p / q := by
    have : p / q ≤ 1 := (div_le_one hq).mpr hpq.le
    linarith
  have hwsum : p / q + (1 - p / q) = 1 := by ring
  have hyoung : x ^ (p / q) * (1 : ℝ) ^ (1 - p / q) ≤ p / q * x + (1 - p / q) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx zero_le_one hwsum
  -- identify `x ^ (p/q) = (R/B)^p`
  have hxp : x ^ (p / q) = (R / B) ^ p := by
    rw [hxdef, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  rw [hxp, Real.one_rpow, mul_one, mul_one] at hyoung
  -- unfold the quotients
  have hdivp : (R / B) ^ p = R ^ p / B ^ p := Real.div_rpow hR hB.le p
  have hdivq : (R / B) ^ q = R ^ q / B ^ q := Real.div_rpow hR hB.le q
  rw [hdivp] at hyoung
  rw [hxdef, hdivq] at hyoung
  -- multiply through by `A * B^p > 0`
  have hBppos : 0 < B ^ p := Real.rpow_pos_of_pos hB _
  have hBqpos : 0 < B ^ q := Real.rpow_pos_of_pos hB _
  have hmul := mul_le_mul_of_nonneg_left hyoung (by positivity : (0 : ℝ) ≤ A * B ^ p)
  -- the coefficient identity `A * B^p * (p/q) / B^q = μ/2`
  have hBratio : B ^ p / B ^ q = 1 / c := by
    have hsplit : B ^ q = B ^ p * B ^ (q - p) := by
      rw [← Real.rpow_add hB]; ring_nf
    rw [hsplit, hBqp]
    field_simp
  have hcoeff : A * B ^ p * (p / q * (R ^ q / B ^ q)) = μ / 2 * R ^ q := by
    have hcval : c = 2 * A * p / (μ * q) := hcdef
    calc A * B ^ p * (p / q * (R ^ q / B ^ q))
        = A * (p / q) * (B ^ p / B ^ q) * R ^ q := by ring
      _ = A * (p / q) * (1 / c) * R ^ q := by rw [hBratio]
      _ = μ / 2 * R ^ q := by
          rw [hcval]
          field_simp
  calc A * R ^ p = A * B ^ p * (R ^ p / B ^ p) := by field_simp
    _ ≤ A * B ^ p * (p / q * (R ^ q / B ^ q) + (1 - p / q)) := hmul
    _ = μ / 2 * R ^ q + A * (1 - p / q) * B ^ p := by
        rw [mul_add, hcoeff]; ring
    _ = μ / 2 * R ^ q + A * (1 - p / q) * c ^ (p / (q - p)) := by rw [hBp]

/-- **`eq:P07-exp-poly`, half (ii)** — the logarithmic term.

`N log R ≤ (μ/2) R^q + [N/q · log(2N/(μq)) - N/q]_+` for **`R ≥ 1`**.

Regime: `0 ≤ N`, `0 < q`, `0 < μ`, `R ≥ 1`. The tex maximizes
`ψ₂(R) = N log R - (μ/2)R^q` over `[1, ∞)` at `R₂ = (2N/(μq))^{1/q}`, distinguishing
`R₂ ≤ 1` from `R₂ > 1`; here both cases are absorbed by `max 0` and the single Mathlib
inequality `log y ≤ y - 1` applied at `y = R^q / c`, `c = 2N/(μq) = R₂^q`. -/
theorem natLog_le_half_mul_rpow_add_logConst {q N μ : ℝ} (hq : 0 < q) (hN : 0 ≤ N)
    (hmu : 0 < μ) {R : ℝ} (hR : 1 ≤ R) :
    N * Real.log R ≤ μ / 2 * R ^ q + max 0 (N / q * Real.log (2 * N / (μ * q)) - N / q) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRq : 0 < R ^ q := Real.rpow_pos_of_pos hRpos _
  rcases eq_or_lt_of_le hN with hN0 | hNpos
  · -- `N = 0`: the left side vanishes and both right-hand summands are nonnegative
    rw [← hN0]
    have h1 : (0 : ℝ) ≤ μ / 2 * R ^ q := by positivity
    have h2 : (0 : ℝ) ≤ max 0 (0 / q * Real.log (2 * 0 / (μ * q)) - 0 / q) := le_max_left _ _
    simpa using add_nonneg h1 h2
  · set c : ℝ := 2 * N / (μ * q) with hcdef
    have hc : 0 < c := by rw [hcdef]; positivity
    -- `log (R^q / c) ≤ R^q / c - 1`
    have hlog : Real.log (R ^ q / c) ≤ R ^ q / c - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log (R ^ q / c) = q * Real.log R - Real.log c := by
      rw [Real.log_div (ne_of_gt hRq) (ne_of_gt hc), Real.log_rpow hRpos]
    -- scale by `N / q > 0`
    have hNq : 0 < N / q := by positivity
    have hscaled : N / q * (q * Real.log R - Real.log c)
        ≤ N / q * (R ^ q / c - 1) := by
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_left hlog hNq.le
    have hlhs : N / q * (q * Real.log R) = N * Real.log R := by field_simp
    -- the coefficient identity `(N/q) / c = μ/2`
    have hcoeff : N / q * (R ^ q / c) = μ / 2 * R ^ q := by
      rw [hcdef]
      field_simp
    have hkey : N * Real.log R
        ≤ μ / 2 * R ^ q + (N / q * Real.log c - N / q) := by
      have := hscaled
      rw [mul_sub, mul_sub, hlhs, hcoeff] at this
      linarith
    exact hkey.trans (by
      have : N / q * Real.log c - N / q
          ≤ max 0 (N / q * Real.log (2 * N / (μ * q)) - N / q) := by
        rw [hcdef] at *
        exact le_max_right _ _
      linarith)

/-- **`lem:P07-exp-poly` / `eq:P07-exp-poly`** — exponential beats polynomial, with the
explicit constant `expPolyConst`:

`A R^p + N log R ≤ μ R^q + C_ep(p, q, A, N, μ)`   for all `R ≥ 1`.

Regime: `0 < p < q`, `0 < A`, `0 ≤ N`, `0 < μ`, and **`R ≥ 1`** (the logarithm term makes the
statement false for small `R`). The constant is `eq:P07-exp-poly`'s closed form verbatim,
positive part included; it is bound **outside** the `∀ R`, as the source's quantifier order
requires. The proof is the tex's own split `μ = μ/2 + μ/2` into
`rpow_le_half_mul_rpow_add_youngConst` and `natLog_le_half_mul_rpow_add_logConst`. -/
theorem rpow_add_natLog_le_rpow_add_expPolyConst {p q A N μ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hA : 0 < A) (hN : 0 ≤ N) (hmu : 0 < μ) {R : ℝ} (hR : 1 ≤ R) :
    A * R ^ p + N * Real.log R ≤ μ * R ^ q + expPolyConst p q A N μ := by
  have hq : 0 < q := hp.trans hpq
  have h1 := rpow_le_half_mul_rpow_add_youngConst hp hpq hA hmu
    (le_trans zero_le_one hR : (0 : ℝ) ≤ R)
  have h2 := natLog_le_half_mul_rpow_add_logConst hq hN hmu hR
  rw [expPolyConst]
  linarith

/-! ## Item 4 — `lem:P07-exp-poly`, the "Consequently" clause -/

set_option linter.unusedVariables false in
/-- **`lem:P07-exp-poly`, the "Consequently" clause.** For `0 < s < s' ≤ 1` there is a single
positive constant `C` — chosen **before** `ξ`, per the uniform-by-type rule — with

`e^{λ⟨ξ⟩^s} ⟨ξ⟩^N ≤ C e^{μ⟨ξ⟩^{s'}}`   for every `ξ ∈ ℝ^d`.

Regime: `0 < s`, `s < s'`, `s' ≤ 1`, `0 < λ`, `0 < μ`, `0 ≤ N`; all `ξ`. The witness is
`C = exp (expPolyConst s s' λ N μ)`, obtained by applying
`rpow_add_natLog_le_rpow_add_expPolyConst` at `R = ⟨ξ⟩ ≥ 1` and exponentiating; `⟨ξ⟩^N` is
turned into `exp (N log ⟨ξ⟩)` by `Real.rpow_def_of_pos`.

The hypothesis `s' ≤ 1` is carried because the source states the clause on `0 < s < s' ≤ 1`;
the proof does not consume it (only `s < s'` is used), hence the linter suppression. -/
theorem gevrey_rpow_mul_le_exp {d : ℕ} {s s' lam μ N : ℝ} (hs : 0 < s) (hss' : s < s')
    (hs'1 : s' ≤ 1) (hlam : 0 < lam) (hmu : 0 < μ) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ N ≤ C * Real.exp (μ * jbr ξ ^ s') := by
  refine ⟨Real.exp (expPolyConst s s' lam N μ), Real.exp_pos _, fun ξ => ?_⟩
  have hR1 : (1 : ℝ) ≤ jbr ξ := one_le_jbr ξ
  have hRpos : 0 < jbr ξ := jbr_pos ξ
  have hpow : jbr ξ ^ N = Real.exp (N * Real.log (jbr ξ)) := by
    rw [Real.rpow_def_of_pos hRpos, mul_comm]
  have hkey := rpow_add_natLog_le_rpow_add_expPolyConst hs hss' hlam hN hmu hR1
  calc Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ N
      = Real.exp (lam * jbr ξ ^ s + N * Real.log (jbr ξ)) := by
        rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (μ * jbr ξ ^ s' + expPolyConst s s' lam N μ) := Real.exp_le_exp.mpr hkey
    _ = Real.exp (expPolyConst s s' lam N μ) * Real.exp (μ * jbr ξ ^ s') := by
        rw [Real.exp_add]; ring

end LandauDamping.Background
