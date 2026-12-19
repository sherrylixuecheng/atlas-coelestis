import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.Geometry.PeriodicBox
import LandauDamping.Parameters

/-!
# Scalar Gevrey symbols `A`, `B` (D2, scalar form)

This module formalizes definition **D2** of the `bootstrap_norms_and_parameters`
packet (P01), in its *scalar* (symbol) form only. The operator forms `A(t, ∇)`,
`B(t, ∇)` on the mixed carrier `𝕋^d × ℝ^d` are part of the deferred concrete
representation (M009) and are **not** built here (Q-LEAN-2).

The scalar symbols are defined on the coefficient-side mixed frequency space
`ℤ^d × ℝ^d` via the mixed bracket `⟨k,η⟩` of
`AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket` (reused, not rebuilt) and the
Gevrey radius `λ` of `LandauDamping.Parameters`:

```
A(t; k, η) = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^σ
B(t; k, η) = ⟨k,η⟩ · A(t; k, η)   ( = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+1) ).
```

Real powers use `Real.rpow` with base `⟨k,η⟩ ≥ 1 > 0`.

Main declarations:

* `LandauDamping.symbolA` — the scalar symbol `A` (D2).
* `LandauDamping.symbolB` — the scalar symbol `B = ⟨k,η⟩ · A` (D2).
* `LandauDamping.symbolA_pos` — `0 < A`.
* `LandauDamping.symbolB_pos` — `0 < B`.
* `LandauDamping.symbolB_eq` — the closed form `B = exp(…) · ⟨k,η⟩^(σ+1)`.

## Migration notes — the velocity-frequency type

The source states the symbols with `η : PDEGeometry.X n = Fin n → ℝ`, whose Mathlib norm is
the **sup** norm; the bracket was therefore spelled out coordinatewise as
`√(1 + latticeFreqSq k + etaFreqSq η)`. `AnalysisBase` carries the same real number as
`CylinderFourier.mixedBracket k η = √(1 + latticeNorm k ^ 2 + ‖η‖ ^ 2)` with
`η : EuclideanSpace ℝ (Fin n) = WithLp 2 (Fin n → ℝ)`, i.e. the ℓ²-structured space, so that
`‖η‖` *is* the source's `|η|`. Every statement below is re-typed accordingly and is otherwise
verbatim; the formula, the constants and the hypothesis lists are unchanged.

Reuse map for the proofs:

| source | here |
|---|---|
| `MixedFrequencyWeights.mixedBracket` | `CylinderFourier.mixedBracket` |
| `MixedBracketGeometry.mixedBracket_add_le` | `CylinderFourier.mixedBracket_add_le` |
| `MixedBracketGeometry.mixedBracket_peetre` | `CylinderFourier.mixedBracket_peetre` |
| `MixedBracketGeometry.rpow_mono` | `Real.rpow_le_rpow` (Mathlib) |
| `MixedBracketGeometry.rpow_add_le` | `Real.rpow_add_le_add_rpow` (Mathlib) |

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreySymbols.lean` at TestProject tag
`phase4-reference`. Statements and proofs verbatim modulo the `η` re-typing above and the
lemma-name substitutions in the table.
-/

namespace LandauDamping

open PeriodicBox CylinderFourier

/-- **D2 — scalar Gevrey symbol `A`.** On the mixed frequency space `ℤ^d × ℝ^d`,
`A(t; k, η) = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^σ`, with the mixed bracket `⟨k,η⟩`
and real powers via `Real.rpow` (base `⟨k,η⟩ ≥ 1 > 0`). -/
noncomputable def symbolA {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (lam P t * (mixedBracket k η) ^ P.s) * (mixedBracket k η) ^ P.sigma

/-- **D2 — scalar Gevrey symbol `B`.** `B(t; k, η) = ⟨k,η⟩ · A(t; k, η)`. -/
noncomputable def symbolB {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mixedBracket k η * symbolA P t k η

/-- The closed form `B = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+1)`. -/
theorem symbolB_eq {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    symbolB P t k η
      = Real.exp (lam P t * (mixedBracket k η) ^ P.s) * (mixedBracket k η) ^ (P.sigma + 1) := by
  have hpos := mixedBracket_pos k η
  rw [symbolB, symbolA, Real.rpow_add hpos, Real.rpow_one]
  ring

/-- **`B` is the base's mixed Sobolev–Gevrey weight at Sobolev order `σ+1`.** The two differ
only by the order of the two factors:
`sobolevGevreyWeight (σ+1) λ s (k, η) = ⟨k,η⟩^{σ+1} · exp(λ⟨k,η⟩^s)` while
`symbolB P t k η = exp(λ(t)⟨k,η⟩^s) · ⟨k,η⟩^{σ+1}`.

This is the bridge that lets P07's parameter-free statements (stated over the base weight, per
`rem:P07-unused-params`) be specialized to a caller holding an `LDParameters`. -/
theorem symbolB_eq_sobolevGevreyWeight {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    symbolB P t k η = sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
  rw [symbolB_eq, sobolevGevreyWeight]
  ring

/-- **D2 positivity.** `0 < A`: a product of the strictly positive `exp` factor and
the strictly positive `rpow` factor (`⟨k,η⟩ > 0`). -/
theorem symbolA_pos {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : 0 < symbolA P t k η :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mixedBracket_pos k η) _)

/-- **D2 positivity.** `0 < B`: the bracket `⟨k,η⟩ > 0` times the positive symbol `A`. -/
theorem symbolB_pos {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : 0 < symbolB P t k η :=
  mul_pos (mixedBracket_pos k η) (symbolA_pos P t k η)

/-- **MR3 — pointwise symbol domination (`lem:P01-symbol-domination`), same-exponent form.**
At `t = 0` the scalar symbol `B` is dominated by the *initial-data* Gevrey weight, at the
**same** Gevrey exponent `P.s` throughout (not the `P.sstar` the source's comparison weight
carries):

```
B(0; k, η) = exp(λ(0) · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+1)
           ≤ exp(λ₁ · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+b+5).
```

Factorized (representation-free) proof, using only `⟨k,η⟩ ≥ 1`:

* *exp factor* — `λ(0) · x^s ≤ λ₁ · x^s`, from `λ(0) < λ₁` alone (`lam_zero_lt_lam1`) — no
  exponent widening is needed or used;
* *rpow factor* — `x^(σ+1) ≤ x^(σ+b+5)`, since `σ+1 ≤ σ+b+5` (only `b > -4` is used)
  and `x ≥ 1`;

both factors are nonnegative, so the products compare. **This is strictly tighter than the
former `P.sstar`-typed conclusion** (`x^s ≤ x^{sstar}` for `x ≥ 1`, so the same-exponent bound
implies the old one) — measured 2026-09-04 while pricing `MATH-MAIN-same-exponent`: the
`x^s ≤ x^{sstar}` widening this lemma previously ended with was never needed to close the
comparison, only to match `gevreyNormSharp`'s (also now retyped) target weight. -/
theorem symbolB_zero_le {d : ℕ} (P : LDParameters d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    symbolB P 0 k η
      ≤ Real.exp (P.lam1 * (mixedBracket k η) ^ P.s)
          * (mixedBracket k η) ^ (P.sigma + P.b + 5) := by
  rw [symbolB_eq]
  set x := mixedBracket k η with hx
  have hx1 : 1 ≤ x := one_le_mixedBracket k η
  have hxpos : 0 < x := mixedBracket_pos k η
  have hxs_nonneg : 0 ≤ x ^ P.s := (Real.rpow_pos_of_pos hxpos _).le
  have hexp : Real.exp (lam P 0 * x ^ P.s) ≤ Real.exp (P.lam1 * x ^ P.s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (lam_zero_lt_lam1 P).le hxs_nonneg)
  -- rpow factor: `x^(σ+1) ≤ x^(σ+b+5)` via `σ+1 ≤ σ+b+5` (only `b > -4` used)
  have hrpow : x ^ (P.sigma + 1) ≤ x ^ (P.sigma + P.b + 5) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [P.hb])
  -- multiply the two nonnegative-factor inequalities
  exact mul_le_mul hexp hrpow (Real.rpow_nonneg hxpos.le _) (Real.exp_pos _).le

/-! ## P03 packet_001 M006: mixed subadditivity + `symbolA` product bound (`lemma_005`)

Two facts consumed by the P03 Gevrey multiplier algebra:

* **M006(i)** `mixedBracket_rpow_add_le` — subadditivity of the `s`-power of the mixed
  bracket, `⟨k₁+k₂,η₁+η₂⟩^s ≤ ⟨k₁,η₁⟩^s + ⟨k₂,η₂⟩^s` for `0 ≤ s ≤ 1`, obtained from
  the mixed triangle inequality `CylinderFourier.mixedBracket_add_le` composed with
  `Real.rpow_le_rpow` and the bare-`ℝ` subadditivity `Real.rpow_add_le_add_rpow`.
* **M006(ii)** `symbolA_add_le` — the additive-split product bound for `symbolA`, which
  splits the value on a sum of mixed frequencies into an exponential factor (controlled
  by M006(i) with `λ(t) ≥ 0`) and a `⟨·⟩^σ` factor (controlled by the Peetre bound
  `CylinderFourier.mixedBracket_peetre` raised to the `σ`-power). -/

/-- **P03 M006(i) — mixed-bracket `s`-power subadditivity.** For `0 ≤ s ≤ 1`,
`⟨k₁+k₂, η₁+η₂⟩^s ≤ ⟨k₁,η₁⟩^s + ⟨k₂,η₂⟩^s`.  The mixed triangle inequality
`CylinderFourier.mixedBracket_add_le` raised to the (monotone) `s`-power, then the
bare-`ℝ` subadditivity `Real.rpow_add_le_add_rpow`. -/
theorem mixedBracket_rpow_add_le {d n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (k₁ k₂ : LatticeVec d) (η₁ η₂ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (k₁ + k₂) (η₁ + η₂) ^ s
      ≤ mixedBracket k₁ η₁ ^ s + mixedBracket k₂ η₂ ^ s := by
  have htri : mixedBracket (k₁ + k₂) (η₁ + η₂) ≤ mixedBracket k₁ η₁ + mixedBracket k₂ η₂ :=
    CylinderFourier.mixedBracket_add_le k₁ k₂ η₁ η₂
  have hbnn : 0 ≤ mixedBracket (k₁ + k₂) (η₁ + η₂) := mixedBracket_nonneg _ _
  calc mixedBracket (k₁ + k₂) (η₁ + η₂) ^ s
      ≤ (mixedBracket k₁ η₁ + mixedBracket k₂ η₂) ^ s :=
        Real.rpow_le_rpow hbnn htri hs0
    _ ≤ mixedBracket k₁ η₁ ^ s + mixedBracket k₂ η₂ ^ s :=
        Real.rpow_add_le_add_rpow (mixedBracket_nonneg _ _) (mixedBracket_nonneg _ _) hs0 hs1

/-- **P03 M006(ii) — `symbolA` additive-split product bound.** Unfolding
`symbolA P t k η = exp(λ(t)·⟨k,η⟩^s)·⟨k,η⟩^σ`, the value on a sum of mixed frequencies
factors multiplicatively:
```
A(t; k₁+k₂, η₁+η₂)
  ≤ 2^(σ/2) · A(t; k₁, η₁) · exp(λ(t)·⟨k₂,η₂⟩^s) · ⟨k₂,η₂⟩^σ.
```
The `exp` factor uses M006(i) `mixedBracket_rpow_add_le` scaled by `λ(t) ≥ 0` with
`Real.exp_add`; the `⟨·⟩^σ` factor uses the Peetre bound
`CylinderFourier.mixedBracket_peetre` raised to the `σ`-power, with
`(√2)^σ = 2^(σ/2)`.  Here `λ(t) ≥ 0` is `lam_pos`, which holds at every real `t`, and
`0 ≤ s ≤ 1`, `0 ≤ σ` come from the parameter hierarchy. -/
theorem symbolA_add_le {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k₁ k₂ : LatticeVec d) (η₁ η₂ : EuclideanSpace ℝ (Fin d)) :
    symbolA P t (k₁ + k₂) (η₁ + η₂)
      ≤ 2 ^ (P.sigma / 2) * symbolA P t k₁ η₁
          * Real.exp (lam P t * mixedBracket k₂ η₂ ^ P.s)
          * mixedBracket k₂ η₂ ^ P.sigma := by
  have hs0 : 0 ≤ P.s := by linarith [P.hs_lo]
  have hs1 : P.s ≤ 1 := (P.hs.trans_le P.hsstar).le
  have hσ : 0 ≤ P.sigma := by
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith [P.hsigma, P.hb, hd]
  have hlam0 : 0 ≤ lam P t := (lam_pos P t).le
  have hb1nn : 0 ≤ mixedBracket k₁ η₁ := mixedBracket_nonneg _ _
  have hb2nn : 0 ≤ mixedBracket k₂ η₂ := mixedBracket_nonneg _ _
  have hbnn : 0 ≤ mixedBracket (k₁ + k₂) (η₁ + η₂) := mixedBracket_nonneg _ _
  -- M006(i): `s`-power subadditivity
  have hi : mixedBracket (k₁ + k₂) (η₁ + η₂) ^ P.s
      ≤ mixedBracket k₁ η₁ ^ P.s + mixedBracket k₂ η₂ ^ P.s :=
    mixedBracket_rpow_add_le hs0 hs1 k₁ k₂ η₁ η₂
  -- M005(i): Peetre submultiplicativity (to be raised to `σ`)
  have hpeetre : mixedBracket (k₁ + k₂) (η₁ + η₂)
      ≤ Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂ :=
    CylinderFourier.mixedBracket_peetre k₁ k₂ η₁ η₂
  unfold symbolA
  set σ := P.sigma with hσdef
  set s := P.s with hsdef
  set ℓ := lam P t with hℓdef
  set b := mixedBracket (k₁ + k₂) (η₁ + η₂) with hbdef
  set b₁ := mixedBracket k₁ η₁ with hb1def
  set b₂ := mixedBracket k₂ η₂ with hb2def
  -- exp factor: `exp(ℓ·b^s) ≤ exp(ℓ·b₁^s)·exp(ℓ·b₂^s)`
  have hexp : Real.exp (ℓ * b ^ s) ≤ Real.exp (ℓ * b₁ ^ s) * Real.exp (ℓ * b₂ ^ s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc ℓ * b ^ s ≤ ℓ * (b₁ ^ s + b₂ ^ s) := mul_le_mul_of_nonneg_left hi hlam0
      _ = ℓ * b₁ ^ s + ℓ * b₂ ^ s := by ring
  -- Peetre σ-power factor: `b^σ ≤ 2^(σ/2)·b₁^σ·b₂^σ`
  have hsqrt2 : (Real.sqrt 2) ^ σ = (2 : ℝ) ^ (σ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpow : b ^ σ ≤ 2 ^ (σ / 2) * b₁ ^ σ * b₂ ^ σ := by
    calc b ^ σ ≤ (Real.sqrt 2 * b₁ * b₂) ^ σ := Real.rpow_le_rpow hbnn hpeetre hσ
      _ = (Real.sqrt 2) ^ σ * b₁ ^ σ * b₂ ^ σ := by
          rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) hb1nn) hb2nn,
            Real.mul_rpow (Real.sqrt_nonneg 2) hb1nn]
      _ = 2 ^ (σ / 2) * b₁ ^ σ * b₂ ^ σ := by rw [hsqrt2]
  -- assemble the two nonnegative-factor bounds and rearrange
  have key : Real.exp (ℓ * b ^ s) * b ^ σ
      ≤ (Real.exp (ℓ * b₁ ^ s) * Real.exp (ℓ * b₂ ^ s)) * (2 ^ (σ / 2) * b₁ ^ σ * b₂ ^ σ) :=
    mul_le_mul hexp hpow (Real.rpow_nonneg hbnn σ)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  exact key.trans (le_of_eq (by ring))

/-! ## P03 packet_001 M007: `symbolA` / `symbolB` product multiplier rule (`lemma_006`)

The additive-split (`k = (k-ℓ)+ℓ`, `η = (η-ξ)+ξ`) form of the product bounds, as consumed
by the P03 Gevrey multiplier algebra:

* **M007 eq:A-prodA** `symbolA_prod_le` — `symbolA` split-shift multiplier bound, a direct
  reindexing of M006(ii) `symbolA_add_le` through `(k-ℓ)+ℓ = k`, `(η-ξ)+ξ = η`.
* **M007 eq:A-prodB** `symbolB_prod_le` — the `symbolB = ⟨·⟩·A` variant, obtained from
  `symbolA_prod_le` and the M005(i) Peetre bound
  `CylinderFourier.mixedBracket_peetre`; the constant `2^((σ+1)/2)` arises as
  `√2 · 2^(σ/2)` and the weight `⟨ℓ,ξ⟩^(σ+1)` as `⟨ℓ,ξ⟩ · ⟨ℓ,ξ⟩^σ`. -/

/-- **P03 M007 (eq:A-prodA) — `symbolA` split-shift product bound.**
`A(t; k, η) ≤ 2^(σ/2) · A(t; k-ℓ, η-ξ) · exp(λ(t)·⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^σ`.
This is M006(ii) `symbolA_add_le` applied to the additive split `k = (k-ℓ)+ℓ`,
`η = (η-ξ)+ξ`. -/
theorem symbolA_prod_le {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k ℓ : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin d)) :
    symbolA P t k η
      ≤ 2 ^ (P.sigma / 2) * symbolA P t (k - ℓ) (η - ξ)
          * Real.exp (lam P t * mixedBracket ℓ ξ ^ P.s)
          * mixedBracket ℓ ξ ^ P.sigma := by
  have hk : (k - ℓ) + ℓ = k := by abel
  have hη : (η - ξ) + ξ = η := by abel
  have hA := symbolA_add_le P t (k - ℓ) ℓ (η - ξ) ξ
  rw [hk, hη] at hA
  exact hA

/-- **`lem:P11-symbol-split` (`eq:P11-symbol-split`) — the Gevrey–Sobolev weight splitting rule
at a free Sobolev order `r ≥ 0`.** P11 item 1.

`W_{r,λ,s}(k, η) ≤ 2^(r/2) · W_{r,λ,s}(k-ℓ, η-ξ) · exp(λ⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^r`.

Regime: `0 ≤ r`, `0 ≤ s ≤ 1`, `0 ≤ λ`; every `k, ℓ, η, ξ`, every dimension pair `(d, n)`.
**Nothing else is used**, which is `rem:P07-unused-params`' requirement: importing P01's
hierarchy (`1/3 < s`, `d/2 < m`, `6 < b`, `b+d+10 < σ`) would make the statement strictly
weaker than the mathematics.

This *generalizes* P07 item 5, which was the case `r = σ + 1`; `symbolB_prod_le_of_bare` below
is now a one-line corollary, so the repo carries one proof of the inequality rather than two.
`N8` of the P11 source is binding here: there is **one** symbol class and three instances
(`𝖠 = W_{σ,λ(t),s}`, `𝖡 = W_{σ+1,λ(t),s}`, `𝖣 = W_{σ+b+5,λ₁,s_*}`), and the free order `r`
is what lets a single lemma serve all three.

The source writes the added form `Ψ(X+Y) ≤ 2^{r/2}Ψ(X)e^{λ⟨Y⟩^s}⟨Y⟩^r`; the subtracted form
below is the same statement after `abel` (`X = (k-ℓ, η-ξ)`, `Y = (ℓ, ξ)`) and is the one every
call site wants.

Two nonnegative-factor bounds multiplied: the Peetre bound
`CylinderFourier.mixedBracket_peetre` raised to the `r`-power (constant
`(√2)^r = 2^{r/2}`), and `mixedBracket_rpow_add_le` scaled by `λ ≥ 0` and exponentiated. -/
theorem sobolevGevreyWeight_prod_le_of_bare {d n : ℕ} {r s lam : ℝ} (hr : 0 ≤ r) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (k ℓ : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight r lam s k η
      ≤ 2 ^ (r / 2) * sobolevGevreyWeight r lam s (k - ℓ) (η - ξ)
          * Real.exp (lam * mixedBracket ℓ ξ ^ s)
          * mixedBracket ℓ ξ ^ r := by
  have hk : (k - ℓ) + ℓ = k := by abel
  have hη : (η - ξ) + ξ = η := by abel
  -- Peetre and `s`-power subadditivity at the additive split `k = (k-ℓ)+ℓ`, `η = (η-ξ)+ξ`
  have hpeetre := CylinderFourier.mixedBracket_peetre (k - ℓ) ℓ (η - ξ) ξ
  rw [hk, hη] at hpeetre
  have hsub := mixedBracket_rpow_add_le hs0 hs1 (k - ℓ) ℓ (η - ξ) ξ
  rw [hk, hη] at hsub
  simp only [sobolevGevreyWeight]
  set b := mixedBracket k η with hbdef
  set b₁ := mixedBracket (k - ℓ) (η - ξ) with hb1def
  set b₂ := mixedBracket ℓ ξ with hb2def
  have hbnn : 0 ≤ b := mixedBracket_nonneg _ _
  have hb1nn : 0 ≤ b₁ := mixedBracket_nonneg _ _
  have hb2nn : 0 ≤ b₂ := mixedBracket_nonneg _ _
  have hrnn : (0 : ℝ) ≤ r := hr
  -- Peetre, `r`-th power: `(√2)^r = 2^(r/2)`
  have hsqrt2 : (Real.sqrt 2) ^ (r) = (2 : ℝ) ^ ((r) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpow : b ^ (r) ≤ 2 ^ ((r) / 2) * b₁ ^ (r) * b₂ ^ (r) := by
    calc b ^ (r) ≤ (Real.sqrt 2 * b₁ * b₂) ^ (r) :=
          Real.rpow_le_rpow hbnn hpeetre hrnn
      _ = (Real.sqrt 2) ^ (r) * b₁ ^ (r) * b₂ ^ (r) := by
          rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) hb1nn) hb2nn,
            Real.mul_rpow (Real.sqrt_nonneg 2) hb1nn]
      _ = 2 ^ ((r) / 2) * b₁ ^ (r) * b₂ ^ (r) := by rw [hsqrt2]
  -- Gevrey exponent splitting, with constant `1`
  have hexp : Real.exp (lam * b ^ s) ≤ Real.exp (lam * b₁ ^ s) * Real.exp (lam * b₂ ^ s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc lam * b ^ s ≤ lam * (b₁ ^ s + b₂ ^ s) := mul_le_mul_of_nonneg_left hsub hlam
      _ = lam * b₁ ^ s + lam * b₂ ^ s := by ring
  have hRnn : (0 : ℝ) ≤ 2 ^ ((r) / 2) * b₁ ^ (r) * b₂ ^ (r) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_nonneg hb1nn _)) (Real.rpow_nonneg hb2nn _)
  have key : b ^ (r) * Real.exp (lam * b ^ s)
      ≤ (2 ^ ((r) / 2) * b₁ ^ (r) * b₂ ^ (r))
          * (Real.exp (lam * b₁ ^ s) * Real.exp (lam * b₂ ^ s)) :=
    mul_le_mul hpow hexp (Real.exp_pos _).le hRnn
  exact key.trans (le_of_eq (by ring))

/-- **`lem:P07-split` (`eq:P07-split`), free-parameter form — P07 item 5.**

The `symbolB` split-shift product rule stated over **bare** `(σ, λ, s)` with exactly the four
hypotheses the inequality consumes, rather than over `LDParameters`:

`W_{σ+1,λ,s}(k, η) ≤ 2^((σ+1)/2) · W_{σ+1,λ,s}(k-ℓ, η-ξ) · exp(λ⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^(σ+1)`.

Regime: `0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`; every `k, ℓ, η, ξ`.

Since P11 item 1 (`sobolevGevreyWeight_prod_le_of_bare`) proves the same inequality at a free
order `r ≥ 0`, this is the instance `r := σ + 1`. The statement is unchanged from the one P07
landed. -/
theorem symbolB_prod_le_of_bare {d : ℕ} {σ s lam : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (k ℓ : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (σ + 1) lam s k η
      ≤ 2 ^ ((σ + 1) / 2) * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - ξ)
          * Real.exp (lam * mixedBracket ℓ ξ ^ s)
          * mixedBracket ℓ ξ ^ (σ + 1) :=
  sobolevGevreyWeight_prod_le_of_bare (by linarith) hs0 hs1 hlam k ℓ η ξ

/-- **P03 M007 (eq:A-prodB) — `symbolB` split-shift product bound.**
`B(t; k, η) ≤ 2^((σ+1)/2) · B(t; k-ℓ, η-ξ) · exp(λ(t)·⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^(σ+1)`.

This is the `LDParameters`-bound reading of `lem:P07-split`. Since P07 item 5
(`symbolB_prod_le_of_bare`) proves the same inequality over free `(σ, λ, s)`, this is now a
two-rewrite corollary of it through `symbolB_eq_sobolevGevreyWeight`, so the repo carries **one**
proof of the inequality rather than two. The four sign hypotheses come from the hierarchy via
`sigma_nonneg`, `s_pos`, `s_le_one`, `lam_pos`. -/
theorem symbolB_prod_le {d : ℕ} (P : LDParameters d) (t : ℝ)
    (k ℓ : LatticeVec d) (η ξ : EuclideanSpace ℝ (Fin d)) :
    symbolB P t k η
      ≤ 2 ^ ((P.sigma + 1) / 2) * symbolB P t (k - ℓ) (η - ξ)
          * Real.exp (lam P t * mixedBracket ℓ ξ ^ P.s)
          * mixedBracket ℓ ξ ^ (P.sigma + 1) := by
  rw [symbolB_eq_sobolevGevreyWeight, symbolB_eq_sobolevGevreyWeight]
  exact symbolB_prod_le_of_bare (sigma_nonneg P) (s_pos P).le (s_le_one P) (lam_pos P t).le k ℓ η ξ

end LandauDamping
