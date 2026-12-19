import LandauDamping.Gevrey.Commutator.FieldComparison
import LandauDamping.Gevrey.Nonlinear.Interface

/-!
# P15a Layer C — the mean-value / Peetre symbol layer of `lem:P15a-commutator`

The four weight inequalities that the commutator estimate of
`IntakeTex/P15a_cauchy_repair_pedantic.tex` spends, and nothing else. Every statement here is a
pointwise inequality between explicit real numbers built from `mixedBracket`, `latticeBracket`,
`jbr` and one lattice shear `(k, η) ↦ (k − l, η − t·l)`; no measure, no norm on a function space,
no field.

## What this layer proves

* the mean-value bound `|⟨Y+Z⟩^q − ⟨Y⟩^q| ≤ q·2^{q−1}‖Z‖·(⟨Y+Z⟩^{q−1} + ⟨Y⟩^{q−1})` on
  `EuclideanSpace ℝ (Fin n)` (the tex's mean-value display);
* the same bound transported to the shear geometry `Y = (k−l, η − t·l)`, `Z = (l, t·l)` through
  `mixedEmbed`, with the on-line factor `⟨l, t·l⟩` already converted to `√2·⟨t⟩·⟨l⟩`;
* the size of the streaming symbol `i(η − t·k)` (`Nonlinear.dtSymbol`);
* the second split `⟨k, η⟩^{q−1} ≤ 2^{q−1}((√2⟨t⟩⟨l⟩)^{q−1} + ⟨k−l, η−t·l⟩^{q−1})`, the one the
  tex's own boldface warns must be performed **before** the `l`-convolution rather than after.

## Why this layer does not use `Gevrey/Commutator/Core.lean`

`Core`'s `abs_symbolBE_sub_le` is the same mean-value mechanism for the *Gevrey* symbol
`exp(λ⟨W⟩^s)⟨W⟩^{σ+1}`, and it is unusable here for two independent reasons: it assumes
`0 < s < 1` (there is no exponential factor in a pure Sobolev weight, so no such `s` exists), and
it assumes the paraproduct support restriction `⟨Z⟩ ≤ (1/8)·⟨Y⟩` that localizes the segment inside
`jbr_segment_mem_window`. The shear increment `Z = (l, t·l)` here is *not* small compared with
`Y = (k−l, η−t·l)` — the whole point of the `l`-sum is that `l` ranges over the entire lattice — so
the window hypothesis is false in general. This module therefore rebuilds the mean-value step
directly from the window-free substrate `jbr_segment_hasDerivAt` / `abs_jbr_segment_deriv_le`
(`Gevrey/Commutator/Symbol.lean`), and depends on `Core` not at all.

## This is not a Kato–Ponce / fractional-Leibniz estimate

`rem:P15a-not-KP` explicitly forbids stating one, and nothing here is one. `abs_jbr_rpow_sub_le`
is a mean-value bound on **one explicit weight** — the Japanese bracket to a real power — between
two frequency points; it says nothing about a product of two functions, no commutator of an
operator with a multiplication appears in any statement, and no `AnalysisBase` general fractional
Leibniz rule is introduced or needed.

## The on-line-vs-lattice conversion, done once

`mixedBracket_onLine_le_sqrt_two_latticeBracket` is where every `(1 + t)`-power in this packet
comes from: it converts the on-line mixed bracket `⟨l, t·l⟩` into `√2·⟨t⟩·⟨l⟩`, a product of a
`t`-factor and a lattice-only factor, which is the shape the `l`-summability estimates need.
Unlike the landed `CylinderFourier.mixedBracket_onLine_le_sqrt_two_mul` it is unconditional in `l`
and produces `latticeBracket l` rather than `latticeNorm l`, so downstream items never have to
carry an `l ≠ 0` side condition or a zero-mode case split. Per the blueprint this conversion is
performed **only** here.

## Interval and regime

Every real `t`, no sign condition; every `d`, every `n`; every lattice pair `(k, l)` and every
velocity frequency `η`. The two mean-value items require `1 ≤ q`; the streaming-symbol bound
requires nothing.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-commutator` and its proof's mean-value and
splitting displays (`eq:P15a-commutator-bound`, `eq:P15a-two-pieces`); `rem:P15a-not-KP`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Helper A — Peetre by doubling for a real power -/

/-- **`(a + b)^p ≤ 2^p·(a^p + b^p)` for `0 ≤ p` and nonnegative `a, b`** (all `Real.rpow`).

Route: `a + b ≤ 2·max a b`, so `(a+b)^p ≤ 2^p·(max a b)^p` by `Real.rpow_le_rpow` and
`Real.mul_rpow`, and `(max a b)^p` is one of `a^p`, `b^p`, hence `≤ a^p + b^p`.

Regime: every `p ≥ 0` and every `a, b ≥ 0`. No `p ≤ 1`, no `1 ≤ p`, and the constant `2^p` is not
claimed sharp — the sharp constant is `1` for `p ≤ 1` and `2^{p−1}` for `p ≥ 1`, neither of which
is needed anywhere in this packet.

Faithfulness: unlabelled helper; the blueprint records that `AnalysisBase` contains no such
`rpow`-level doubling lemma. -/
theorem rpow_add_le_two_rpow_mul (p : ℝ) (hp : 0 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hM0 : (0 : ℝ) ≤ max a b := le_trans ha (le_max_left a b)
  have hap : (0 : ℝ) ≤ a ^ p := Real.rpow_nonneg ha p
  have hbp : (0 : ℝ) ≤ b ^ p := Real.rpow_nonneg hb p
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have hsum : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by linarith) hsum hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) hM0
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax h2p

/-! ## Helper B — the on-line-vs-lattice conversion -/

/-- **The on-line mixed bracket against the lattice bracket:** for every real `t` and every
lattice frequency `l`,

`⟨l, t·l⟩ ≤ √2 · ⟨t⟩ · ⟨l⟩`.

**Unconditional in `l`**, unlike `CylinderFourier.mixedBracket_onLine_le_sqrt_two_mul`
(`Gevrey/Commutator/FieldComparison.lean`) which needs `l ≠ 0` and produces the *magnitude*
`latticeNorm l` on the right. At `l = 0` the left side is `⟨0, 0⟩ = 1` and the right side is
`√2·⟨t⟩ ≥ √2 ≥ 1`, so the zero mode is not an obstruction once the magnitude is relaxed to the
bracket; for `l ≠ 0` the landed lemma composes with `latticeNorm l ≤ latticeBracket l`.

Regime: every real `t`, including negative; every `l`, including `0`; every `d`.

Faithfulness: unlabelled helper. This is the blueprint's "do it once" conversion — the single
place in the P15a packet where an on-line bracket becomes a product of a `t`-factor and a
lattice-only factor, and hence the origin of every `(1 + t)`-power downstream. -/
theorem mixedBracket_onLine_le_sqrt_two_latticeBracket (t : ℝ) (l : LatticeVec d) :
    mixedBracket l (t • latticeToEuclidean l) ≤ Real.sqrt 2 * jbr t * latticeBracket l := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hjt : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hc : (0 : ℝ) ≤ Real.sqrt 2 * jbr t := by nlinarith
  rcases eq_or_ne l 0 with rfl | hl
  · have hn : ‖(t • latticeToEuclidean (0 : LatticeVec d))‖ = 0 := by
      rw [norm_smul_latticeToEuclidean, latticeNorm_zero, mul_zero]
    have hlhs :
        mixedBracket (0 : LatticeVec d) (t • latticeToEuclidean (0 : LatticeVec d)) = 1 := by
      rw [mixedBracket, latticeNorm_zero, hn]
      norm_num
    have hrhs : latticeBracket (0 : LatticeVec d) = 1 := by
      rw [latticeBracket_eq_sqrt, latticeNorm_zero]
      norm_num
    rw [hlhs, hrhs, mul_one]
    nlinarith
  · have h1 : mixedBracket l (t • latticeToEuclidean l)
        ≤ Real.sqrt 2 * latticeNorm l * jbr t := mixedBracket_onLine_le_sqrt_two_mul hl t
    have h2 : latticeNorm l ≤ latticeBracket l :=
      latticeNorm_le_mixedBracket l (0 : EuclideanSpace ℝ (Fin 0))
    calc mixedBracket l (t • latticeToEuclidean l)
        ≤ Real.sqrt 2 * latticeNorm l * jbr t := h1
      _ = Real.sqrt 2 * jbr t * latticeNorm l := by ring
      _ ≤ Real.sqrt 2 * jbr t * latticeBracket l := mul_le_mul_of_nonneg_left h2 hc

/-! ## Item 13 — the mean-value bound for `⟨·⟩^q` -/

/-- **The mean-value bound for the Japanese bracket to a real power.** For `1 ≤ q` and any two
frequency vectors `Y, Z ∈ EuclideanSpace ℝ (Fin n)`,

`|⟨Y + Z⟩^q − ⟨Y⟩^q| ≤ q·2^{q−1}·‖Z‖·(⟨Y + Z⟩^{q−1} + ⟨Y⟩^{q−1})`.

Route: the fundamental theorem of calculus for `θ ↦ ⟨Y + θ·Z⟩^q` on `[0, 1]`. The segment
derivative is `⟪Y+θZ, Z⟫/⟨Y+θZ⟩` (`jbr_segment_hasDerivAt`) with modulus `≤ ‖Z‖`
(`abs_jbr_segment_deriv_le`), and the `rpow` chain rule contributes `q·⟨Y+θZ⟩^{q−1}`. The sharp
step is geometric: `Y + θZ = (1−θ)·Y + θ·(Y+Z)` is a convex combination, so
`‖Y+θZ‖ ≤ max ‖Y‖ ‖Y+Z‖` and hence `⟨Y+θZ⟩^{q−1} ≤ ⟨Y⟩^{q−1} + ⟨Y+Z⟩^{q−1}` uniformly in
`θ ∈ [0,1]` — no window hypothesis and no doubling constant beyond the stated `2^{q−1}`.

Regime: `1 ≤ q`; every `n`, every `Y`, every `Z`, no support restriction relating `‖Z‖` to `⟨Y⟩`.

Faithfulness: **weaker** — proved only for `q ≥ 1` rather than the source's `q ≥ 0`, which is the
range the source itself uses (`q_0 > d ≥ 1`) and states it uses. -/
theorem abs_jbr_rpow_sub_le {n : ℕ} (q : ℝ) (hq : 1 ≤ q) (Y Z : EuclideanSpace ℝ (Fin n)) :
    |jbr (Y + Z) ^ q - jbr Y ^ q|
      ≤ q * 2 ^ (q - 1) * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  have hne : ∀ θ : ℝ, jbr (Y + θ • Z) ≠ 0 := fun θ => (jbr_pos _).ne'
  -- `jbr` is monotone in the norm
  have hmono : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → jbr x ≤ jbr y := by
    intro x y hxy
    have h : 1 + ‖x‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by
      nlinarith [norm_nonneg x, norm_nonneg y]
    simp only [jbr]
    exact Real.sqrt_le_sqrt h
  -- the segment derivative of `θ ↦ ⟨Y + θ•Z⟩^q`
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => jbr (Y + θ • Z) ^ q)
      (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z) * q * jbr (Y + θ • Z) ^ (q - 1)) θ :=
    fun θ => (jbr_segment_hasDerivAt Y Z θ).rpow_const (Or.inr hq)
  have hjc : Continuous fun θ : ℝ => jbr (Y + θ • Z) :=
    continuous_iff_continuousAt.mpr fun θ => (jbr_segment_hasDerivAt Y Z θ).continuousAt
  have hpath : Continuous fun θ : ℝ => Y + θ • Z :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hinner : Continuous fun θ : ℝ => (⟪Y + θ • Z, Z⟫_ℝ : ℝ) :=
    hpath.inner continuous_const
  have hcont : Continuous fun θ : ℝ =>
      ⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z) * q * jbr (Y + θ • Z) ^ (q - 1) :=
    ((hinner.div hjc hne).mul continuous_const).mul
      (hjc.rpow_const fun θ => Or.inl (hne θ))
  -- the fundamental theorem of calculus on `[0, 1]`
  have hFTC : (∫ θ in (0 : ℝ)..1,
        ⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z) * q * jbr (Y + θ • Z) ^ (q - 1))
      = jbr (Y + Z) ^ q - jbr Y ^ q := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => jbr (Y + θ • Z) ^ q)
      (f' := fun θ : ℝ => ⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z) * q * jbr (Y + θ • Z) ^ (q - 1))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun θ _ => hderiv θ) (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at h
    exact h
  -- the θ-uniform bound on the integrand
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z) * q * jbr (Y + θ • Z) ^ (q - 1)‖
        ≤ q * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) := by
    intro θ hθ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hθ0' : (0 : ℝ) ≤ θ := hθ0.le
    have hYnn : (0 : ℝ) ≤ jbr Y ^ (q - 1) := Real.rpow_nonneg (jbr_pos Y).le _
    have hYZnn : (0 : ℝ) ≤ jbr (Y + Z) ^ (q - 1) := Real.rpow_nonneg (jbr_pos (Y + Z)).le _
    have hjnn : (0 : ℝ) ≤ jbr (Y + θ • Z) ^ (q - 1) := Real.rpow_nonneg (jbr_pos _).le _
    -- `Y + θ•Z` is a convex combination of `Y` and `Y + Z`
    have hconv : Y + θ • Z = (1 - θ) • Y + θ • (Y + Z) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    have hcc : ‖Y + θ • Z‖ ≤ (1 - θ) * ‖Y‖ + θ * ‖Y + Z‖ := by
      rw [hconv]
      calc ‖(1 - θ) • Y + θ • (Y + Z)‖ ≤ ‖(1 - θ) • Y‖ + ‖θ • (Y + Z)‖ := norm_add_le _ _
        _ = (1 - θ) * ‖Y‖ + θ * ‖Y + Z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ), abs_of_nonneg hθ0']
    have hstep : jbr (Y + θ • Z) ^ (q - 1) ≤ jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1) := by
      rcases le_total ‖Y‖ ‖Y + Z‖ with h | h
      · have hle : ‖Y + θ • Z‖ ≤ ‖Y + Z‖ := by nlinarith
        have := Real.rpow_le_rpow (jbr_pos (Y + θ • Z)).le (hmono _ _ hle) hq1
        linarith
      · have hle : ‖Y + θ • Z‖ ≤ ‖Y‖ := by nlinarith
        have := Real.rpow_le_rpow (jbr_pos (Y + θ • Z)).le (hmono _ _ hle) hq1
        linarith
    have hd : |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| ≤ ‖Z‖ := abs_jbr_segment_deriv_le Y Z θ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hjnn]
    have h1 : |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| * q ≤ ‖Z‖ * q :=
      mul_le_mul_of_nonneg_right hd hq0
    calc |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| * q * jbr (Y + θ • Z) ^ (q - 1)
        ≤ ‖Z‖ * q * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) :=
          mul_le_mul h1 hstep hjnn (mul_nonneg (norm_nonneg Z) hq0)
      _ = q * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) := by ring
  -- integrate the bound
  have hmain : |jbr (Y + Z) ^ q - jbr Y ^ q|
      ≤ q * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hFTC] at h
    simpa using h
  -- absorb the doubling constant
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have hSnn : (0 : ℝ) ≤ jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1) := by
    have hA := Real.rpow_nonneg (jbr_pos (Y + Z)).le (q - 1)
    have hB := Real.rpow_nonneg (jbr_pos Y).le (q - 1)
    linarith
  have hq2 : q ≤ q * 2 ^ (q - 1) := by
    have h := mul_le_mul_of_nonneg_left h2 hq0
    rwa [mul_one] at h
  calc |jbr (Y + Z) ^ q - jbr Y ^ q|
      ≤ q * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) := hmain
    _ ≤ q * 2 ^ (q - 1) * ‖Z‖ * (jbr (Y + Z) ^ (q - 1) + jbr Y ^ (q - 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hq2 (norm_nonneg Z)) hSnn

/-! ## Item 14 — the mean-value bound at the shear geometry -/

/-- **The mean-value bound at the shear geometry.** For `1 ≤ q`, every real `t`, every pair of
lattice frequencies `(k, l)` and every velocity frequency `η`,

`|⟨k,η⟩^q − ⟨k−l, η−t·l⟩^q| ≤ q·2^{q−1}·(√2·⟨t⟩·⟨l⟩)·(⟨k,η⟩^{q−1} + ⟨k−l, η−t·l⟩^{q−1})`.

Route: `abs_jbr_rpow_sub_le` at `n = 2·d` with `Y = mixedEmbed (k−l) (η − t·l)` and
`Z = mixedEmbed l (t·l)`, whose sum is `mixedEmbed k η` by `mixedEmbed_add`; `jbr_mixedEmbed`
identifies the brackets, and `‖Z‖ ≤ ⟨l, t·l⟩ ≤ √2·⟨t⟩·⟨l⟩` by `norm_le_jbr` and
`mixedBracket_onLine_le_sqrt_two_latticeBracket`.

Regime: `1 ≤ q`; every real `t` (no sign condition), every `k`, `l`, `η`, every `d` — in
particular no `l ≠ 0` side condition, which is exactly what Helper B buys.

Faithfulness: exact (the tex's mean-value display, at the shear geometry). -/
theorem abs_mixedBracket_rpow_sub_shear_le (q : ℝ) (hq : 1 ≤ q) (t : ℝ)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    |mixedBracket k η ^ q - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q|
      ≤ q * 2 ^ (q - 1) * (Real.sqrt 2 * jbr t * latticeBracket l)
          * (mixedBracket k η ^ (q - 1)
              + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (q - 1)) := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  -- transport the pair to `EuclideanSpace ℝ (Fin (2*d))`
  have hkl : (k - l) + l = k := by abel
  have hηl : (η - t • latticeToEuclidean l) + t • latticeToEuclidean l = η := by abel
  have hYZ : mixedEmbed (k - l) (η - t • latticeToEuclidean l)
      + mixedEmbed l (t • latticeToEuclidean l) = mixedEmbed k η := by
    rw [← mixedEmbed_add, hkl, hηl]
  have hmv := abs_jbr_rpow_sub_le q hq (mixedEmbed (k - l) (η - t • latticeToEuclidean l))
    (mixedEmbed l (t • latticeToEuclidean l))
  rw [hYZ] at hmv
  simp only [jbr_mixedEmbed] at hmv
  refine hmv.trans ?_
  -- the increment's size is the on-line bracket, converted once by Helper B
  have hZle : ‖mixedEmbed l (t • latticeToEuclidean l)‖
      ≤ Real.sqrt 2 * jbr t * latticeBracket l := by
    calc ‖mixedEmbed l (t • latticeToEuclidean l)‖
        ≤ jbr (mixedEmbed l (t • latticeToEuclidean l)) :=
          norm_le_jbr (mixedEmbed l (t • latticeToEuclidean l))
      _ = mixedBracket l (t • latticeToEuclidean l) := jbr_mixedEmbed l _
      _ ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
          mixedBracket_onLine_le_sqrt_two_latticeBracket t l
  have hSnn : (0 : ℝ) ≤ mixedBracket k η ^ (q - 1)
      + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (q - 1) := by
    have hA := Real.rpow_nonneg (mixedBracket_nonneg k η) (q - 1)
    have hB := Real.rpow_nonneg
      (mixedBracket_nonneg (k - l) (η - t • latticeToEuclidean l)) (q - 1)
    linarith
  have hcnn : (0 : ℝ) ≤ q * 2 ^ (q - 1) :=
    mul_nonneg hq0 (Real.rpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZle hcnn) hSnn

/-! ## Item 15 — the size of the streaming symbol -/

/-- **The streaming symbol `i(η − t·k)` is bounded by `(1 + |t|)·⟨k, η⟩`.**

`Nonlinear.dtSymbol t k η j = i·(η − t·k)_j`, so its modulus is the single coordinate
`|(η − t·k)_j| ≤ ‖η − t·k‖ ≤ ‖η‖ + |t|·|k|`, and both `‖η‖` and `|k|` are `≤ ⟨k, η⟩`.

Regime: every real `t` (no sign condition), every `k`, `η`, `j`, every `d`.

Faithfulness: **weaker** — the source's `|p(ξ)| ≤ ⟨ξ⟩` omits the `t`-dependence of the streaming
symbol `i(η − t·k)`, so this bound carries the factor `1 + |t|` the source drops. This is planner
finding **M1**: with the field and the weight fixed, the left-hand side of
`eq:P15a-commutator-bound` grows linearly in `t` while the source's right-hand side does not, so
the source's display is false for `t > 0` and the `t`-power must appear in the Lean statement. The
defect is harmless downstream (`prop:P15a-cauchy-repaired` already lets its constant depend on `T`
and already carries `(1 + T)`-factors), but it is not transcribable as written. -/
theorem norm_dtSymbol_le (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η := by
  -- a single Euclidean coordinate is bounded by the norm
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |x i| ≤ ‖x‖ := by
    intro x i
    have hsq : ‖x i‖ ^ 2 ≤ ∑ m : Fin d, ‖x m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m : Fin d => ‖x m‖ ^ 2) (fun m _ => sq_nonneg _)
        (Finset.mem_univ i)
    calc |x i| = Real.sqrt (‖x i‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg (x i)), Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ m : Fin d, ‖x m‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖x‖ := (EuclideanSpace.norm_eq x).symm
  have hnormeq : ‖Nonlinear.dtSymbol t k η j‖
      = |(η - t • latticeToEuclidean k) j| := by
    rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hshear : ‖η - t • latticeToEuclidean k‖ ≤ ‖η‖ + |t| * latticeNorm k := by
    have h := norm_sub_le η (t • latticeToEuclidean k)
    rwa [norm_smul_latticeToEuclidean] at h
  have hη : ‖η‖ ≤ mixedBracket k η := norm_le_mixedBracket k η
  have hk : latticeNorm k ≤ mixedBracket k η := latticeNorm_le_mixedBracket k η
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  calc ‖Nonlinear.dtSymbol t k η j‖ = |(η - t • latticeToEuclidean k) j| := hnormeq
    _ ≤ ‖η - t • latticeToEuclidean k‖ := hcoord _ j
    _ ≤ ‖η‖ + |t| * latticeNorm k := hshear
    _ ≤ (1 + |t|) * mixedBracket k η := by
        nlinarith [mul_le_mul_of_nonneg_left hk ht]

/-! ## Item 16 — the second split, performed before the convolution -/

/-- **The `q−1` weight split at the shear geometry.** For `1 ≤ q`, every real `t`, every `(k, l)`
and every `η`,

`⟨k, η⟩^{q−1} ≤ 2^{q−1}·((√2·⟨t⟩·⟨l⟩)^{q−1} + ⟨k−l, η−t·l⟩^{q−1})`.

Route: the bracket triangle inequality with constant `1` (`mixedBracket_add_le`) at
`k = l + (k−l)`, `η = t·l + (η − t·l)`, then Helper B on the first summand and Helper A at
`p = q−1`.

Regime: `1 ≤ q`; every real `t`, every `k`, `l`, `η`, every `d`.

Faithfulness: exact — the tex's second split, the one its own boldface warns must be done
**before** convolving in `l`: after the convolution the factor `⟨k, η⟩^{q−1}` no longer separates
into a `t`-factor times a lattice factor, and the `l`-sum cannot be estimated. -/
theorem mixedBracket_rpow_sub_one_shear_le (q : ℝ) (hq : 1 ≤ q) (t : ℝ)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ (q - 1)
      ≤ 2 ^ (q - 1) * ((Real.sqrt 2 * jbr t * latticeBracket l) ^ (q - 1)
          + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (q - 1)) := by
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  have hkl : l + (k - l) = k := by abel
  have hηl : t • latticeToEuclidean l + (η - t • latticeToEuclidean l) = η := by abel
  have htri : mixedBracket k η
      ≤ mixedBracket l (t • latticeToEuclidean l)
        + mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
    have h := mixedBracket_add_le l (k - l) (t • latticeToEuclidean l)
      (η - t • latticeToEuclidean l)
    rwa [hkl, hηl] at h
  have hB : mixedBracket l (t • latticeToEuclidean l)
      ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
    mixedBracket_onLine_le_sqrt_two_latticeBracket t l
  have hA : mixedBracket k η
      ≤ Real.sqrt 2 * jbr t * latticeBracket l
        + mixedBracket (k - l) (η - t • latticeToEuclidean l) := by linarith
  have hlb : (0 : ℝ) ≤ latticeBracket (d := d) l := by
    rw [latticeBracket_eq_sqrt]; positivity
  have hnn1 : (0 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) hlb
  have hnn2 : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    mixedBracket_nonneg _ _
  calc mixedBracket k η ^ (q - 1)
      ≤ (Real.sqrt 2 * jbr t * latticeBracket l
          + mixedBracket (k - l) (η - t • latticeToEuclidean l)) ^ (q - 1) :=
        Real.rpow_le_rpow (mixedBracket_nonneg k η) hA hq1
    _ ≤ 2 ^ (q - 1) * ((Real.sqrt 2 * jbr t * latticeBracket l) ^ (q - 1)
          + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (q - 1)) :=
        rpow_add_le_two_rpow_mul (q - 1) hq1 hnn1 hnn2

end

end Limit

end LandauDamping
