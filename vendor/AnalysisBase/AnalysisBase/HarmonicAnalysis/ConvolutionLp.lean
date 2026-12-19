import Mathlib

/-!
# Volterra / causal convolution in `Lᵖ` — packet `packet_001`

Production module for the `young_convolution_and_volterra_absorption` proof packet
(`packet_001`, `proof_packets/infra_convolutions`).  It collects the reusable
`Lᵖ` infrastructure for the `L¹ ∗ Lᵖ → Lᵖ` Young inequality (MR1) and the causal
Volterra absorption bound (MR2).

This file is built up milestone by milestone.  The current contents:

## M001 — translation invariance of the `Lᵖ` norm (`lemma_001`, `lem:transl`)

For `g : ℝ → E`, a real shift `s` and any exponent `p ∈ [0,∞]` (in particular the
full range `1 ≤ p ≤ ∞` used by the packet), the translate `t ↦ g (t - s)`
has the same `eLpNorm` as `g` and inherits `MemLp`.  The proof is a single
application of `MeasureTheory.eLpNorm_comp_measurePreserving` /
`MeasureTheory.MemLp.comp_measurePreserving` to the measure-preserving real
translation `(· - s)` (Lebesgue translation invariance), so **no** separate
`p = ∞` endpoint argument is needed.

## M002 — causal convolution identity (`lemma_004`, `lem:causal`)

For `K0 G : ℝ → ℝ` and `t ≥ 0`, the full-line convolution of the zero-extensions
`K̄ = (Set.Ici 0).indicator K0` and `Ḡ = (Set.Ici 0).indicator G` evaluated at
`t` collapses to the causal (truncated) integral over `(0, t]`:
`(K̄ ∗ Ḡ) t = ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ`.  The proof uses the
symmetric form of the convolution (`convolution_mul_swap`, integrand
`K̄ (t - τ) * Ḡ τ`), rewrites that integrand as the indicator of `Set.Icc 0 t`
applied to `K0 (t - τ) * G τ` (the integrand vanishes unless `τ ≥ 0` and
`t - τ ≥ 0`, i.e. `0 ≤ τ ≤ t`), and finishes with `integral_indicator` and the
null-boundary identity `integral_Icc_eq_integral_Ioc`.
-/

open MeasureTheory
open scoped ENNReal

namespace Volterra

variable {E : Type*} [NormedAddCommGroup E]

/-- The real translation `t ↦ t - s` is measure preserving for Lebesgue measure on `ℝ`.
This is the measure-preserving map underlying `lemma_001`. -/
theorem measurePreserving_sub_right_volume (s : ℝ) :
    MeasurePreserving (· - s) (volume : Measure ℝ) volume :=
  measurePreserving_sub_right volume s

/-- **Translation invariance of the `Lᵖ` norm** (`lemma_001`, `lem:transl`).

Translating a function by a real shift `s` preserves its `eLpNorm` for every
exponent `p`, in particular for the full closed range `1 ≤ p ≤ ∞`.  Requires only
`AEStronglyMeasurable g` (automatic for `MemLp` functions downstream). -/
theorem eLpNorm_comp_sub_right (g : ℝ → E) (s : ℝ) {p : ℝ≥0∞}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun t => g (t - s)) p volume = eLpNorm g p volume :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_sub_right_volume s)

/-- **`Lᵖ` membership of a translate** (`lemma_001`).  If `g ∈ Lᵖ(ℝ)` then so is
`t ↦ g (t - s)`, for every exponent `p`. -/
theorem memLp_comp_sub_right {g : ℝ → E} {p : ℝ≥0∞}
    (hg : MemLp g p volume) (s : ℝ) :
    MemLp (fun t => g (t - s)) p volume :=
  hg.comp_measurePreserving (measurePreserving_sub_right_volume s)

/-- **Causal convolution identity** (`lemma_004`, `lem:causal`).

For `K0 G : ℝ → ℝ` and an evaluation point `t ≥ 0`, the full-line convolution of the
zero-extensions `K̄ = (Set.Ici 0).indicator K0` and `Ḡ = (Set.Ici 0).indicator G`
equals the causal (truncated) integral over `(0, t]`:
`(K̄ ∗ Ḡ) t = ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ`.

The convolution is taken with the scalar multiplication `ContinuousLinearMap.mul ℝ ℝ`
(matching the analyst convention `(f ∗ g) t = ∫ s, f s * g (t - s)`).  Using its
symmetric form, the integrand is `K̄ (t - τ) * Ḡ τ`, which vanishes unless `τ ≥ 0`
(from `Ḡ`) and `t - τ ≥ 0` (from `K̄`), i.e. unless `0 ≤ τ ≤ t`.  Identifying the
integrand with the `Set.Icc 0 t`-indicator of `τ ↦ K0 (t - τ) * G τ` and applying
`integral_indicator` collapses the full line to `Set.Icc 0 t`; the boundary point
`τ = 0` is null, so the result is the integral over `Set.Ioc 0 t`.

## M003 — zero-extension / restriction `Lᵖ` isometries (`D5`)

For `h : ℝ → E` and any exponent `p`, the `eLpNorm` of the zero-extension
`(Set.Ici 0).indicator h` over the full line equals the `eLpNorm` of `h` over the
half-line measure `volume.restrict (Set.Ioi 0)`, and likewise `MemLp` transfers
across the zero-extension.  This is `eLpNorm_indicator_eq_eLpNorm_restrict` /
`memLp_indicator_iff_restrict` for the measurable set `Set.Ici 0`, composed with
the null-boundary identity `restrict_Ioi_eq_restrict_Ici` (the singleton `{0}`
carries no mass, so restricting to `Set.Ici 0` and to `Set.Ioi 0` agree).  These
are the isometries used by the Volterra absorption bound (MR2) to move between the
full-line convolution picture and the half-line `Lᵖ(Set.Ioi 0)` data.
-/
theorem causal_convolution_eq (K0 G : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    convolution (Set.indicator (Set.Ici 0) K0) (Set.indicator (Set.Ici 0) G)
        (ContinuousLinearMap.mul ℝ ℝ) volume t
      = ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ := by
  rw [convolution_mul_swap]
  have key : (fun τ => Set.indicator (Set.Ici 0) K0 (t - τ) *
        Set.indicator (Set.Ici 0) G τ)
      = Set.indicator (Set.Icc 0 t) (fun τ => K0 (t - τ) * G τ) := by
    funext τ
    by_cases hτ : τ ∈ Set.Icc 0 t
    · obtain ⟨h0, htτ⟩ := hτ
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h0, htτ⟩),
        Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t - τ)),
        Set.indicator_of_mem (Set.mem_Ici.mpr h0)]
    · rw [Set.indicator_of_notMem hτ]
      by_cases h0 : (0 : ℝ) ≤ τ
      · have htτ : t < τ := by
          rcases lt_or_ge t τ with h | h
          · exact h
          · exact absurd (Set.mem_Icc.mpr ⟨h0, h⟩) hτ
        rw [Set.indicator_of_notMem
            (by intro h; rw [Set.mem_Ici] at h; linarith : t - τ ∉ Set.Ici (0 : ℝ)),
          zero_mul]
      · rw [Set.indicator_of_notMem (fun h => h0 (Set.mem_Ici.mp h)), mul_zero]
  rw [key, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- **Zero-extension `Lᵖ` isometry** (`D5`).

The `eLpNorm` of the zero-extension `(Set.Ici 0).indicator h` over the full line
equals the `eLpNorm` of `h` for the half-line restricted measure
`volume.restrict (Set.Ioi 0)`, for every exponent `p`.  Combines
`eLpNorm_indicator_eq_eLpNorm_restrict` (for the measurable set `Set.Ici 0`) with
the null-boundary identity `restrict_Ioi_eq_restrict_Ici`. -/
theorem eLpNorm_indicator_Ici_eq_eLpNorm_restrict_Ioi (h : ℝ → E) (p : ℝ≥0∞) :
    eLpNorm (Set.indicator (Set.Ici 0) h) p volume
      = eLpNorm h p (volume.restrict (Set.Ioi 0)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_Ici (a := (0 : ℝ))).nullMeasurableSet,
    ← restrict_Ioi_eq_restrict_Ici]

/-- **`Lᵖ` membership transfer across the zero-extension** (`D5`).

`(Set.Ici 0).indicator h ∈ Lᵖ(ℝ)` iff `h ∈ Lᵖ(volume.restrict (Set.Ioi 0))`, for
every exponent `p`.  Combines `memLp_indicator_iff_restrict` (for the measurable
set `Set.Ici 0`) with the null-boundary identity `restrict_Ioi_eq_restrict_Ici`. -/
theorem memLp_indicator_Ici_iff_restrict_Ioi {h : ℝ → E} {p : ℝ≥0∞} :
    MemLp (Set.indicator (Set.Ici 0) h) p volume
      ↔ MemLp h p (volume.restrict (Set.Ioi 0)) := by
  rw [memLp_indicator_iff_restrict
      (measurableSet_Ici (a := (0 : ℝ))).nullMeasurableSet,
    ← restrict_Ioi_eq_restrict_Ici]

/-- **Single-profile Hölder/Tonelli estimate** (`M004.a`, packet-local auxiliary for the
integral Minkowski inequality, `1 < p`).

For conjugate exponents `p q` (`1 < p`, `(p-1)·q = p`), a jointly measurable
`G : α → β → ℝ≥0∞`, and any measurable profile `φ` dominated by the partial integral
`t ↦ ∫⁻ s, G t s ∂ν` with finite `∫⁻ t, (φ t)^p`, we have
`(∫⁻ t, (φ t)^p)^(1/p) ≤ ∫⁻ s, (∫⁻ t, (G t s)^p)^(1/p) ∂ν`.

Proof: write `φ^p = φ^{p-1}·φ`, dominate by `φ^{p-1}·(∫⁻ s, G)`, move the constant inside
the inner integral, swap the order of integration (Tonelli), apply Hölder in `t` for each
fixed `s` (`ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow`, which bakes in
the `(p-1)·q = p` identity), pull the constant `(∫⁻ t, (φ t)^p)^(1/q)` factor out of the
`s`-integral, and cancel it (the factor is nonzero and finite, using `hfin`).  The `A = 0`
case is handled separately.

`[SFinite μ]` is required for the Tonelli swap (`lintegral_lintegral_swap`) and for
measurability of the parametric inner integral (`Measurable.lintegral_prod_left`); the only
caller (`M004.b`) supplies it from `[SigmaFinite μ]`, so no public surface is affected. -/
private theorem lintegral_rpow_profile_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    {φ : α → ℝ≥0∞} (hφ : Measurable φ)
    (hφH : ∀ t, φ t ≤ ∫⁻ s, G t s ∂ν)
    (hfin : (∫⁻ t, (φ t) ^ p ∂μ) ≠ ∞) :
    (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 ≤ p - 1 := hpq.sub_one_pos.le
  have hsum : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  -- pointwise factorisation `x ^ p = x ^ (p-1) * x`
  have hpow : ∀ x : ℝ≥0∞, x ^ p = x ^ (p - 1) * x := by
    intro x
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one, ENNReal.rpow_one]
  -- joint measurability of the swapped integrand
  have hmeas2 : AEMeasurable
      (Function.uncurry fun t s => (φ t) ^ (p - 1) * G t s) (μ.prod ν) :=
    (((hφ.comp measurable_fst).pow_const (p - 1)).mul hG).aemeasurable
  -- measurability of the per-`s` profile appearing in the RHS
  have hmeas_s : Measurable fun s => (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) :=
    (Measurable.lintegral_prod_left (hG.pow_const p)).pow_const (1 / p)
  -- main inequality `A ≤ A^(1/q) * B`
  have hmain : (∫⁻ t, (φ t) ^ p ∂μ)
      ≤ (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) * ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
    calc (∫⁻ t, (φ t) ^ p ∂μ)
        = ∫⁻ t, (φ t) ^ (p - 1) * φ t ∂μ := lintegral_congr fun t => hpow (φ t)
      _ ≤ ∫⁻ t, (φ t) ^ (p - 1) * (∫⁻ s, G t s ∂ν) ∂μ :=
            lintegral_mono fun t => mul_le_mul' le_rfl (hφH t)
      _ = ∫⁻ t, ∫⁻ s, (φ t) ^ (p - 1) * G t s ∂ν ∂μ :=
            lintegral_congr fun t =>
              (lintegral_const_mul ((φ t) ^ (p - 1)) (hG.comp measurable_prodMk_left)).symm
      _ = ∫⁻ s, ∫⁻ t, (φ t) ^ (p - 1) * G t s ∂μ ∂ν :=
            lintegral_lintegral_swap hmeas2
      _ ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) ∂ν := by
            refine lintegral_mono fun s => ?_
            calc ∫⁻ t, (φ t) ^ (p - 1) * G t s ∂μ
                = ∫⁻ t, G t s * (φ t) ^ (p - 1) ∂μ := lintegral_congr fun t => mul_comm _ _
              _ ≤ (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) :=
                    ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq
                      (hG.comp measurable_prodMk_right).aemeasurable hφ.aemeasurable
      _ = (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) :=
            lintegral_mul_const _ hmeas_s
      _ = (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) * ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν :=
            mul_comm _ _
  -- cancel the finite, nonzero factor `A^(1/q)`
  rcases eq_or_ne (∫⁻ t, (φ t) ^ p ∂μ) 0 with hA0 | hA0
  · rw [hA0, ENNReal.zero_rpow_of_pos hpq.one_div_pos]; exact zero_le
  · have hpos : 0 < ∫⁻ t, (φ t) ^ p ∂μ := lt_of_le_of_ne zero_le (Ne.symm hA0)
    have hc0 : (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos hpos hfin).ne'
    have hctop : (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hpq.symm.one_div_pos.le hfin
    have hsplit : (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / p) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q)
        = ∫⁻ t, (φ t) ^ p ∂μ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hpq.one_div_pos.le hpq.symm.one_div_pos.le, hsum,
        ENNReal.rpow_one]
    refine (ENNReal.mul_le_mul_iff_left hc0 hctop).mp ?_
    calc (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / p) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q)
        = ∫⁻ t, (φ t) ^ p ∂μ := hsplit
      _ ≤ (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) * ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := hmain
      _ = (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) * (∫⁻ t, (φ t) ^ p ∂μ) ^ (1 / q) :=
            mul_comm _ _

/-- **ENNReal continuous (integral) Minkowski inequality, `1 < p`** (`M004.b`).

For conjugate exponents `p q` (`1 < p`), a `SigmaFinite` measure `μ`, an `SFinite` measure `ν`,
and a jointly measurable `G : α → β → ℝ≥0∞`,
`(∫⁻ t, (∫⁻ s, G t s ∂ν)^p ∂μ)^(1/p) ≤ ∫⁻ s, (∫⁻ t, (G t s)^p ∂μ)^(1/p) ∂ν`.

Proof (truncation + monotone convergence): let `H t := ∫⁻ s, G t s ∂ν` be the partial-integral
profile and truncate it by `Hₙ t := (spanningSets μ n).indicator (min (H t) n)`.  Each `Hₙ` is
measurable, dominated by `H`, monotone in `n`, and has `∫⁻ t, (Hₙ t)^p < ∞`
(`measure_spanningSets_lt_top`).  The single-profile estimate `lintegral_rpow_profile_le`
(`M004.a`) applied to `φ = Hₙ` gives `(∫⁻ t, (Hₙ t)^p)^(1/p) ≤ RHS`, hence `∫⁻ t, (Hₙ t)^p ≤ RHS^p`.
Since `Hₙ ↑ H` pointwise (`iUnion_spanningSets` + `monotone_spanningSets` + the saturating `min`)
and `x ↦ x^p` is an order isomorphism (`ENNReal.orderIsoRpow`), `(Hₙ)^p ↑ H^p`; `lintegral_iSup`
then gives `∫⁻ t, (H t)^p = ⨆ n, ∫⁻ t, (Hₙ t)^p ≤ RHS^p`, and taking `(·)^(1/p)` finishes. -/
theorem lintegral_rpow_lintegral_le_of_one_lt
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SFinite ν]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp_pos : 0 < p := hpq.pos
  have hp_nonneg : 0 ≤ p := hpq.nonneg
  -- measurability of the partial-integral profile `H t = ∫⁻ s, G t s ∂ν`
  have hH_meas : Measurable (fun t => ∫⁻ s, G t s ∂ν) := hG.lintegral_prod_right
  -- σ-finite truncation `Hₙ`
  set Hn : ℕ → α → ℝ≥0∞ :=
    fun n => (spanningSets μ n).indicator (fun t => min (∫⁻ s, G t s ∂ν) (n : ℝ≥0∞)) with hHn
  -- measurability of each truncation
  have hHn_meas : ∀ n, Measurable (Hn n) := by
    intro n
    simp only [hHn]
    exact (hH_meas.min measurable_const).indicator (measurableSet_spanningSets μ n)
  -- each truncation is dominated by the profile
  have hHn_le : ∀ n t, Hn n t ≤ ∫⁻ s, G t s ∂ν := by
    intro n t
    simp only [hHn]
    by_cases ht : t ∈ spanningSets μ n
    · rw [Set.indicator_of_mem ht]; exact min_le_left _ _
    · rw [Set.indicator_of_notMem ht]; exact zero_le
  -- the truncations are monotone in `n`
  have hHn_mono : ∀ {m n : ℕ}, m ≤ n → ∀ t, Hn m t ≤ Hn n t := by
    intro m n hmn t
    simp only [hHn]
    by_cases ht : t ∈ spanningSets μ m
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (monotone_spanningSets μ hmn ht)]
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · rw [Set.indicator_of_notMem ht]; exact zero_le
  -- `⨆ n, min x ↑n = x` (the truncation level saturates)
  have hmin_sup : ∀ x : ℝ≥0∞, ⨆ n : ℕ, min x (n : ℝ≥0∞) = x := by
    intro x
    refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
    rcases eq_or_ne x ∞ with hx | hx
    · rw [hx]
      calc (∞ : ℝ≥0∞) ≤ ⨆ n : ℕ, (n : ℝ≥0∞) := le_of_eq ENNReal.iSup_natCast.symm
        _ = ⨆ n : ℕ, min (∞ : ℝ≥0∞) (n : ℝ≥0∞) := iSup_congr fun n => (min_eq_right le_top).symm
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
      calc x = min x (n : ℝ≥0∞) := (min_eq_left hn.le).symm
        _ ≤ ⨆ m : ℕ, min x (m : ℝ≥0∞) := le_iSup (fun m : ℕ => min x (m : ℝ≥0∞)) n
  -- pointwise limit `⨆ n, Hₙ t = H t`
  have hsup : ∀ t, ⨆ n, Hn n t = ∫⁻ s, G t s ∂ν := by
    intro t
    apply le_antisymm
    · exact iSup_le fun n => hHn_le n t
    · rw [← hmin_sup (∫⁻ s, G t s ∂ν)]
      refine iSup_le fun m => ?_
      obtain ⟨N, hN⟩ : ∃ N, t ∈ spanningSets μ N :=
        Set.mem_iUnion.mp (by rw [iUnion_spanningSets]; exact Set.mem_univ t)
      refine le_trans ?_ (le_iSup (fun n => Hn n t) (max N m))
      have hmem : t ∈ spanningSets μ (max N m) := monotone_spanningSets μ (le_max_left N m) hN
      simp only [hHn]
      rw [Set.indicator_of_mem hmem]
      exact min_le_min le_rfl (by exact_mod_cast le_max_right N m)
  -- `(·)^p` commutes with the monotone limit (order isomorphism)
  have hsup_pow : ∀ t, (⨆ n, (Hn n t) ^ p) = (∫⁻ s, G t s ∂ν) ^ p := by
    intro t
    have hcomm := OrderIso.map_iSup (ENNReal.orderIsoRpow p hp_pos) (fun n => Hn n t)
    simp only [ENNReal.orderIsoRpow_apply] at hcomm
    rw [← hcomm, hsup t]
  -- monotonicity of `n ↦ (Hₙ)^p`
  have hf_mono : Monotone (fun n => fun t => (Hn n t) ^ p) := by
    intro m n hmn t
    exact ENNReal.rpow_le_rpow (hHn_mono hmn t) hp_nonneg
  -- the integral of `H^p` is the supremum of the truncated integrals
  have hint_eq : (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) = ⨆ n, ∫⁻ t, (Hn n t) ^ p ∂μ := by
    rw [← lintegral_iSup (fun n => (hHn_meas n).pow_const p) hf_mono]
    exact lintegral_congr fun t => (hsup_pow t).symm
  -- each truncated integral is finite
  have hfin : ∀ n, (∫⁻ t, (Hn n t) ^ p ∂μ) ≠ ∞ := by
    intro n
    have hbound : ∀ t,
        (Hn n t) ^ p ≤ (spanningSets μ n).indicator (fun _ => (n : ℝ≥0∞) ^ p) t := by
      intro t
      simp only [hHn]
      by_cases ht : t ∈ spanningSets μ n
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp_nonneg
      · rw [Set.indicator_of_notMem ht, ENNReal.zero_rpow_of_pos hp_pos]
        exact zero_le
    have hle : (∫⁻ t, (Hn n t) ^ p ∂μ) ≤ (n : ℝ≥0∞) ^ p * μ (spanningSets μ n) :=
      calc (∫⁻ t, (Hn n t) ^ p ∂μ)
          ≤ ∫⁻ t, (spanningSets μ n).indicator (fun _ => (n : ℝ≥0∞) ^ p) t ∂μ :=
            lintegral_mono hbound
        _ = (n : ℝ≥0∞) ^ p * μ (spanningSets μ n) :=
            lintegral_indicator_const (measurableSet_spanningSets μ n) _
    have hlt : (n : ℝ≥0∞) ^ p * μ (spanningSets μ n) < ∞ :=
      ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp_nonneg (ENNReal.natCast_ne_top n))
        (measure_spanningSets_lt_top μ n)
    exact (lt_of_le_of_lt hle hlt).ne
  -- `(x^(1/p))^p = x`
  have hpow_eq : ∀ x : ℝ≥0∞, (x ^ (1 / p)) ^ p = x := by
    intro x
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  -- each truncated integral is `≤ RHS^p` (via `M004.a`)
  have hbound_n : ∀ n, (∫⁻ t, (Hn n t) ^ p ∂μ)
      ≤ (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
    intro n
    have hprofile := lintegral_rpow_profile_le hpq hG (hHn_meas n) (hHn_le n) (hfin n)
    calc (∫⁻ t, (Hn n t) ^ p ∂μ)
        = ((∫⁻ t, (Hn n t) ^ p ∂μ) ^ (1 / p)) ^ p := (hpow_eq _).symm
      _ ≤ (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) ^ p :=
          ENNReal.rpow_le_rpow hprofile hp_nonneg
  -- assemble: `∫⁻ t, (H t)^p ≤ RHS^p`, then take `(·)^(1/p)`
  have hHp_le : (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ)
      ≤ (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
    rw [hint_eq]; exact iSup_le hbound_n
  calc (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ((∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hHp_le hpq.one_div_pos.le
    _ = ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
        rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]

/-- **ENNReal continuous (integral) Minkowski inequality, full range `1 ≤ p`** (`M004.c`).

For a `SigmaFinite` measure `μ`, an `SFinite` measure `ν`, a real exponent `p` with `1 ≤ p`,
and a jointly measurable `G : α → β → ℝ≥0∞`,
`(∫⁻ t, (∫⁻ s, G t s ∂ν)^p ∂μ)^(1/p) ≤ ∫⁻ s, (∫⁻ t, (G t s)^p ∂μ)^(1/p) ∂ν`.

This is the reusable packet-local ENNReal-level continuous Minkowski inequality.  The proof
splits on `eq_or_lt_of_le hp`:

* `p = 1`: both `rpow` exponents are `1` and `1/p = 1`, so the inequality becomes the equality
  `∫⁻ t, ∫⁻ s, G t s ∂ν ∂μ = ∫⁻ s, ∫⁻ t, G t s ∂μ ∂ν`, which is the Tonelli swap
  `lintegral_lintegral_swap` (the `SFinite μ` instance is supplied by `SigmaFinite μ`).
* `1 < p`: apply `M004.b` (`lintegral_rpow_lintegral_le_of_one_lt`) with the conjugate exponent
  `q := p.conjExponent`, produced by `Real.HolderConjugate.conjExponent hp1`. -/
theorem lintegral_rpow_lintegral_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SFinite ν]
    {p : ℝ} (hp : 1 ≤ p)
    {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`: both sides collapse to a Tonelli swap, so the inequality is an equality.
    subst hp1
    simp only [ENNReal.rpow_one, div_one]
    exact le_of_eq (lintegral_lintegral_swap hG.aemeasurable)
  · -- `1 < p`: reduce to `M004.b` with the conjugate exponent `p.conjExponent`.
    exact lintegral_rpow_lintegral_le_of_one_lt
      (Real.HolderConjugate.conjExponent hp1) hG

/-- **`AEMeasurable` upgrade of the ENNReal integral Minkowski inequality** (`M004.d` bridge).

Same conclusion as `lintegral_rpow_lintegral_le` (`M004.c`) but only requires the uncurried
integrand to be `AEMeasurable` (rather than `Measurable`) for the product measure.  The
vector-valued deliverable below supplies `G t s = ‖F t s‖ₑ`, which is only `AEMeasurable`
(from `AEStronglyMeasurable.enorm`), so this upgrade is what lets the surface consume `M004.c`.

Proof: replace `G` by the measurable representative `g := hG.mk` of `Function.uncurry G`, apply
`M004.c` to the curried `fun t s => g (t, s)`, and transfer both iterated integrals back to `G`
via `lintegral_congr_ae`.  The outer/inner a.e. equalities come from `Measure.ae_ae_of_ae_prod`
applied to `hG.ae_eq_mk`; for the right-hand side (where the inner integral is over the *first*
variable) the product a.e. statement is first transported through `Prod.swap`
(`Measure.measurePreserving_swap`). -/
private theorem lintegral_rpow_lintegral_le_aemeasurable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SFinite ν]
    {p : ℝ} (hp : 1 ≤ p)
    {G : α → β → ℝ≥0∞} (hG : AEMeasurable (Function.uncurry G) (μ.prod ν)) :
    (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν := by
  set g := AEMeasurable.mk (Function.uncurry G) hG with hgdef
  have hg_meas : Measurable g := hG.measurable_mk
  have hgae : Function.uncurry G =ᵐ[μ.prod ν] g := hG.ae_eq_mk
  -- `M004.c` applied to the measurable curried representative
  have hmain : (∫⁻ t, (∫⁻ s, g (t, s) ∂ν) ^ p ∂μ) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂μ) ^ (1 / p) ∂ν :=
    lintegral_rpow_lintegral_le (μ := μ) (ν := ν) hp (G := fun t s => g (t, s)) hg_meas
  -- transfer the left-hand iterated integral back to `G`
  have hLHS : (∫⁻ t, (∫⁻ s, G t s ∂ν) ^ p ∂μ)
      = ∫⁻ t, (∫⁻ s, g (t, s) ∂ν) ^ p ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hgae] with t ht
    have hi : (∫⁻ s, G t s ∂ν) = ∫⁻ s, g (t, s) ∂ν := lintegral_congr_ae ht
    rw [hi]
  -- transfer the right-hand iterated integral back to `G` (needs the swapped a.e. statement)
  have hswap : ∀ᵐ z ∂(ν.prod μ), Function.uncurry G z.swap = g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hgae
  have hRHS : (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂μ) ^ (1 / p) ∂ν)
      = ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂μ) ^ (1 / p) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with s hs
    have hi : (∫⁻ t, (G t s) ^ p ∂μ) = ∫⁻ t, (g (t, s)) ^ p ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with t ht
      exact congrArg (· ^ p) ht
    rw [hi]
  rw [hLHS, hRHS]
  exact hmain

/-- **Vector-valued continuous (integral) Minkowski inequality for the Bochner integral**
(`M004.d`, the `M004` deliverable surface).

For a Banach space `E`, an exponent `p` with `1 ≤ p < ∞`, and a jointly a.e.-strongly-measurable
`F : ℝ → ℝ → E` whose `Lᵖ`-norm profile `s ↦ ‖F · s‖_p` has finite integral, the `Lᵖ` norm of the
parametric Bochner integral `t ↦ ∫ s, F t s` is controlled by the integral of the `Lᵖ` norms, and
the parametric integral is itself in `Lᵖ`:

`eLpNorm (fun t => ∫ s, F t s) p ≤ ∫⁻ s, eLpNorm (fun t => F t s) p`  and
`MemLp (fun t => ∫ s, F t s) p`.

This is the surface `M005` consumes (it instantiates `F t s = f s • g (t - s)`); the right-hand
side is rendered as the `ℝ≥0∞` integral of `eLpNorm`s (faithful to the source "integral of the
`Lᵖ` norms"), which `M005` converts to the real `‖f‖₁ ‖g‖ₚ` product.

Proof: set `G t s := ‖F t s‖ₑ` (jointly `AEMeasurable` via `AEStronglyMeasurable.enorm`).  Bridge
both `eLpNorm`s to `(∫⁻ … ^ p.toReal) ^ (1 / p.toReal)` via `eLpNorm_eq_lintegral_rpow_enorm`
(`p ≠ 0` from `1 ≤ p`, `p ≠ ∞`).  Bound `‖∫ s, F t s‖ₑ ≤ ∫⁻ s, G t s`
(`enorm_integral_le_lintegral_enorm`), raise to `p.toReal`, and apply the `AEMeasurable` ENNReal
Minkowski bridge with real exponent `p.toReal` (`1 ≤ p.toReal`).  The right-hand factor
`(∫⁻ t, (G t s) ^ p.toReal) ^ (1 / p.toReal)` agrees a.e. with `eLpNorm (fun t => F t s) p`
by product slice measurability. Since `p ≠ 0`, the finite `eLpNorm` bound gives `MemLp`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {F : ℝ → ℝ → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume))
    (h_rhs : (∫⁻ s, eLpNorm (fun t => F t s) p volume ∂volume) ≠ ∞) :
    MemLp (fun t => ∫ s, F t s) p volume ∧
    eLpNorm (fun t => ∫ s, F t s) p volume
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p volume ∂volume := by
  -- exponent bookkeeping
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    rwa [ENNReal.toReal_one] at this
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  -- joint a.e.-measurability of `(t, s) ↦ ‖F t s‖ₑ`
  have hGmeas : AEMeasurable (Function.uncurry fun t s => ‖F t s‖ₑ) (volume.prod volume) :=
    hF.enorm
  -- ENNReal Minkowski applied to `G t s = ‖F t s‖ₑ`
  have hmink := lintegral_rpow_lintegral_le_aemeasurable
    (μ := volume) (ν := volume) hpr1 hGmeas
  have hInt : AEStronglyMeasurable (fun t => ∫ s, F t s) volume :=
    hF.integral_prod_right'
  -- left-hand bound: `eLpNorm (∫) ≤ (∫⁻ t, (∫⁻ s, ‖F t s‖ₑ) ^ p.toReal) ^ (1 / p.toReal)`
  have hbound1 : eLpNorm (fun t => ∫ s, F t s) p volume
      ≤ (∫⁻ t, (∫⁻ s, ‖F t s‖ₑ ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hInt]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (div_nonneg zero_le_one hpr0.le)
    refine ENNReal.rpow_le_rpow ?_ hpr0.le
    exact enorm_integral_le_lintegral_enorm _
  -- assemble: chain the left bound, the ENNReal Minkowski, and the right `eLpNorm` identity
  have hbound : eLpNorm (fun t => ∫ s, F t s) p volume
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p volume ∂volume := by
    refine hbound1.trans (hmink.trans (le_of_eq (lintegral_congr_ae ?_)))
    filter_upwards [hF.prodMk_right] with s hs
    exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hs).symm
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).mpr
    (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr h_rhs)), hbound⟩

/-- **Joint a.e.-strong measurability of the convolution integrand** (`M005.a`,
packet-local auxiliary for the `L¹ ∗ Lᵖ → Lᵖ` Young inequality).

For `f g : ℝ → ℂ` with `f ∈ L¹` and `g ∈ Lᵖ`, the analyst convolution integrand
`(t, s) ↦ f s · g (t − s)` is a.e.-strongly measurable for the product measure
`volume.prod volume`.  This is the joint-measurability hypothesis that
`eLpNorm_integral_le_lintegral_eLpNorm` (`M004.d`) consumes at `F t s = f s · g (t − s)`.

The integrand factors as a product (`AEStronglyMeasurable.mul`) of the `s`-factor
`(t, s) ↦ f s` (`AEStronglyMeasurable.comp_snd`) and the shifted `g`-factor
`(t, s) ↦ g (t − s)`, obtained by composing `g` with the quasi-measure-preserving
difference map `(t, s) ↦ t − s` (`quasiMeasurePreserving_sub`, Lebesgue translation
invariance pushing `volume.prod volume` to `volume`). -/
private theorem aestronglyMeasurable_convolutionIntegrand {p : ℝ≥0∞} {f g : ℝ → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    AEStronglyMeasurable
      (Function.uncurry fun t s => f s * g (t - s)) (volume.prod volume) := by
  have hfs : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hgsub : AEStronglyMeasurable (fun z : ℝ × ℝ => g (z.1 - z.2)) (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)
  exact hfs.mul hgsub

/-- **A.e. slice strong measurability of the convolution integrand** (`M005.a` corollary
for `M005.d`).

For a.e. fixed `t`, the slice `s ↦ f s · g (t − s)` is a.e.-strongly measurable on
`volume`.  This is the per-`t` measurability fact the a.e.-definedness step (`M005.d`)
combines with the finite inner mass to upgrade to integrability of each slice; it is the
`prod → slice` transfer (`AEStronglyMeasurable.prodMk_left`) of the joint statement
`aestronglyMeasurable_convolutionIntegrand`. -/
private theorem ae_aestronglyMeasurable_convolutionIntegrand_slice {p : ℝ≥0∞} {f g : ℝ → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    ∀ᵐ t ∂volume, AEStronglyMeasurable (fun s => f s * g (t - s)) volume :=
  (aestronglyMeasurable_convolutionIntegrand hf hg).prodMk_left

/-- **Per-slice inner `Lᵖ` norm closed form** (`M005.b`, packet-local auxiliary for the
`L¹ ∗ Lᵖ → Lᵖ` Young inequality).

For a fixed real shift `s`, the `t`-slice `t ↦ f s · g (t − s)` of the convolution integrand
has `eLpNorm` equal to `‖f s‖ₑ · eLpNorm g p`, for every exponent `p` (in particular the full
closed range `1 ≤ p ≤ ∞` used by the packet; no `p < ∞` is needed here).

The proof rewrites the scalar product `f s · g (t − s)` as the constant scalar multiple
`f s • g (t − s)` (`Complex.smul_eq_mul`, pointwise), applies `eLpNorm_const_smul` to pull the
constant `f s` out as `‖f s‖ₑ`, and closes with the landed translation invariance lemma
`eLpNorm_comp_sub_right` (`M001`) to replace `eLpNorm (fun t => g (t − s)) p` by `eLpNorm g p`.
Only `AEStronglyMeasurable g` is required (automatic for the `MemLp g p` data downstream). -/
private theorem eLpNorm_convolutionIntegrand_slice {p : ℝ≥0∞} {f g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (s : ℝ) :
    eLpNorm (fun t => f s * g (t - s)) p volume = ‖f s‖ₑ * eLpNorm g p volume := by
  have hsmul : (fun t => f s * g (t - s)) = f s • fun t => g (t - s) := by
    funext t; simp [Pi.smul_apply, smul_eq_mul]
  rw [hsmul, eLpNorm_const_smul, eLpNorm_comp_sub_right g s hg]

/-- **Right-hand integral evaluation** (`M005.c`, packet-local auxiliary for the
`L¹ ∗ Lᵖ → Lᵖ` Young inequality).

The `s`-integral of the per-slice inner `Lᵖ` norms of the convolution integrand collapses to
the product `eLpNorm f 1 · eLpNorm g p`:
`(∫⁻ s, eLpNorm (fun t => f s * g (t − s)) p volume ∂volume) = eLpNorm f 1 volume * eLpNorm g p volume`.

The proof rewrites the integrand by the per-slice closed form
`eLpNorm_convolutionIntegrand_slice` (`M005.b`) to `‖f s‖ₑ · eLpNorm g p volume`, pulls the
constant `eLpNorm g p volume` out with `lintegral_mul_const'` (the constant-on-the-right
variant, which needs only `eLpNorm g p volume ≠ ∞` instead of measurability of `s ↦ ‖f s‖ₑ`),
and recognises `∫⁻ s, ‖f s‖ₑ = eLpNorm f 1 volume` via `eLpNorm_one_eq_lintegral_enorm`
(reversed). The a.e. strong measurability and finiteness hypotheses follow from
the corresponding `MemLp` hypotheses downstream. -/
private theorem lintegral_eLpNorm_convolutionIntegrand {p : ℝ≥0∞} {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hg_top : eLpNorm g p volume ≠ ∞) :
    (∫⁻ s, eLpNorm (fun t => f s * g (t - s)) p volume ∂volume)
      = eLpNorm f 1 volume * eLpNorm g p volume := by
  calc (∫⁻ s, eLpNorm (fun t => f s * g (t - s)) p volume ∂volume)
      = ∫⁻ s, ‖f s‖ₑ * eLpNorm g p volume ∂volume :=
        lintegral_congr fun s => eLpNorm_convolutionIntegrand_slice hg s
    _ = (∫⁻ s, ‖f s‖ₑ ∂volume) * eLpNorm g p volume :=
        lintegral_mul_const' _ _ hg_top
    _ = eLpNorm f 1 volume * eLpNorm g p volume := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hf]

/-- **Finiteness of the right-hand integral** (`M005.c`).

The right-hand integral evaluated by `lintegral_eLpNorm_convolutionIntegrand` is finite:
`(∫⁻ s, eLpNorm (fun t => f s * g (t − s)) p volume ∂volume) ≠ ∞`.  This is the `h_rhs`
hypothesis consumed by `eLpNorm_integral_le_lintegral_eLpNorm` (`M004.d`) in the `M005`
assembly.  It rewrites by the value identity and applies `ENNReal.mul_ne_top` to the two
finite factors `eLpNorm f 1 volume ≠ ∞` and `eLpNorm g p volume ≠ ∞`
(`MemLp.eLpNorm_ne_top`). -/
private theorem lintegral_eLpNorm_convolutionIntegrand_ne_top {p : ℝ≥0∞} {f g : ℝ → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    (∫⁻ s, eLpNorm (fun t => f s * g (t - s)) p volume ∂volume) ≠ ∞ := by
  rw [lintegral_eLpNorm_convolutionIntegrand
    hf.aestronglyMeasurable hg.aestronglyMeasurable hg.eLpNorm_ne_top]
  exact ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top

/-- **A.e. definedness of the convolution integrand** (`M005.d`, packet-local auxiliary for the
`L¹ ∗ Lᵖ → Lᵖ` Young inequality).

For `1 ≤ p < ∞`, `f ∈ L¹(ℝ,ℂ)` and `g ∈ Lᵖ(ℝ,ℂ)`, the convolution slice
`s ↦ f s · g (t − s)` is integrable on `volume` for a.e. `t`.  This is the a.e.-definedness
conjunct of the `M005` Young deliverable; the parametric Bochner integral
`t ↦ ∫ s, f s · g (t − s)` is then genuinely `(f ∗ g) t` for a.e. `t`.

Proof: set `G t s := ‖f s · g (t − s)‖ₑ` (jointly `AEMeasurable` via `M005.a` `.enorm`) and let
`H t := ∫⁻ s, G t s` be the inner mass.  The `AEMeasurable` ENNReal Minkowski bridge
`lintegral_rpow_lintegral_le_aemeasurable` (`M004.d`) at real exponent `p.toReal` bounds
`(∫⁻ t, (H t) ^ p.toReal) ^ (1 / p.toReal)` by `∫⁻ s, (∫⁻ t, (G t s) ^ p.toReal) ^ (1 / p.toReal)`.
The latter is `∫⁻ s, eLpNorm (t ↦ f s · g (t − s)) p` (unfolding
`eLpNorm_eq_lintegral_rpow_enorm_toReal`), which `M005.c`
(`lintegral_eLpNorm_convolutionIntegrand_ne_top`) shows is finite.  Hence
`∫⁻ t, (H t) ^ p.toReal ≠ ∞`, so `(H t) ^ p.toReal < ∞` a.e. (`ae_lt_top'`), giving `H t < ∞`
a.e. (`p.toReal > 0`).  Combined with the a.e. slice strong measurability
`ae_aestronglyMeasurable_convolutionIntegrand_slice` (`M005.a`) and
`hasFiniteIntegral_iff_enorm`, each slice is `Integrable`. -/
private theorem ae_integrable_convolutionIntegrand {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f g : ℝ → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    ∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume := by
  -- exponent bookkeeping
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    rwa [ENNReal.toReal_one] at this
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hinv0 : 0 < 1 / p.toReal := one_div_pos.mpr hpr0
  -- joint a.e.-measurability of `G t s = ‖f s · g (t − s)‖ₑ`
  have hGmeas : AEMeasurable
      (Function.uncurry fun t s => ‖f s * g (t - s)‖ₑ) (volume.prod volume) :=
    (aestronglyMeasurable_convolutionIntegrand hf hg).enorm
  -- the inner mass `H t = ∫⁻ s, ‖f s · g (t − s)‖ₑ` is a.e.-measurable in `t`
  have hH_aemeas : AEMeasurable
      (fun t => ∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume) volume :=
    hGmeas.lintegral_prod_right
  -- ENNReal Minkowski at exponent `p.toReal` (M004.d bridge)
  have hmink := lintegral_rpow_lintegral_le_aemeasurable
    (μ := volume) (ν := volume) hpr1 hGmeas
  -- the Minkowski RHS is the M005.c integral `∫⁻ s, eLpNorm (t ↦ f s · g (t − s)) p`, hence finite
  have hRHS_eq :
      (∫⁻ s, (∫⁻ t, (‖f s * g (t - s)‖ₑ) ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂volume)
        = ∫⁻ s, eLpNorm (fun t => f s * g (t - s)) p volume ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [(aestronglyMeasurable_convolutionIntegrand hf hg).prodMk_right] with s hs
    exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hs).symm
  have hRHS_ne_top :
      (∫⁻ s, (∫⁻ t, (‖f s * g (t - s)‖ₑ) ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂volume) ≠ ∞ := by
    rw [hRHS_eq]; exact lintegral_eLpNorm_convolutionIntegrand_ne_top hf hg
  -- hence the inner-mass `p.toReal`-power integral is finite
  have hLHS_ne_top :
      (∫⁻ t, (∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume) ^ p.toReal ∂volume) ≠ ∞ := by
    have hpow_ne_top :
        (∫⁻ t, (∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) ≠ ∞ :=
      (lt_of_le_of_lt hmink (lt_top_iff_ne_top.mpr hRHS_ne_top)).ne
    intro hA
    rw [hA, ENNReal.top_rpow_of_pos hinv0] at hpow_ne_top
    exact hpow_ne_top rfl
  -- the inner mass `H t` is finite a.e.
  have hH_lt : ∀ᵐ t ∂volume, (∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume) < ∞ := by
    have hpow_lt : ∀ᵐ t ∂volume,
        (∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume) ^ p.toReal < ∞ :=
      ae_lt_top' (hH_aemeas.pow_const p.toReal) hLHS_ne_top
    filter_upwards [hpow_lt] with t ht
    rw [lt_top_iff_ne_top] at ht ⊢
    intro hHtop
    rw [hHtop, ENNReal.top_rpow_of_pos hpr0] at ht
    exact ht rfl
  -- assemble integrability of each slice from finite inner mass + a.e. slice measurability
  filter_upwards [hH_lt, ae_aestronglyMeasurable_convolutionIntegrand_slice hf hg]
    with t hHt hslice
  exact ⟨hslice, hasFiniteIntegral_iff_enorm.mpr hHt⟩

/-- **Young's convolution inequality `L¹ ∗ Lᵖ → Lᵖ`, `p < ∞`** (`M005.e`, the `M005`
packet deliverable).

For `p` with `1 ≤ p < ∞`, `f ∈ L¹(ℝ, ℂ)` and `g ∈ Lᵖ(ℝ, ℂ)`, the analyst convolution
`t ↦ ∫ s, f s · g (t − s)`:

* is well defined for a.e. `t` (each slice `s ↦ f s · g (t − s)` is integrable),
* lies in `Lᵖ`, and
* obeys the Young bound `‖f ∗ g‖ₚ ≤ ‖f‖₁ · ‖g‖ₚ`,
  i.e. `eLpNorm (fun t => ∫ s, f s · g (t − s)) p ≤ eLpNorm f 1 · eLpNorm g p`.

This is the public, `ℂ`-valued, `p < ∞` packet surface (consumed downstream by the full-range
assembly).  It keeps the explicit analyst integrand `f s · g (t − s)` rather than
`MeasureTheory.convolution`, and does not introduce the real-scalar corollary or the `p = ∞`
endpoint.

Proof: instantiate the `M004` vector-valued continuous Minkowski surface
`eLpNorm_integral_le_lintegral_eLpNorm` (with `E := ℂ`) at the integrand
`F t s = f s · g (t − s)`, supplying joint a.e.-strong measurability from `M005.a`
(`aestronglyMeasurable_convolutionIntegrand`) and finiteness of the right-hand integral from
`M005.c` (`lintegral_eLpNorm_convolutionIntegrand_ne_top`).  This yields `MemLp` of the
parametric integral and the bound `eLpNorm (∫) ≤ ∫⁻ s, eLpNorm (t ↦ f s · g (t − s)) p`; rewrite
that right-hand integral to the product `eLpNorm f 1 · eLpNorm g p` via `M005.c`
(`lintegral_eLpNorm_convolutionIntegrand`).  The a.e.-definedness conjunct is `M005.d`
(`ae_integrable_convolutionIntegrand`). -/
theorem young_convolution_Lp_lt_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f g : ℝ → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    (∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume) ∧
    MemLp (fun t => ∫ s, f s * g (t - s)) p volume ∧
    eLpNorm (fun t => ∫ s, f s * g (t - s)) p volume
      ≤ eLpNorm f 1 volume * eLpNorm g p volume := by
  obtain ⟨hmem, hbound⟩ :=
    eLpNorm_integral_le_lintegral_eLpNorm (E := ℂ) hp1 hp_top
      (aestronglyMeasurable_convolutionIntegrand hf hg)
      (lintegral_eLpNorm_convolutionIntegrand_ne_top hf hg)
  refine ⟨ae_integrable_convolutionIntegrand hp1 hp_top hf hg, hmem, ?_⟩
  rwa [lintegral_eLpNorm_convolutionIntegrand
    hf.aestronglyMeasurable hg.aestronglyMeasurable hg.eLpNorm_ne_top]
    at hbound

/-- **A.e. `L∞` bound on the shifted profile** (`M006`, packet-local auxiliary for the
`L¹ ∗ L∞ → L∞` Young endpoint).

For `g : ℝ → ℂ` and a fixed evaluation point `t`, the shifted profile `s ↦ g (t − s)` is
bounded a.e. (in `s`) by the essential supremum `eLpNorm g ∞ volume`.  The unshifted a.e. bound
`‖g y‖ₑ ≤ eLpNormEssSup g volume` (`ae_le_eLpNormEssSup`, with `eLpNorm_exponent_top`) is
transported across the measure-preserving reflection-translation `s ↦ t − s`
(`measurePreserving_sub_left`, Lebesgue negation + translation invariance) via
`QuasiMeasurePreserving.ae`. -/
private theorem ae_enorm_comp_sub_le_eLpNorm (g : ℝ → ℂ) (t : ℝ)
    (hg : AEStronglyMeasurable g volume) :
    ∀ᵐ s ∂volume, ‖g (t - s)‖ₑ ≤ eLpNorm g ∞ volume := by
  have h : ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ eLpNorm g ∞ volume := by
    rw [eLpNorm_exponent_top hg]
    exact ae_le_eLpNormEssSup
  exact (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae h

/-- **Inner-mass `L∞` bound for the convolution integrand** (`M006`).

The total `enorm`-mass of the convolution slice `s ↦ f s · g (t − s)` is controlled by the
Young product `eLpNorm f 1 · eLpNorm g ∞`:
`∫⁻ s, ‖f s · g (t − s)‖ₑ ≤ eLpNorm f 1 volume · eLpNorm g ∞ volume`.

Split the integrand with `enorm_mul`, dominate the shifted factor by the a.e. essential-supremum
bound `ae_enorm_comp_sub_le_eLpNorm` (`lintegral_mono_ae`), pull the constant out with
`lintegral_mul_const'` (needs `eLpNorm g ∞ ≠ ∞`), and bound `∫⁻ s, ‖f s‖ₑ` by
`eLpNorm f 1` (`lintegral_eNorm_le_eLpNorm_one`). -/
private theorem lintegral_enorm_convolutionIntegrand_le {f g : ℝ → ℂ}
    (hg_top : eLpNorm g ∞ volume ≠ ∞) (t : ℝ) :
    ∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume ≤ eLpNorm f 1 volume * eLpNorm g ∞ volume := by
  calc ∫⁻ s, ‖f s * g (t - s)‖ₑ ∂volume
      = ∫⁻ s, ‖f s‖ₑ * ‖g (t - s)‖ₑ ∂volume := by simp_rw [enorm_mul]
    _ ≤ ∫⁻ s, ‖f s‖ₑ * eLpNorm g ∞ volume ∂volume :=
        lintegral_mono_ae ((ae_enorm_comp_sub_le_eLpNorm g t
          (aestronglyMeasurable_of_eLpNorm_ne_top hg_top)).mono fun s hs => by gcongr)
    _ = (∫⁻ s, ‖f s‖ₑ ∂volume) * eLpNorm g ∞ volume := lintegral_mul_const' _ _ hg_top
    _ ≤ eLpNorm f 1 volume * eLpNorm g ∞ volume := by
        gcongr
        exact lintegral_eNorm_le_eLpNorm_one

/-- **Pointwise `L∞` bound on the convolution** (`M006`).

For every `t`, the analyst convolution value is bounded by the Young product:
`‖∫ s, f s · g (t − s)‖ₑ ≤ eLpNorm f 1 volume · eLpNorm g ∞ volume`.  This is
`enorm_integral_le_lintegral_enorm` followed by the inner-mass bound
`lintegral_enorm_convolutionIntegrand_le`; it holds for *every* `t` (no a.e. exception), which is
what powers both the `essSup` endpoint bound and the a.e. integrability of the slices. -/
private theorem enorm_convolutionIntegral_le {f g : ℝ → ℂ}
    (hg_top : eLpNorm g ∞ volume ≠ ∞) (t : ℝ) :
    ‖∫ s, f s * g (t - s)‖ₑ ≤ eLpNorm f 1 volume * eLpNorm g ∞ volume :=
  (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_enorm_convolutionIntegrand_le hg_top t)

/-- **Young's convolution inequality `L¹ ∗ L∞ → L∞`** (`M006`, the `M006` packet deliverable,
`lemma_003` part B).

For `f ∈ L¹(ℝ, ℂ)` and `g ∈ L∞(ℝ, ℂ)`, the analyst convolution
`t ↦ ∫ s, f s · g (t − s)`:

* is well defined for a.e. `t` (each slice `s ↦ f s · g (t − s)` is integrable),
* lies in `L∞`, and
* obeys the Young endpoint bound `‖f ∗ g‖_∞ ≤ ‖f‖₁ · ‖g‖_∞`,
  i.e. `eLpNorm (fun t => ∫ s, f s · g (t − s)) ∞ ≤ eLpNorm f 1 · eLpNorm g ∞`.

This is the `p = ∞` endpoint branch of the closed-range Young inequality (the full-range
assembly combines it with `young_convolution_Lp_lt_top`).  It needs no continuous Minkowski
inequality: the whole bound is the pointwise `essSup` estimate.

Proof: the pointwise bound `enorm_convolutionIntegral_le` holds for every `t`, so the `essSup`
endpoint norm is bounded by `eLpNormEssSup_le_of_ae_enorm_bound` (after `eLpNorm_exponent_top`);
finiteness of that product gives `eLpNorm < ∞`, and together with
`AEStronglyMeasurable.integral_prod_right'` (joint measurability from
`aestronglyMeasurable_convolutionIntegrand`) yields `MemLp`.  Each slice is integrable a.e.: the
a.e. slice strong measurability `ae_aestronglyMeasurable_convolutionIntegrand_slice` plus the
finite inner mass `lintegral_enorm_convolutionIntegrand_le` (via `hasFiniteIntegral_iff_enorm`). -/
theorem young_convolution_Linf {f g : ℝ → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g ∞ volume) :
    (∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume) ∧
    MemLp (fun t => ∫ s, f s * g (t - s)) ∞ volume ∧
    eLpNorm (fun t => ∫ s, f s * g (t - s)) ∞ volume
      ≤ eLpNorm f 1 volume * eLpNorm g ∞ volume := by
  -- finiteness of the Young product (both factors are finite)
  have hfin : eLpNorm f 1 volume * eLpNorm g ∞ volume < ∞ :=
    ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top
  have hInt : AEStronglyMeasurable (fun t => ∫ s, f s * g (t - s)) volume :=
    (aestronglyMeasurable_convolutionIntegrand hf hg).integral_prod_right'
  -- the `essSup` endpoint bound, from the pointwise (every-`t`) bound
  have heLp : eLpNorm (fun t => ∫ s, f s * g (t - s)) ∞ volume
      ≤ eLpNorm f 1 volume * eLpNorm g ∞ volume := by
    rw [eLpNorm_exponent_top hInt]
    exact eLpNormEssSup_le_of_ae_enorm_bound
      (ae_of_all _ fun t => enorm_convolutionIntegral_le hg.eLpNorm_ne_top t)
  -- `MemLp` of the convolution: joint a.e.-strong measurability + finite endpoint norm
  have hmem : MemLp (fun t => ∫ s, f s * g (t - s)) ∞ volume :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (lt_of_le_of_lt heLp hfin)
  -- a.e. integrability of each slice: finite inner mass + a.e. slice strong measurability
  have hint : ∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume := by
    filter_upwards [ae_aestronglyMeasurable_convolutionIntegrand_slice hf hg] with t hslice
    refine ⟨hslice, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    exact lt_of_le_of_lt (lintegral_enorm_convolutionIntegrand_le hg.eLpNorm_ne_top t) hfin
  exact ⟨hint, hmem, heLp⟩

/-- **Young's convolution inequality, full closed range `1 ≤ p ≤ ∞`** (`M007`, the packet
deliverable `lemma_003` / MR1, ℂ-valued).

For any exponent `p : ℝ≥0∞` with `1 ≤ p` (so the whole closed range `1 ≤ p ≤ ∞`, since `p ≤ ∞`
always), `f ∈ L¹(ℝ, ℂ)` and `g ∈ Lᵖ(ℝ, ℂ)`, the analyst convolution
`t ↦ ∫ s, f s · g (t − s)`:

* is well defined for a.e. `t` (each slice `s ↦ f s · g (t − s)` is integrable),
* lies in `Lᵖ`, and
* obeys the Young bound `‖f ∗ g‖_p ≤ ‖f‖₁ · ‖g‖_p`,
  i.e. `eLpNorm (fun t => ∫ s, f s · g (t − s)) p ≤ eLpNorm f 1 · eLpNorm g p`.

This single statement spans the full closed range with the universal implicit constant `1` and no
`p`-dependent constant (`uniform_in_p`).  It is the assembly of the two endpoint branches: the
`p = ∞` case is `young_convolution_Linf` (`M006`), the `p ≠ ∞` (i.e. `1 ≤ p < ∞`) case is
`young_convolution_Lp_lt_top` (`M005`).  Both branches already produce the identical conjunction
surface, so the assembly is a single case split on `p = ∞`. -/
theorem young_convolution_Lp {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f g : ℝ → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    (∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume) ∧
    MemLp (fun t => ∫ s, f s * g (t - s)) p volume ∧
    eLpNorm (fun t => ∫ s, f s * g (t - s)) p volume
      ≤ eLpNorm f 1 volume * eLpNorm g p volume := by
  rcases eq_or_ne p ∞ with hp | hp
  · subst hp; exact young_convolution_Linf hf hg
  · exact young_convolution_Lp_lt_top hp1 hp hf hg

/-- **`eLpNorm` is preserved by the real-to-complex embedding** (`M008`, packet-local bridge).

For a.e. strongly measurable `h : ℝ → ℝ` and any exponent `p`, the `eLpNorm` of the `ℂ`-embedded function
`x ↦ (h x : ℂ)` equals the `eLpNorm` of `h`, for every measure `μ`.  The embedding
`Complex.ofReal` is norm-preserving (`Complex.norm_real : ‖(↑r : ℂ)‖ = ‖r‖`), and `eLpNorm`
depends only on the pointwise norm (`eLpNorm_norm`); this is the norm-side half of routing the
ℝ-valued Young inequality through the ℂ-valued `young_convolution_Lp` (`M007`). -/
private theorem eLpNorm_complex_ofReal (h : ℝ → ℝ) (p : ℝ≥0∞) (μ : Measure ℝ)
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm (fun x => (h x : ℂ)) p μ = eLpNorm h p μ := by
  exact eLpNorm_congr_norm_ae
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hh) hh
    (ae_of_all _ fun x => Complex.norm_real (h x))

/-- **Real-scalar Young convolution inequality `L¹ ∗ Lᵖ → Lᵖ`, full closed range `1 ≤ p ≤ ∞`**
(`M008`, the real-scalar corollary of the packet deliverable `lemma_003` / MR1).

For any exponent `p : ℝ≥0∞` with `1 ≤ p` (so the whole closed range `1 ≤ p ≤ ∞`, since `p ≤ ∞`
always), real-valued `f ∈ L¹(ℝ, ℝ)` and `g ∈ Lᵖ(ℝ, ℝ)`, the real-scalar convolution
`convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume`, which unfolds to the analyst integrand
`t ↦ ∫ s, f s * g (t − s)`:

* is well defined for a.e. `t` (each slice `s ↦ f s * g (t − s)` is integrable),
* lies in `Lᵖ`, and
* obeys the Young bound `‖f ∗ g‖_p ≤ ‖f‖₁ · ‖g‖_p`,
  i.e. `eLpNorm (convolution f g (mul ℝ ℝ) volume) p ≤ eLpNorm f 1 · eLpNorm g p`.

This is the real-valued surface that the Volterra absorption bound (`M009` / `lemma_005`) consumes
through the `mul ℝ ℝ` causal convolution (`causal_convolution_eq`, `M002`).  It is an **additive**
corollary: it does **not** replace the ℂ-valued `young_convolution_Lp` (`M007`), which remains the
packet's primary Young surface (theorem-drift firewall; a human `forbidden_change`).  No sign
hypothesis is needed — the bound holds for all real `f, g`.

Proof: embed `f, g` into `ℂ` via `Complex.ofReal` (`MemLp.ofReal`), apply the ℂ-valued
`young_convolution_Lp` (`M007`), and transport the three conclusions back to `ℝ`.  The complex
parametric integral is the `ℂ`-embedding of the real one
(`∫ s, (↑(f s):ℂ) * ↑(g (t−s)) = ↑(∫ s, f s * g (t−s))`, via `Complex.ofReal_mul` and
`integral_complex_ofReal`), so: the `eLpNorm`s transfer by `eLpNorm_complex_ofReal`; `MemLp`
transfers because `eLpNorm < ∞` is preserved and a.e.-strong measurability descends through the
continuous real part (`Complex.reCLM`, `Complex.ofReal_re`); a.e. slice integrability descends
through `Complex.reCLM.integrable_comp`.  The convolution `convolution f g (mul ℝ ℝ) volume` is
rewritten to `fun t => ∫ s, f s * g (t − s)` by `convolution_def` (`ContinuousLinearMap.mul_apply'`). -/
theorem young_convolution_Lp_real {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f g : ℝ → ℝ} (hf : MemLp f 1 volume) (hg : MemLp g p volume) :
    (∀ᵐ t ∂volume, Integrable (fun s => f s * g (t - s)) volume) ∧
    MemLp (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) p volume ∧
    eLpNorm (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) p volume
      ≤ eLpNorm f 1 volume * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  -- the real convolution is the analyst integrand `t ↦ ∫ s, f s * g (t − s)`
  have hconv : convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
      = fun t => ∫ s, f s * g (t - s) := by
    funext t; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
  -- ℂ-embedded data (built with `Complex.ofReal` so the bridge lemmas below apply)
  have hfC : MemLp (fun x => (f x : ℂ)) 1 volume :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (by
      rw [eLpNorm_complex_ofReal f 1 volume hf.aestronglyMeasurable]
      exact hf.eLpNorm_lt_top)
  have hgC : MemLp (fun x => (g x : ℂ)) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (by
      rw [eLpNorm_complex_ofReal g p volume hg.aestronglyMeasurable]
      exact hg.eLpNorm_lt_top)
  -- the ℂ-valued Young inequality (M007)
  obtain ⟨hint', hmem', hbd'⟩ := young_convolution_Lp hp1 hfC hgC
  -- the complex parametric integral is the embedding of the real one
  have hfun : (fun t => ∫ s, (f s : ℂ) * (g (t - s) : ℂ))
      = fun t => ((∫ s, f s * g (t - s) : ℝ) : ℂ) := by
    funext t
    calc (∫ s, (f s : ℂ) * (g (t - s) : ℂ))
        = ∫ s, ((f s * g (t - s) : ℝ) : ℂ) := by simp_rw [Complex.ofReal_mul]
      _ = ((∫ s, f s * g (t - s) : ℝ) : ℂ) := integral_complex_ofReal
  rw [hfun] at hmem' hbd'
  have hInt : AEStronglyMeasurable (fun t => ∫ s, f s * g (t - s)) volume := by
    have := Complex.reCLM.continuous.comp_aestronglyMeasurable hmem'.aestronglyMeasurable
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using this
  have hIntNorm := eLpNorm_complex_ofReal (fun t => ∫ s, f s * g (t - s)) p volume hInt
  rw [hconv]
  refine ⟨?_, ?_, ?_⟩
  · -- a.e. slice integrability, transported back through `Complex.reCLM`
    filter_upwards [hint'] with t ht
    have ht' : Integrable (fun s => ((f s * g (t - s) : ℝ) : ℂ)) volume := by
      simpa only [Complex.ofReal_mul] using ht
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp ht'
  · -- `MemLp` of the real convolution
    apply (memLp_iff_eLpNorm_of_ne_zero hp0).mpr
    have hfin := hmem'.eLpNorm_lt_top
    rwa [hIntNorm] at hfin
  · -- the Young bound, with all three `eLpNorm`s transferred to `ℝ`
    rw [hIntNorm, eLpNorm_complex_ofReal f 1 volume hf.aestronglyMeasurable,
      eLpNorm_complex_ofReal g p volume hg.aestronglyMeasurable] at hbd'
    exact hbd'

/-- **Volterra absorption in `Lᵖ(0,∞)`** (`M009`, the packet deliverable `lemma_005` / MR2,
per-mode form).

For an exponent `p : ℝ≥0∞` with `1 ≤ p` (so the full closed range `1 ≤ p ≤ ∞`, since `p ≤ ∞`
always), a causal kernel `K0 ∈ L¹(0,∞)` and data `G ∈ Lᵖ(0,∞)` (both real-valued; here
`L^q(0,∞)` is the restricted measure `volume.restrict (Set.Ioi 0)`), the causal Volterra
operator output `t ↦ ∫_{(0,t]} K0(t − τ) · G(τ) dτ`:

* lies in `Lᵖ(0,∞)`, and
* obeys the absorption bound `‖output‖_{Lᵖ(0,∞)} ≤ ε₀(k) · ‖G‖_{Lᵖ(0,∞)}`,
  with the per-mode kernel mass `ε₀(k) := eLpNorm K0 1 (volume.restrict (Set.Ioi 0))`
  (the `L¹(0,∞)` norm of the kernel; equal to `∫₀^∞ K0` when `K0 ≥ 0`).

The membership hypothesis `MemLp K0 1 (volume.restrict (Set.Ioi 0))` is the faithful Lean
encoding of "`K0(·,k)` measurable with `ε₀(k) = ∫₀^∞ K0 < ∞`" (`Q-H1`: it carries both the
measurability and the finiteness of the kernel mass); likewise `hG` encodes `G(·,k) ∈ Lᵖ(0,∞)`.
The implicit constant is `1` and `ε₀(k)` is data (no `p`-dependent constant); the uniform
`sup_k` step is kept strictly outside this per-mode bound (see
`volterra_absorption_Lp_uniform`).

Proof (the source §3 zero-extension argument): zero-extend `K0`, `G` by `Set.indicator (Set.Ici 0)`
to the full line, where the half-line `Lᵖ` norms are preserved (`M003`,
`eLpNorm_indicator_Ici_eq_eLpNorm_restrict_Ioi` / `memLp_indicator_Ici_iff_restrict_Ioi`); apply
the real-scalar Young inequality (`M008`, `young_convolution_Lp_real`) to obtain `MemLp` and the
bound `‖K̄ ∗ Ḡ‖_p ≤ ‖K̄‖₁ · ‖Ḡ‖_p` on `ℝ`; identify the convolution with the causal integral on
`(0,∞)` (`M002`, `causal_convolution_eq`, which holds at every `t ≥ 0`, hence a.e. for
`volume.restrict (Set.Ioi 0)`); and move the bound from the full line down to `(0,∞)` by
monotonicity of `eLpNorm` under `Measure.restrict_le_self`. -/
theorem volterra_absorption_Lp {p : ℝ≥0∞} (hp1 : 1 ≤ p) {K0 G : ℝ → ℝ}
    (hK0 : MemLp K0 1 (volume.restrict (Set.Ioi 0)))
    (hG : MemLp G p (volume.restrict (Set.Ioi 0))) :
    MemLp (fun t => ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ) p (volume.restrict (Set.Ioi 0)) ∧
    eLpNorm (fun t => ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ) p (volume.restrict (Set.Ioi 0))
      ≤ eLpNorm K0 1 (volume.restrict (Set.Ioi 0))
        * eLpNorm G p (volume.restrict (Set.Ioi 0)) := by
  -- zero-extensions to the full line, with the half-line `Lᵖ` membership preserved (`M003`)
  have hKbar : MemLp (Set.indicator (Set.Ici 0) K0) 1 volume :=
    memLp_indicator_Ici_iff_restrict_Ioi.mpr hK0
  have hGbar : MemLp (Set.indicator (Set.Ici 0) G) p volume :=
    memLp_indicator_Ici_iff_restrict_Ioi.mpr hG
  -- real-scalar Young on the full line (`M008`): membership and the `‖·‖₁ · ‖·‖ₚ` bound
  obtain ⟨-, hconv_mem, hconv_bd⟩ := young_convolution_Lp_real hp1 hKbar hGbar
  -- on `(0,∞)` the full-line convolution is the causal integral (`M002`, every `t ≥ 0`)
  have hae : convolution (Set.indicator (Set.Ici 0) K0) (Set.indicator (Set.Ici 0) G)
        (ContinuousLinearMap.mul ℝ ℝ) volume
      =ᵐ[volume.restrict (Set.Ioi 0)] fun t => ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact causal_convolution_eq K0 G (Set.mem_Ioi.mp ht).le
  -- membership of the causal output on `(0,∞)`
  have hmem : MemLp (fun t => ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ) p
      (volume.restrict (Set.Ioi 0)) :=
    (hconv_mem.restrict (Set.Ioi 0)).ae_eq hae
  -- the absorption bound: congr to the convolution, drop to `(0,∞)`, Young, half-line isometry
  refine ⟨hmem, ?_⟩
  calc eLpNorm (fun t => ∫ τ in Set.Ioc 0 t, K0 (t - τ) * G τ) p (volume.restrict (Set.Ioi 0))
      = eLpNorm (convolution (Set.indicator (Set.Ici 0) K0) (Set.indicator (Set.Ici 0) G)
          (ContinuousLinearMap.mul ℝ ℝ) volume) p (volume.restrict (Set.Ioi 0)) :=
        (eLpNorm_congr_ae hae).symm
    _ ≤ eLpNorm (convolution (Set.indicator (Set.Ici 0) K0) (Set.indicator (Set.Ici 0) G)
          (ContinuousLinearMap.mul ℝ ℝ) volume) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm (Set.indicator (Set.Ici 0) K0) 1 volume
          * eLpNorm (Set.indicator (Set.Ici 0) G) p volume := hconv_bd
    _ = eLpNorm K0 1 (volume.restrict (Set.Ioi 0))
          * eLpNorm G p (volume.restrict (Set.Ioi 0)) := by
        rw [eLpNorm_indicator_Ici_eq_eLpNorm_restrict_Ioi,
          eLpNorm_indicator_Ici_eq_eLpNorm_restrict_Ioi]

/-- **Uniform-in-frequency Volterra absorption** (`M009`, the second inequality of `lemma_005` /
MR2, `uniform_in_frequency`).

With a family of causal kernels `K0 : ι → ℝ → ℝ` and data `G : ι → ℝ → ℝ` indexed by the
frequencies (the index type `ι` standing for the relevant modes), and a chosen mode `k : ι`, the
per-mode absorption bound of `volterra_absorption_Lp` chains with the uniform kernel mass
`ε₀ := ⨆ j, eLpNorm (K0 j) 1 (volume.restrict (Set.Ioi 0)) = sup_k ε₀(k)`:

`‖output(k)‖_{Lᵖ(0,∞)} ≤ ε₀(k) · ‖G(k)‖_{Lᵖ(0,∞)} ≤ ε₀ · ‖G(k)‖_{Lᵖ(0,∞)}`.

The supremum is kept strictly **outside** the per-mode bound (no circular `∃`): `ε₀(k) ≤ ε₀` is a
single `le_iSup` and the result is monotonicity of multiplication (`mul_le_mul'`).  This is the
`≤ ε₀ · ‖G‖` half of the source two-step bound `eq:absorption`. -/
theorem volterra_absorption_Lp_uniform {ι : Type*} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {K0 G : ι → ℝ → ℝ} (k : ι)
    (hK0 : MemLp (K0 k) 1 (volume.restrict (Set.Ioi 0)))
    (hG : MemLp (G k) p (volume.restrict (Set.Ioi 0))) :
    eLpNorm (fun t => ∫ τ in Set.Ioc 0 t, K0 k (t - τ) * G k τ) p (volume.restrict (Set.Ioi 0))
      ≤ (⨆ j, eLpNorm (K0 j) 1 (volume.restrict (Set.Ioi 0)))
        * eLpNorm (G k) p (volume.restrict (Set.Ioi 0)) :=
  (volterra_absorption_Lp hp1 hK0 hG).2.trans
    (mul_le_mul' (le_iSup (fun j => eLpNorm (K0 j) 1 (volume.restrict (Set.Ioi 0))) k) le_rfl)

end Volterra
