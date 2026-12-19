import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Identities

/-!
# The weighted mixed coefficient square functional

Blueprint item 22 — tex B **Def 7** (`𝓜(Wa) := ∑ₖ ∫ W(k, η)²|a(k, η)|² dη`) and tex B **Thm 2**,
together with tex A **Def 4.3** (the weighted Fourier square functional `S_w`, which is the
`n = 0` slice).

This module is deliberately **weight-agnostic and symbol-agnostic**: it imports only
`Plancherel/Identities`, and specifically *not* `Multiplier/Bracket` or `Multiplier/Weight`.  A
weight here is an arbitrary real-valued function `MixedWeight d n`; the Sobolev and Gevrey weights
enter two layers up.

## Normalization: constant-free, and this is a *tripwire*

`weightedCoeffSq` carries **no** `(2π)^d`.  tex B Def 7, the mixed target, has no constant at all;
tex A Def 4.3's `(2π)^d` is precisely the box-Parseval constant of tex A Thm 2.6, which is `1` in
the locked mass-1 (`F0-native`) convention already used by `plancherel` (item 15.1) and
`norm_Fcyl_symm` (item 17.4).  The regression test is `weightedFourierSq_one`
(`S_1(f) = ‖f‖²_{L²}`, constant `1`): it is *false* if any `(2π)` enters this file, and it is what
`H⁰ = L²` **with equal norms** (tex A Lemma 5.8, `sobolevNorm_zero_eq_norm`) is built from.  No
`Real.pi` occurs anywhere in this file, and none may be added.

## Two functionals, one on each side of the transform

* `weightedCoeffSq W a` — tex B's, on a bare coefficient field `a : CoeffIndex d n → ℂ`.
  Deliberately **not** restricted to `CoeffL2 d n`: the weighted multiplier estimates apply it to
  `formalCoeff m f`, which is not in `L²` a priori.
* `weightedFourierSq W f = weightedCoeffSq W (Fcyl d n f)` — tex A's `S_w(f)`, on a cylinder
  function.  Well defined because `weightedCoeffSq_congr_ae` makes the functional
  representative-independent.

Both are `ℝ≥0∞`-valued and use `∫⁻`: the source's quantity is explicitly "possibly infinite", and
`∫⁻` needs no integrability side condition.  The real, Bochner display form is recovered in
`Weighted/Space.lean` (`weightedNorm_sq_eq_tsum_integral`) off item 15.1.

## The crux: `weightedCoeffSq_eq_eLpNorm_sq`

The weighted square functional is the *square of an `eLpNorm` of the pointwise product*
`(W · a)`.  With that identity the sharp triangle inequality (tex A Lemma 4.6) is `eLpNorm_add_le`,
definiteness (tex A Prop 4.7) is `eLpNorm_eq_zero_iff` plus "divide by `W > 0`", and tex A
Lemmas 7.2/7.4 are `eLpNorm_congr_ae`.  All of that lives in `Weighted/Space.lean`; this file
supplies the identity and the hypothesis-free algebra underneath it.

## Disclosed weakening (h) — the measurability hypothesis (human-approved 2026-07-26)

`weightedCoeffSq_eq_lintegral`, `weightedCoeffSq_eq_eLpNorm_sq` and the closure lemmas carry
`hW : ∀ k, Measurable (W k)`, which has **no counterpart in tex A §§4–7**: there the weight lives
on `ℤ^d`, where every function is measurable.  It is forced by the continuum velocity-frequency
leg, and it is stated in the honest minimal per-`k` form; the uncurried product form the measure
theory needs is recovered once, in `measurable_weight_uncurry`.  Same class as approved
weakenings (c) and (f).  It is **discharged**, not propagated, on every Sobolev/Gevrey-level
statement (`measurable_sobolevWeight`, `measurable_sobolevGevreyWeight`).

## Blueprint correction: closure genuinely needs measurability (deviation, flagged for review)

The blueprint planned `weightedCoeffSq_add_le` (item 22.11) as **fully hypothesis-free**, so that
`weightedSubspace` would be total in the weight.  That exact statement is **false**: `∫⁻` is
defined as a supremum over simple functions below the integrand and is therefore *superadditive*,
not subadditive, for a non-measurable integrand.  Concretely, for `n ≥ 1` take
`A ⊆ EuclideanSpace ℝ (Fin n)` a saturated non-measurable set (inner measure `0`, full outer
measure), `W = 1` (**measurable**), `a (k, η) = 1_A η` and `b (k, η) = 1_{Aᶜ} η`: every simple
function below `‖a (k, ·)‖ₑ²` is supported in a measurable subset of `A`, hence null, so
`weightedCoeffSq 1 a = weightedCoeffSq 1 b = 0`, while `a + b = 1` gives
`weightedCoeffSq 1 (a + b) = ⊤`.

**Precision (audit finding E1):** the counterexample uses `W = 1`, so what it actually refutes is
the version *without coefficient-field measurability* — it establishes that `ha`/`hb`
(`AEStronglyMeasurable`) are genuinely necessary, not that `hW` is.  `hW : ∀ k, Measurable (W k)`
is added here because the chosen proof route goes through `weightedCoeffSq_eq_lintegral` and
`lintegral_add_left'`, both of which need the product integrand `W · a` measurable; a `hW`-free
route through a maximal measurable minorant of `W` is not ruled out and is not attempted.  Since
every concrete weight in this development discharges `hW` trivially (`measurable_sobolevWeight`,
`measurable_sobolevGevreyWeight`), this is a proof-route cost, not a fidelity cost — but it is
disclosed as "needed for this proof", not "proven necessary", so a later slice is free to remove it
if it finds a `hW`-free argument.  Either way, `hW` (plus `ha`/`hb`, free on the `f`-side via
`Lp.aestronglyMeasurable`) is added to items 22.11/22.12/22.14/22.21/22.22, and `weightedSubspace`
(item 23.1) takes `hW` as an argument.

**The crude constant `4` is still worth keeping**, and the split the blueprint designed is still
real: the crude route needs *no nonnegativity* of the weight, so closure — and hence
`weightedSubspace` itself — is independent of the sign of `W`, while the sharp triangle inequality
(`weightedNorm_add_le`, tex A Lemma 4.6) needs `0 ≤ W` as well.  No source statement is weakened
by the constant `4`: it is only the closure clause of tex B Thm 2, for which any finite constant
suffices.

## Deliberate strengthenings

`weightedCoeffSq_le_of_le_mul` and `weightedCoeffSq_mono_weight` are stated **without** the
nonnegativity hypothesis `0 ≤ W₁` that tex B Thm 2 carries: `ENNReal.ofReal` is monotone and
sends negatives to `0`, so the domination inequality holds regardless.  Same pattern as
`mixedBracket_rpow_le_rpow` (item 18.20) dropping the source's `0 ≤ σ₁`.
`weightedCoeffSq_smul` / `weightedCoeffSq_neg` and their `f`-side companions are hypothesis-free,
where tex A Lemma 4.5 restricts to `f ∈ H_w`.

## Main declarations

* `MixedWeight` (22.1), `measurable_weight_uncurry` (22.2).
* `weightedCoeffSq` (22.3) — tex B **Def 7** — with `weightedCoeffSq_congr_ae` (22.4),
  `weightedCoeffSq_one` (22.5, `= 𝓜`, tex B Def 4), `weightedCoeffSq_zero` (22.6),
  `weightedCoeffSq_smul` (22.7), `weightedCoeffSq_neg` (22.8),
  `weightedCoeffSq_le_of_le_mul` (22.9), `weightedCoeffSq_mono_weight` (22.10).
* `weightedCoeffSq_eq_lintegral` (22.15), `weightedCoeffSq_eq_eLpNorm_sq` (22.16 — the crux).
* `weightedCoeffSq_add_le` (22.11), `weightedCoeffSq_add_ne_top` (22.12),
  `weightedCoeffSq_smul_ne_top` (22.13), `weightedCoeffSq_sub_ne_top` (22.14) — tex B **Thm 2**.
* `weightedFourierSq` (22.17) — tex A **Def 4.3** — with `weightedFourierSq_zero` (22.18),
  `weightedFourierSq_smul` (22.19), `weightedFourierSq_neg` (22.20),
  `weightedFourierSq_add_le` (22.21), `weightedFourierSq_add_ne_top` (22.22),
  `weightedFourierSq_smul_ne_top`, `weightedFourierSq_one` (22.23 — the normalization anchor),
  `enorm_sq_le_weightedFourierSq` (22.24), `weightedFourierSq_le_of_le_mul` (22.25),
  `weightedFourierSq_mono_weight` (22.26).
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-! ## Items 22.1–22.2 — mixed weights -/

/-- **Item 22.1.  A mixed Fourier weight** (tex B **Def 7**'s `W(k, η)`; tex A **Def 4.1**'s
`w : ℤ^d → ℝ` is the `n = 0` slice): a real-valued function of the two frequency variables.

**Curried** in `(k) (η)`, per decision gate `D2-a`, so that `sobolevGevreyWeight σ lam s` *is* a
`MixedWeight d n` with no adapter.  Positivity (tex A Def 4.1) and `L²`-domination (tex A Def 4.2)
are **not** fields: they are properties, imposed as hypotheses exactly where used. -/
abbrev MixedWeight (d n : ℕ) : Type :=
  (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ

/-- **Item 22.2.**  The once-and-for-all bridge from the per-`k` measurability hypothesis
`hW : ∀ k, Measurable (W k)` — the honest minimum, and automatic in the source's discrete setting
— to measurability of the uncurried weight on `CoeffIndex d n`.

The **first** factor of `CoeffIndex d n` is the countable one, so this is
`measurable_from_prod_countable_right`. -/
theorem measurable_weight_uncurry {W : MixedWeight d n} (hW : ∀ k, Measurable (W k)) :
    Measurable fun p : CoeffIndex d n => W p.1 p.2 :=
  measurable_from_prod_countable_right hW

/-! ## Items 22.3–22.10 — the functional and its hypothesis-free algebra -/

/-- **Item 22.3.  The weighted mixed coefficient square functional** (tex B **Def 7**):

`𝓜(Wa) := ∑ₖ ∫_{ℝⁿ} W(k, η)² |a(k, η)|² dη`.

tex A **Def 4.3**'s `S_w` is the `n = 0` slice, **without** its `(2π)^d` (see the module
docstring: that constant is the box-Parseval constant, which is `1` here).

`ℝ≥0∞`-valued and total: every weight (negative values are sent to `0` by `ENNReal.ofReal`) and
every bare coefficient field, with no summability, measurability or `L²` hypothesis. -/
noncomputable def weightedCoeffSq (W : MixedWeight d n) (a : CoeffIndex d n → ℂ) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
    ENNReal.ofReal (W k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2

/-- **Item 22.4.**  The functional only sees the a.e.-class of the coefficient field.  This is
what makes `weightedFourierSq` well defined on `Lp` classes. -/
theorem weightedCoeffSq_congr_ae (W : MixedWeight d n) {a b : CoeffIndex d n → ℂ}
    (h : a =ᵐ[coeffMeasure d n] b) : weightedCoeffSq W a = weightedCoeffSq W b := by
  refine tsum_congr fun k => lintegral_congr_ae ?_
  filter_upwards [ae_slice_of_ae_coeffMeasure h k] with η hη
  rw [hη]

/-- **Item 22.5.**  At weight `1` the functional *is* tex B **Def 4**'s unweighted `𝓜(a)`, **with
no constant** — the internal-consistency check that the `(2π)^d` resolution turns on. -/
theorem weightedCoeffSq_one (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq (1 : MixedWeight d n) a
      = ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a (k, η)‖ₑ ^ 2 := by
  simp [weightedCoeffSq]

/-- **Item 22.6.** -/
@[simp]
theorem weightedCoeffSq_zero (W : MixedWeight d n) :
    weightedCoeffSq W (0 : CoeffIndex d n → ℂ) = 0 := by
  simp [weightedCoeffSq]

/-- **Item 22.7** (tex A **Lemma 4.5**, coefficient level).  Homogeneity of degree `2`,
**hypothesis-free**: no measurability, no positivity, no finiteness.  tex A Lemma 4.5 states it
only for `f ∈ H_w`. -/
theorem weightedCoeffSq_smul (W : MixedWeight d n) (c : ℂ) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W (c • a) = ‖c‖ₑ ^ 2 * weightedCoeffSq W a := by
  rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun η => ?_
  rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
  ring

/-- **Item 22.8** (tex B **Thm 2**'s negation clause, functional level). -/
theorem weightedCoeffSq_neg (W : MixedWeight d n) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W (-a) = weightedCoeffSq W a := by
  refine tsum_congr fun k => lintegral_congr fun η => ?_
  rw [Pi.neg_apply, enorm_neg]

/-- **Item 22.9** (tex B **Thm 2**, domination clause):

`0 ≤ W₁ ≤ C·W₂  ⟹  𝓜(W₁a) ≤ C²𝓜(W₂a)`.

The constant `C` is bound **outside** `k`, `η` and `a` in the type, so no `∀ ∃ C` inversion is
possible.  The source's `0 ≤ W₁` is **dropped as unnecessary** (`ENNReal.ofReal` is monotone and
kills negatives); the "then `a` lies in the `W₁`-weighted space" clause is immediate from `≠ ⊤` on
the right. -/
theorem weightedCoeffSq_le_of_le_mul {W₁ W₂ : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k η, W₁ k η ≤ C * W₂ k η) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W₁ a ≤ ENNReal.ofReal C ^ 2 * weightedCoeffSq W₂ a := by
  rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun η => ?_
  have hpt : ENNReal.ofReal (W₁ k η) ≤ ENNReal.ofReal C * ENNReal.ofReal (W₂ k η) := by
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h k η)
  calc ENNReal.ofReal (W₁ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2
      ≤ (ENNReal.ofReal C * ENNReal.ofReal (W₂ k η)) ^ 2 * ‖a (k, η)‖ₑ ^ 2 := by gcongr
    _ = ENNReal.ofReal C ^ 2 * (ENNReal.ofReal (W₂ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2) := by
        rw [mul_pow]; ring

/-- **Item 22.10.**  The `C = 1` case of `weightedCoeffSq_le_of_le_mul`: the functional is monotone
in the weight.  The workhorse behind every monotonicity statement of the Sobolev and Gevrey
layers (tex A Lemmas 6.8/6.9). -/
theorem weightedCoeffSq_mono_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η ≤ W₂ k η)
    (a : CoeffIndex d n → ℂ) : weightedCoeffSq W₁ a ≤ weightedCoeffSq W₂ a := by
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun η => ?_
  gcongr
  exact h k η

/-! ## Items 22.15–22.16 — the measurable forms, and the crux of the slice

These two are placed before the closure lemmas because, contrary to the blueprint's plan, closure
genuinely consumes `weightedCoeffSq_eq_lintegral` (module docstring, "Blueprint correction"). -/

/-- **Item 22.15.**  The product-measure form of tex B Def 7: against `coeffMeasure d n` the
lattice sum and the velocity-frequency integral are one lower Lebesgue integral. -/
theorem weightedCoeffSq_eq_lintegral {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    weightedCoeffSq W a
      = ∫⁻ p, ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 ∂(coeffMeasure d n) := by
  rw [weightedCoeffSq]
  refine (lintegral_coeffMeasure_eq_tsum_lintegral
    (f := fun p : CoeffIndex d n => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2) ?_).symm
  exact ((((measurable_weight_uncurry hW).ennreal_ofReal).pow_const 2).aemeasurable).mul
    (ha.enorm.pow_const 2)

/-- **Item 22.16.  CRUX.**  The weighted square functional is the **square of an `eLpNorm` of the
pointwise product** `W · a`:

`𝓜(Wa) = ‖(k, η) ↦ W(k, η) a(k, η)‖²_{L²(coeffMeasure)}`.

This is the single most load-bearing identity of the weighted layer: it turns tex A Lemma 4.6
(sharp triangle inequality), tex A Prop 4.7 (definiteness) and tex A Lemmas 7.2/7.4 into
`eLpNorm` API calls, with no auxiliary `ℓ²` sequence and no Minkowski argument by hand. -/
theorem weightedCoeffSq_eq_eLpNorm_sq {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {a : CoeffIndex d n → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    weightedCoeffSq W a
      = eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p) 2
          (coeffMeasure d n) ^ 2 := by
  have hWa : AEStronglyMeasurable (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ) * a p)
      (coeffMeasure d n) :=
    (Complex.measurable_ofReal.comp (measurable_weight_uncurry hW)).aestronglyMeasurable.mul ha
  rw [eLpNorm_two_sq _ _ hWa, weightedCoeffSq_eq_lintegral hW ha]
  refine lintegral_congr fun p => ?_
  rw [enorm_mul, ← ofReal_norm_eq_enorm ((W p.1 p.2 : ℝ) : ℂ), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hWnn p.1 p.2), mul_pow]

/-! ## Items 22.11–22.14 — closure  [tex B **Thm 2**] -/

/-- **Item 22.11** (tex B **Thm 2**, the closure-under-addition estimate).  The **crude** bound,
with constant `4` in place of the source's sharp triangle inequality — deliberately, because it is
only the closure clause, for which any finite constant suffices, and because the crude route needs
**no nonnegativity of the weight**.  The sharp inequality is `weightedNorm_add_le` (tex A
Lemma 4.6), which additionally needs `0 ≤ W`.

The measurability hypotheses are **not** in the blueprint's plan and are unavoidable: `∫⁻` is
superadditive, not subadditive, for non-measurable integrands (module docstring, "Blueprint
correction"). -/
theorem weightedCoeffSq_add_le {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {a b : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (hb : AEStronglyMeasurable b (coeffMeasure d n)) :
    weightedCoeffSq W (a + b) ≤ 4 * (weightedCoeffSq W a + weightedCoeffSq W b) := by
  have hmg : AEMeasurable
      (fun p : CoeffIndex d n => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2)
      (coeffMeasure d n) :=
    ((((measurable_weight_uncurry hW).ennreal_ofReal).pow_const 2).aemeasurable).mul
      (ha.enorm.pow_const 2)
  rw [weightedCoeffSq_eq_lintegral hW (ha.add hb), weightedCoeffSq_eq_lintegral hW ha,
    weightedCoeffSq_eq_lintegral hW hb]
  calc ∫⁻ p, ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖(a + b) p‖ₑ ^ 2 ∂(coeffMeasure d n)
      ≤ ∫⁻ p, 4 * (ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2
          + ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖b p‖ₑ ^ 2) ∂(coeffMeasure d n) := by
        refine lintegral_mono fun p => ?_
        have hsup : ‖a p‖ₑ + ‖b p‖ₑ ≤ 2 * (‖a p‖ₑ ⊔ ‖b p‖ₑ) := by
          rw [two_mul]; exact add_le_add le_sup_left le_sup_right
        have hmax : (‖a p‖ₑ ⊔ ‖b p‖ₑ) ^ 2 ≤ ‖a p‖ₑ ^ 2 + ‖b p‖ₑ ^ 2 := by
          rcases le_total ‖a p‖ₑ ‖b p‖ₑ with hab | hab
          · rw [sup_eq_right.mpr hab]; exact le_add_self
          · rw [sup_eq_left.mpr hab]; exact le_self_add
        have hpt : ‖(a + b) p‖ₑ ^ 2 ≤ 4 * (‖a p‖ₑ ^ 2 + ‖b p‖ₑ ^ 2) := by
          calc ‖(a + b) p‖ₑ ^ 2 ≤ (2 * (‖a p‖ₑ ⊔ ‖b p‖ₑ)) ^ 2 := by
                gcongr
                exact le_trans (by rw [Pi.add_apply]; exact enorm_add_le _ _) hsup
            _ = 4 * (‖a p‖ₑ ⊔ ‖b p‖ₑ) ^ 2 := by rw [mul_pow]; norm_num
            _ ≤ 4 * (‖a p‖ₑ ^ 2 + ‖b p‖ₑ ^ 2) := by gcongr
        calc ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖(a + b) p‖ₑ ^ 2
            ≤ ENNReal.ofReal (W p.1 p.2) ^ 2 * (4 * (‖a p‖ₑ ^ 2 + ‖b p‖ₑ ^ 2)) := by gcongr
          _ = 4 * (ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2
              + ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖b p‖ₑ ^ 2) := by ring
    _ = 4 * (∫⁻ p, ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 ∂(coeffMeasure d n)
          + ∫⁻ p, ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖b p‖ₑ ^ 2 ∂(coeffMeasure d n)) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hmg]

/-- **Item 22.12** (tex B **Thm 2**, closure under addition). -/
theorem weightedCoeffSq_add_ne_top {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {a b : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (hb : AEStronglyMeasurable b (coeffMeasure d n)) (hat : weightedCoeffSq W a ≠ ⊤)
    (hbt : weightedCoeffSq W b ≠ ⊤) : weightedCoeffSq W (a + b) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (weightedCoeffSq_add_le hW ha hb)

/-- **Item 22.13** (tex B **Thm 2**, closure under scalar multiplication; tex A **Lemma 4.5**).
Hypothesis-free in the weight. -/
theorem weightedCoeffSq_smul_ne_top {W : MixedWeight d n} {a : CoeffIndex d n → ℂ} (c : ℂ)
    (ha : weightedCoeffSq W a ≠ ⊤) : weightedCoeffSq W (c • a) ≠ ⊤ := by
  rw [weightedCoeffSq_smul]
  exact ENNReal.mul_ne_top (by finiteness) ha

/-- **Item 22.14** (tex B **Thm 2**, closure under subtraction). -/
theorem weightedCoeffSq_sub_ne_top {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {a b : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (hb : AEStronglyMeasurable b (coeffMeasure d n)) (hat : weightedCoeffSq W a ≠ ⊤)
    (hbt : weightedCoeffSq W b ≠ ⊤) : weightedCoeffSq W (a - b) ≠ ⊤ := by
  rw [sub_eq_add_neg]
  refine weightedCoeffSq_add_ne_top hW ha hb.neg hat ?_
  rwa [weightedCoeffSq_neg]

/-! ## Items 22.17–22.26 — the `f`-side functional  [tex A **Def 4.3**] -/

/-- **Item 22.17.  The weighted Fourier square functional** (tex A **Def 4.3**, mixed):

`S_w(f) := 𝓜(w · f̂)`.

Well defined on `Lp` classes by `weightedCoeffSq_congr_ae`.  Constant-free (module docstring). -/
noncomputable def weightedFourierSq (W : MixedWeight d n) (f : CylinderL2 d n) : ℝ≥0∞ :=
  weightedCoeffSq W ((Fcyl d n f : CoeffL2 d n) : CoeffIndex d n → ℂ)

/-- **Item 22.18.** -/
@[simp]
theorem weightedFourierSq_zero (W : MixedWeight d n) :
    weightedFourierSq W (0 : CylinderL2 d n) = 0 := by
  rw [weightedFourierSq, map_zero,
    weightedCoeffSq_congr_ae W (Lp.coeFn_zero ℂ 2 (coeffMeasure d n))]
  exact weightedCoeffSq_zero W

/-- **Item 22.19** (tex A **Lemma 4.5**).  Hypothesis-free, where the source restricts to
`f ∈ H_w`. -/
theorem weightedFourierSq_smul (W : MixedWeight d n) (c : ℂ) (f : CylinderL2 d n) :
    weightedFourierSq W (c • f) = ‖c‖ₑ ^ 2 * weightedFourierSq W f := by
  rw [weightedFourierSq, map_smul,
    weightedCoeffSq_congr_ae W (Lp.coeFn_smul c (Fcyl d n f)), weightedCoeffSq_smul,
    weightedFourierSq]

/-- **Item 22.20.** -/
theorem weightedFourierSq_neg (W : MixedWeight d n) (f : CylinderL2 d n) :
    weightedFourierSq W (-f) = weightedFourierSq W f := by
  rw [weightedFourierSq, map_neg, weightedCoeffSq_congr_ae W (Lp.coeFn_neg (Fcyl d n f)),
    weightedCoeffSq_neg, weightedFourierSq]

/-- **Item 22.21.**  The crude closure estimate on the `f`-side.  Only `hW` is needed here: the
coefficient fields are `Lp` representatives, hence automatically a.e.-strongly-measurable. -/
theorem weightedFourierSq_add_le {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (f g : CylinderL2 d n) :
    weightedFourierSq W (f + g) ≤ 4 * (weightedFourierSq W f + weightedFourierSq W g) := by
  rw [weightedFourierSq, map_add,
    weightedCoeffSq_congr_ae W (Lp.coeFn_add (Fcyl d n f) (Fcyl d n g))]
  exact weightedCoeffSq_add_le hW (Lp.aestronglyMeasurable (Fcyl d n f))
    (Lp.aestronglyMeasurable (Fcyl d n g))

/-- **Item 22.22** (tex A **Lemma 4.6**'s closure clause; tex B **Thm 2**).  This is
`add_mem'` for `weightedSubspace`. -/
theorem weightedFourierSq_add_ne_top {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    {f g : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤)
    (hg : weightedFourierSq W g ≠ ⊤) : weightedFourierSq W (f + g) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (weightedFourierSq_add_le hW f g)

/-- The `f`-side of item 22.13 — `smul_mem'` for `weightedSubspace`.  Hypothesis-free. -/
theorem weightedFourierSq_smul_ne_top {W : MixedWeight d n} {f : CylinderL2 d n} (c : ℂ)
    (hf : weightedFourierSq W f ≠ ⊤) : weightedFourierSq W (c • f) ≠ ⊤ := by
  rw [weightedFourierSq_smul]
  exact ENNReal.mul_ne_top (by finiteness) hf

/-- **Item 22.23.  The normalization anchor of the whole weighted layer**:

`S_1(f) = ‖f‖²_{L²}`,  with constant **1**.

This is the mass-1 form of tex A Lemma 5.8's Parseval step.  It is true *precisely* because
`weightedCoeffSq` carries no `(2π)^d`, and it is the identity `H⁰ = L²` with equal norms is built
from — treat it as the regression test for the constant-free convention. -/
theorem weightedFourierSq_one (f : CylinderL2 d n) :
    weightedFourierSq (1 : MixedWeight d n) f = ‖f‖ₑ ^ 2 := by
  have hmeas : AEMeasurable
      (fun p : CoeffIndex d n => ‖(Fcyl d n f : CoeffIndex d n → ℂ) p‖ₑ ^ 2)
      (coeffMeasure d n) := (Lp.aestronglyMeasurable (Fcyl d n f)).enorm.pow_const 2
  have hen : ‖Fcyl d n f‖ₑ = ‖f‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_Fcyl]
  rw [weightedFourierSq, weightedCoeffSq_one,
    ← lintegral_coeffMeasure_eq_tsum_lintegral hmeas,
    ← eLpNorm_two_sq _ _ (Lp.aestronglyMeasurable (Fcyl d n f)), ← Lp.enorm_def, hen]

/-- **Item 22.24** (tex A **Def 4.2**, the content of "`L²`-dominating"):

`‖f‖²_{L²} ≤ S_w(f)`  whenever  `1 ≤ w`,

i.e. `H_w ⊆ L²` with `‖f‖_{L²} ≤ ‖f‖_{H_w}`.  Constant `1`, no `(2π)`. -/
theorem enorm_sq_le_weightedFourierSq {W : MixedWeight d n} (hW1 : ∀ k η, 1 ≤ W k η)
    (f : CylinderL2 d n) : ‖f‖ₑ ^ 2 ≤ weightedFourierSq W f := by
  rw [← weightedFourierSq_one f]
  exact weightedCoeffSq_mono_weight (fun k η => hW1 k η) _

/-- **Item 22.25** (tex B **Thm 2**'s domination clause, `f`-side). -/
theorem weightedFourierSq_le_of_le_mul {W₁ W₂ : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k η, W₁ k η ≤ C * W₂ k η) (f : CylinderL2 d n) :
    weightedFourierSq W₁ f ≤ ENNReal.ofReal C ^ 2 * weightedFourierSq W₂ f :=
  weightedCoeffSq_le_of_le_mul hC h _

/-- **Item 22.26.**  Monotonicity in the weight, `f`-side — the direct input to tex A
Lemmas 6.8/6.9's functional clauses. -/
theorem weightedFourierSq_mono_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η ≤ W₂ k η)
    (f : CylinderL2 d n) : weightedFourierSq W₁ f ≤ weightedFourierSq W₂ f :=
  weightedCoeffSq_mono_weight h _

/-! ## Addition for Phase-3 slice 2 — the source-shape display of tex B Def 7

Phase-3 slice 2 item P3.2.8.  `TestProject/PDE/HarmonicAnalysis/MixedFrequencyWeights.lean`'s
`weightedMixedCoeffSquare` **is** `weightedCoeffSq` (item 22.3), and this lemma is what makes that
reuse claim checkable rather than asserted: it puts the whole integrand under a **single**
`ENNReal.ofReal`, which is the source's own spelling.  No new definition and no new import. -/

/-- **Phase-3 slice 2, item 8.  The source-shape display of the weighted mixed coefficient square**
(source `weightedMixedCoeffSquare`, tex B **Def 7**):

`𝓜(Wa) = ∑ₖ ∫⁻ η, ENNReal.ofReal (W(k, η)² |a(k, η)|²)`,

i.e. the square is taken *inside* the `ENNReal.ofReal`, where item 22.3 takes it outside
(`ENNReal.ofReal (W k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2`).

**The hypothesis `0 ≤ W` is exactly the gap between the two spellings and cannot be dropped.**  For
`W k η < 0` the source's integrand counts `W² > 0` while item 22.3's counts `0`; the two functionals
agree precisely on nonnegative weights.  This is also why the source's own monotonicity lemma needs
`0 ≤ W₁` where `weightedCoeffSq_mono_weight` (22.10) needs nothing.  Every concrete weight in this
development is positive (`sobolevGevreyWeight_pos`, item 19.2), so the hypothesis is free at every
use site.

**No measurability hypothesis**: the argument is a pointwise congruence under `∑'`/`∫⁻`, not an
integral comparison, so disclosed weakening (h) is not incurred here.

The exponents are natural (`npow`) on both sides. -/
theorem weightedCoeffSq_eq_tsum_lintegral_ofReal {W : MixedWeight d n} (hWnn : ∀ k η, 0 ≤ W k η)
    (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W a
      = ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (W k η ^ 2 * ‖a (k, η)‖ ^ 2) := by
  rw [weightedCoeffSq]
  refine tsum_congr fun k => lintegral_congr fun η => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (hWnn k η), ← ENNReal.ofReal_mul (sq_nonneg _)]

/-! ## Additions for Phase-3 slice 5, group A — the a.e. monotonicity pair, weight scaling, and
the bounded-weight bound

Phase-3 slice 5 items A1–A6, re-homing the genuinely new content of
`TestProject/PDE/HarmonicAnalysis/GevreyWeightedCarrier.lean` (milestones MR1 (iii), MR2, MR5,
MR10).  The other 27 declarations of that source file are either already covered by items 22.6/
22.7/22.10 and the slice-3 Sobolev–Gevrey weight lemmas, or have no consumer; per decision
**P3.5-F2-A** no `gevreyWeightA`/`gevreyWeightB`/`gevreyWeightSharp` alias `def` is emitted
anywhere, honouring `Weighted/Sobolev.lean`'s recorded no-alias policy.

Every hypothesis below is stated in the **per-`k`, `volume`-a.e.-in-`η`** form.  That is the
weakest available shape: a `coeffMeasure d n`-a.e. hypothesis discharges it through
`ae_slice_of_ae_coeffMeasure` (`Plancherel/Slice.lean`), so the per-`k` statement is the stronger
theorem.  No measurability hypothesis is needed anywhere in this block: every proof is a
`lintegral_mono_ae` or a pointwise congruence, never an integral comparison that would incur
disclosed weakening (h).

**Disclosed weakening (P3.5-F3-A), items A3–A6: the added hypothesis `0 ≤ C`.**  This file's
convention applies `ENNReal.ofReal` to the weight and *then* squares
(`ENNReal.ofReal (W k η) ^ 2`), where the source squares first
(`ENNReal.ofReal (W k η ^ 2 * ‖a‖ ^ 2)`, the shape of
`weightedCoeffSq_eq_tsum_lintegral_ofReal` above).  The source's scaling lemma explicitly claims
no sign hypothesis on `C` is needed — true of *its* convention, false of this one: at `C = -1`,
`W ≡ -1` and `a ≠ 0` the scaled weight `C · W ≡ 1` gives a positive left-hand side while
`ENNReal.ofReal (-1) = 0` zeroes the right-hand side.  `0 ≤ C` is therefore genuinely required
here and is discharged at every use site.  Items A1/A2 go the other way and are **stronger** than
their source counterparts, dropping the source's nonnegativity hypotheses entirely. -/

/-- **Phase-3 slice 5, item A1** (source `weightedMixedCoeffSquare_mono_field`, **MR1 (iii)**).
**Field-side** monotonicity of the weighted mixed coefficient square, a.e. in the velocity
frequency:

`(∀ k, |a(k, ·)| ≤ |b(k, ·)| a.e.)  ⟹  𝓜(Wa) ≤ 𝓜(Wb)`.

The **first** field-side monotonicity anywhere in the weighted layer — items 22.9/22.10/22.25/22.26
are all weight-side, and 22.7 scales rather than compares.  Hypothesis-free in the weight: `W` may
take any real values, since both sides run it through the same `ENNReal.ofReal`. -/
theorem weightedCoeffSq_mono_field (W : MixedWeight d n) {a b : CoeffIndex d n → ℂ}
    (h : ∀ k, ∀ᵐ η : EuclideanSpace ℝ (Fin n), ‖a (k, η)‖ ≤ ‖b (k, η)‖) :
    weightedCoeffSq W a ≤ weightedCoeffSq W b := by
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono_ae ?_
  filter_upwards [h k] with η hη
  gcongr
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hη

/-- **Phase-3 slice 5, item A2** (source `weightedMixedCoeffSquare_mono_ae`, **MR2**).  The
**a.e. counterpart of item 22.10**: monotonicity in the weight under a per-`k`, a.e.-in-`η`
domination hypothesis.

**Stronger than the source**, in the same way item 22.10 is: the source additionally assumes
`0 ≤ W` a.e. and squares by hand, whereas this file's `ENNReal.ofReal`-first convention makes the
integrand monotone in `W` on *all* of `ℝ` (negative weights are sent to `0`).  No nonnegativity,
no measurability. -/
theorem weightedCoeffSq_mono_weight_ae {W V : MixedWeight d n}
    (h : ∀ k, ∀ᵐ η : EuclideanSpace ℝ (Fin n), W k η ≤ V k η) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W a ≤ weightedCoeffSq V a := by
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono_ae ?_
  filter_upwards [h k] with η hη
  gcongr

/-- **Phase-3 slice 5, item A3** (source `weightedMixedCoeffSquare_weight_smul`, **MR10**).
**Weight** scaling, degree `2`:

`𝓜((C·W)a) = (ofReal C)² · 𝓜(Wa)`   for `0 ≤ C`.

Distinct from item 22.7 (`weightedCoeffSq_smul`), which scales the **field** `a` by a complex
scalar; this one scales the **weight** by a real one.

**Disclosed weakening (P3.5-F3-A): `hC : 0 ≤ C` is added**, because this file applies
`ENNReal.ofReal` to the weight before squaring where the source squares first, and for `C < 0`
with a sign-indefinite weight the two conventions genuinely disagree (module block docstring
above).  Every concrete use site supplies a nonnegative constant. -/
theorem weightedCoeffSq_weight_smul {C : ℝ} (hC : 0 ≤ C) (W : MixedWeight d n)
    (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq (fun k η => C * W k η) a = ENNReal.ofReal C ^ 2 * weightedCoeffSq W a := by
  rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun η => ?_
  rw [ENNReal.ofReal_mul hC, mul_pow]
  ring

/-- **Phase-3 slice 5, item A4** (source `weightedMixedCoeffSquare_const`, **MR10 / LQ5**).  The
constant-weight case of item A3:

`𝓜(C·a) = (ofReal C)² · 𝓜(a)`   for `0 ≤ C`,

where the right-hand `𝓜` is the unweighted functional `weightedCoeffSq 1` (item 22.5's tex B
Def 4).  Inherits A3's disclosed `0 ≤ C`. -/
theorem weightedCoeffSq_const_weight {C : ℝ} (hC : 0 ≤ C) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq (fun _ _ => C) a
      = ENNReal.ofReal C ^ 2 * weightedCoeffSq (1 : MixedWeight d n) a := by
  simpa using weightedCoeffSq_weight_smul hC (1 : MixedWeight d n) a

/-- **Phase-3 slice 5, item A5** (source `weightedMixedCoeffSquare_boundedWeight_le`, **MR5**).
**The bounded-weight bound**: a weight dominated a.e. by a constant is dominated in the
functional,

`(∀ k, W(k, ·) ≤ C a.e.)  ⟹  𝓜(Wa) ≤ (ofReal C)² · 𝓜(a)`.

**Stronger than the source in two respects, weaker in one.**  Stronger: the source's a.e.
nonnegativity `0 ≤ W` is dropped (item A2 needs none), and the bound is stated against the
unweighted functional `𝓜(a)` itself rather than a pre-supplied Plancherel datum, so the source's
`hbase`/`c_mix`/`nrm_sq` scaffolding disappears and its literal statement becomes a three-line
corollary.  Weaker: inherits A3's `0 ≤ C`. -/
theorem weightedCoeffSq_le_of_le_const {W : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    (hWle : ∀ k, ∀ᵐ η : EuclideanSpace ℝ (Fin n), W k η ≤ C) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq W a ≤ ENNReal.ofReal C ^ 2 * weightedCoeffSq (1 : MixedWeight d n) a :=
  (weightedCoeffSq_mono_weight_ae (V := fun _ _ => C) hWle a).trans_eq
    (weightedCoeffSq_const_weight hC a)

/-- **Phase-3 slice 5, item A6** (source `weightedMixedCoeffSquare_boundedWeight_lt_top`,
**MR5, finiteness**).  Finiteness transfers along the bounded-weight bound: if the *unweighted*
functional is finite and the weight is a.e. bounded by `C ≥ 0`, the weighted one is finite too.

Stated with `≠ ⊤` rather than the source's `< ⊤` (repo convention, cf. items 22.12–22.14;
`lt_top_iff_ne_top` bridges), and taking the finiteness of `𝓜(a)` as the hypothesis where the
source supplies the stronger Plancherel equation.  Nothing is narrowed beyond A3's `0 ≤ C`. -/
theorem weightedCoeffSq_ne_top_of_le_const {W : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    (hWle : ∀ k, ∀ᵐ η : EuclideanSpace ℝ (Fin n), W k η ≤ C) {a : CoeffIndex d n → ℂ}
    (ha : weightedCoeffSq (1 : MixedWeight d n) a ≠ ⊤) : weightedCoeffSq W a ≠ ⊤ := by
  have hfin : ENNReal.ofReal C ^ 2 * weightedCoeffSq (1 : MixedWeight d n) a ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) ha
  exact ne_top_of_le_ne_top hfin (weightedCoeffSq_le_of_le_const hC hWle a)

end CylinderFourier
