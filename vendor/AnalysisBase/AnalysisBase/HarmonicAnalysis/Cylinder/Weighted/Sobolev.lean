import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.Space
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight

/-!
# Mixed Sobolev spaces on the cylinder

Blueprint item 23B — tex A **Def 5.3** (the Sobolev weight `w_r = ⟨k⟩^r`), **Lemma 5.4**
(it is `L²`-dominating), **Def 5.5** (`S_{H^r}`), **Def 5.6** (`H^r` and its norm), **Prop 5.7**
(the norm axioms), **Lemma 5.8** (`H⁰ = L²`, with **equal** norms), and all of tex A §7's Sobolev
half: **Def 7.1** (`⟨D⟩^r`) and **Lemma 7.2**.

Everything here is a near-mechanical instantiation of `Weighted/Space.lean` at the concrete weight
`sobolevWeight r k η = mixedBracket k η ^ r`, whose positivity (item 18.18) and measurability
(item 23.26) **discharge** the generic layer's hypotheses — so disclosed weakening (h) does not
appear on any statement in this file.  The junk-value caveat (i) does: every real-valued statement
below carries a membership hypothesis, except the four that genuinely do not need one
(`sobolevNorm_smul`, `sobolevNorm_zero_eq_norm`, `norm_eq_sobolevNorm_of_realizes`, and the
`sobolevNorm` of `0`).

## Totality in the exponent

`sobolevWeight`, `sobolevFourierSq`, `sobolevSubspace` and `sobolevNorm` are total on **all real**
`r`; the source's `r ≥ 0` is imposed exactly twice, on `one_le_sobolevWeight` (tex A Lemma 5.4) and
`norm_le_sobolevNorm` (`H^r ⊆ L²`).  That is a strengthening, not a weakening.

## Normalization: `H⁰ = L²` with equal norms, and no `(2π)^{d/2}`

`sobolevNorm_zero_eq_norm` (tex A **Lemma 5.8**, norm clause) says `‖f‖_{H⁰} = ‖f‖_{L²}` with
constant **1**.  In the source's box normalization the same statement reads
`S_{H⁰}(f) = ‖f‖²_{L²(Q_d)}`; ours is that statement with the mass-1 `L²` norm on both sides.  It
is *false* if `weightedCoeffSq` ever acquires a `(2π)^d` — this lemma, together with
`sobolevFourierSq_zero`, is the tripwire for the constant-free convention.  No `Real.pi` occurs in
this file.

## Naming

`sobolevSubspace` rather than `sobolevSpace`, so that a later slice can add an opaque *type*
`SobolevL2` (branch F5-B) without a name collision.  Also, no `gevreyWeight` alias is emitted
anywhere: `sobolevGevreyWeight σ lam s` (item 19.1) already *is* a `MixedWeight d n`, thanks to
gate `D2-a`, and `sobolevWeight_eq_sobolevGevreyWeight_lam_zero` is the bridge between the two.

## Main declarations

* `sobolevWeight` (23.29) — tex A **Def 5.3** — with `sobolevWeight_apply` (23.30),
  `sobolevWeight_pos` (23.31), `one_le_sobolevWeight` (23.32, tex A **Lemma 5.4**),
  `measurable_sobolevWeight` (23.33),
  `sobolevWeight_eq_sobolevGevreyWeight_lam_zero` (23.34, tex A **Lemma 6.7**, weight clause).
* `sobolevFourierSq` (23.35, tex A **Def 5.5**), `sobolevSubspace` (23.36, tex A **Def 5.6**),
  `sobolevNorm` (23.37), `mem_sobolevSubspace_iff` (23.38).
* `sobolevNorm_smul` (23.39), `sobolevNorm_add_le` (23.40), `sobolevNorm_eq_zero_iff` (23.41) —
  with `weightedNorm_nonneg`, these four are tex A **Prop 5.7**.
* `sobolevFourierSq_zero` (23.42), `sobolevSubspace_zero` (23.43), `sobolevNorm_zero_eq_norm`
  (23.44) — tex A **Lemma 5.8**.
* `sobolevFourierSq_mono` (23.45), `sobolevSubspace_mono` (23.46), `sobolevNorm_mono` (23.47),
  `norm_le_sobolevNorm` (23.48).
* `sobolevSymbol` (23.49, tex A **Def 7.1**), `norm_eq_sobolevNorm_of_realizes` (23.50),
  `exists_realizes_sobolevSymbol` (23.51) — tex A **Lemma 7.2** —
  `sobolevNorm_sq_eq_tsum_integral` (23.52, tex A **Def 5.5**'s real display form) and its
  `⟨k, η⟩^{2r}` variant.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-! ## Items 23.29–23.34 — the Sobolev weight  [tex A **Def 5.3**, **Lemma 5.4**] -/

/-- **Item 23.29.  The mixed Sobolev weight** (tex A **Def 5.3**, `w_r(k) := ⟨k⟩^r`):

`w_r(k, η) := ⟨k, η⟩^r`  (`Real.rpow`).

Total on all real `r`.  Kept as a separate `def` — even though it equals
`sobolevGevreyWeight r 0 s` for every `s` — because tex A Def 5.3 is a separately labelled source
definition and `sobolevSubspace r` is unreadable otherwise. -/
noncomputable def sobolevWeight (r : ℝ) : MixedWeight d n :=
  fun k η => mixedBracket k η ^ r

/-- **Item 23.30.** -/
@[simp]
theorem sobolevWeight_apply (r : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    sobolevWeight r k η = mixedBracket k η ^ r := rfl

/-- **Item 23.31** (tex A **Def 4.1** for `w_r`).  Positive for **all real** `r`, where the source
states it for `r ≥ 0`. -/
theorem sobolevWeight_pos (r : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    0 < sobolevWeight r k η :=
  mixedBracket_rpow_pos r k η

/-- **Item 23.32** (tex A **Lemma 5.4**).  For `0 ≤ r` the Sobolev weight is `L²`-dominating.
Together with `sobolevWeight_pos` this is the source's "`w_r` is a positive `L²`-dominating Fourier
weight". -/
theorem one_le_sobolevWeight {r : ℝ} (hr : 0 ≤ r) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 1 ≤ sobolevWeight r k η :=
  one_le_mixedBracket_rpow hr k η

/-- **Item 23.33.**  Measurability in the velocity frequency — this is what discharges disclosed
weakening (h) for every Sobolev-level statement. -/
theorem measurable_sobolevWeight (r : ℝ) (k : Fin d → ℤ) :
    Measurable (sobolevWeight r k : EuclideanSpace ℝ (Fin n) → ℝ) :=
  measurable_mixedBracket_rpow r k

/-- **Item 23.34** (tex A **Lemma 6.7**, weight clause).  At zero Gevrey radius the Sobolev–Gevrey
weight *is* the Sobolev weight, for every Gevrey exponent `s`.  The bridge that makes the
zero-radius collapse statements of `Weighted/Gevrey.lean` one-liners. -/
theorem sobolevWeight_eq_sobolevGevreyWeight_lam_zero (σ s : ℝ) :
    (sobolevWeight σ : MixedWeight d n) = sobolevGevreyWeight σ 0 s :=
  funext fun k => funext fun η => (sobolevGevreyWeight_lam_zero σ s k η).symm

/-! ## Items 23.35–23.38 — the Sobolev functional, space and norm  [tex A **Defs 5.5/5.6**] -/

/-- **Item 23.35.  The Sobolev square functional** (tex A **Def 5.5**, `S_{H^r}`), mixed and
constant-free. -/
noncomputable def sobolevFourierSq (r : ℝ) (f : CylinderL2 d n) : ℝ≥0∞ :=
  weightedFourierSq (sobolevWeight r) f

/-- **Item 23.36.  The mixed Sobolev space** (tex A **Def 5.6**, `H^r(T^d)`):

`H^r := {f ∈ L² : S_{H^r}(f) < ∞}`,

as a `Submodule ℂ (CylinderL2 d n)`.  The generic layer's measurability argument is discharged by
`measurable_sobolevWeight`. -/
noncomputable def sobolevSubspace (r : ℝ) : Submodule ℂ (CylinderL2 d n) :=
  weightedSubspace (sobolevWeight r) (measurable_sobolevWeight r)

/-- **Item 23.37.  The Sobolev norm** (tex A **Def 5.6**, norm clause).  Total, hence junk-valued
off `sobolevSubspace r` — disclosed weakening (i); see `weightedNorm`. -/
noncomputable def sobolevNorm (r : ℝ) (f : CylinderL2 d n) : ℝ :=
  weightedNorm (sobolevWeight r) f

/-- **Item 23.38.** -/
theorem mem_sobolevSubspace_iff {r : ℝ} {f : CylinderL2 d n} :
    f ∈ sobolevSubspace r ↔ sobolevFourierSq r f ≠ ⊤ := Iff.rfl

/-! ## Items 23.39–23.41 — the norm axioms  [tex A **Prop 5.7**] -/

/-- **Item 23.39** (tex A **Prop 5.7**, homogeneity).  Hypothesis-free. -/
theorem sobolevNorm_smul (r : ℝ) (c : ℂ) (f : CylinderL2 d n) :
    sobolevNorm r (c • f) = ‖c‖ * sobolevNorm r f :=
  weightedNorm_smul (sobolevWeight r) c f

/-- **Item 23.40** (tex A **Prop 5.7**, triangle inequality).  The **sharp** inequality, and note
that the generic statement's measurability hypothesis is *discharged* here, so disclosed weakening
(h) appears on no Sobolev-level statement. -/
theorem sobolevNorm_add_le (r : ℝ) {f g : CylinderL2 d n} (hf : f ∈ sobolevSubspace r)
    (hg : g ∈ sobolevSubspace r) :
    sobolevNorm r (f + g) ≤ sobolevNorm r f + sobolevNorm r g :=
  weightedNorm_add_le (measurable_sobolevWeight r) (fun k η => (sobolevWeight_pos r k η).le)
    hf hg

/-- **Item 23.41** (tex A **Prop 5.7**, definiteness). -/
theorem sobolevNorm_eq_zero_iff (r : ℝ) {f : CylinderL2 d n} (hf : f ∈ sobolevSubspace r) :
    sobolevNorm r f = 0 ↔ f = 0 :=
  weightedNorm_eq_zero_iff (measurable_sobolevWeight r) (sobolevWeight_pos r) hf

/-! ## Items 23.42–23.44 — `H⁰ = L²` with equal norms  [tex A **Lemma 5.8**] -/

/-- **Item 23.42** (tex A **Lemma 5.8**, functional clause):

`S_{H⁰}(f) = ‖f‖²_{L²}`,  constant **1**.

This lemma is *why* the weighted coefficient square must be constant-free. -/
theorem sobolevFourierSq_zero (f : CylinderL2 d n) : sobolevFourierSq 0 f = ‖f‖ₑ ^ 2 := by
  rw [sobolevFourierSq,
    weightedFourierSq_congr_weight (W₂ := (1 : MixedWeight d n))
      (fun k η => by simp [sobolevWeight]),
    weightedFourierSq_one]

/-- **Item 23.43** (tex A **Lemma 5.8**, set clause, `H⁰ = L²`).  In the strongest available Lean
form: equality of submodules, i.e. **every** `L²` element lies in `H⁰`. -/
theorem sobolevSubspace_zero : (sobolevSubspace 0 : Submodule ℂ (CylinderL2 d n)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => ?_
  have h : weightedFourierSq (sobolevWeight (0 : ℝ)) f = ‖f‖ₑ ^ 2 := sobolevFourierSq_zero f
  rw [sobolevSubspace, mem_weightedSubspace_iff, h]
  finiteness

/-- **Item 23.44** (tex A **Lemma 5.8**, norm clause):

`‖f‖_{H⁰} = ‖f‖_{L²}`,

with **no** `(2π)^{d/2}` — the payoff of the constant-free convention, and the statement a
`(2π)^d`-carrying weighted functional would have falsified.  Unconditional in `f`. -/
theorem sobolevNorm_zero_eq_norm (f : CylinderL2 d n) : sobolevNorm 0 f = ‖f‖ := by
  have h : weightedFourierSq (sobolevWeight (0 : ℝ)) f = ‖f‖ₑ ^ 2 := sobolevFourierSq_zero f
  rw [sobolevNorm, weightedNorm, h, ENNReal.toReal_pow, ← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg f), Real.sqrt_sq (norm_nonneg f)]

/-! ## Items 23.45–23.48 — monotonicity in the exponent, and `H^r ⊆ L²` -/

/-- **Item 23.45.**  Monotone in the Sobolev exponent.  **Helper, no separate source label**: tex A
states monotonicity only for the Gevrey family (Lemma 6.9), of which this is the `λ = 0` case.  The
source's `0 ≤ r₁` is dropped as unnecessary (as in item 18.20). -/
theorem sobolevFourierSq_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (f : CylinderL2 d n) :
    sobolevFourierSq r₁ f ≤ sobolevFourierSq r₂ f :=
  weightedFourierSq_mono_weight (fun k η => mixedBracket_rpow_le_rpow h k η) f

/-- **Item 23.46.**  Larger exponent, smaller space. -/
theorem sobolevSubspace_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    (sobolevSubspace r₂ : Submodule ℂ (CylinderL2 d n)) ≤ sobolevSubspace r₁ := by
  intro f hf
  exact ne_top_of_le_ne_top hf (sobolevFourierSq_mono h f)

/-- **Item 23.47.** -/
theorem sobolevNorm_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {f : CylinderL2 d n}
    (hf : f ∈ sobolevSubspace r₂) : sobolevNorm r₁ f ≤ sobolevNorm r₂ f :=
  weightedNorm_mono_weight (fun k η => mixedBracket_rpow_le_rpow h k η) hf

/-- **Item 23.48** (tex A **Lemma 5.4**'s consequence, `H^r ⊆ L²` for `0 ≤ r`):

`‖f‖_{L²} ≤ ‖f‖_{H^r}`,  constant `1`. -/
theorem norm_le_sobolevNorm {r : ℝ} (hr : 0 ≤ r) {f : CylinderL2 d n}
    (hf : f ∈ sobolevSubspace r) : ‖f‖ ≤ sobolevNorm r f :=
  norm_le_weightedNorm (one_le_sobolevWeight hr) hf

/-! ## Items 23.49–23.52 — the Sobolev multiplier symbol  [tex A **Def 7.1**, **Lemma 7.2**] -/

/-- **Item 23.49.  The Sobolev multiplier symbol** (tex A **Def 7.1**, `⟨D⟩^r`): the coefficient
multiplier with symbol `(k, η) ↦ ⟨k, η⟩^r`, uncurried per item 21.1. -/
noncomputable def sobolevSymbol (r : ℝ) : MixedSymbol d n :=
  weightSymbol (sobolevWeight r)

/-- **Item 23.50** (tex A **Lemma 7.2**, norm clause):

`‖⟨D⟩^r f‖_{L²} = ‖f‖_{H^r}`.

**Stronger than the source**: it holds for *every* realization `g` of `⟨D⟩^r` on `f` and needs no
membership hypothesis on `f`. -/
theorem norm_eq_sobolevNorm_of_realizes (r : ℝ) {f g : CylinderL2 d n}
    (hr : Realizes (sobolevSymbol r) f g) : ‖g‖ = sobolevNorm r f :=
  norm_eq_weightedNorm_of_realizes (measurable_sobolevWeight r)
    (fun k η => (sobolevWeight_pos r k η).le) hr

/-- **Item 23.51** (tex A **Lemma 7.2**, packaged): for `f ∈ H^r` the multiplier `⟨D⟩^r f` is
realized as an element of `L²`, and `‖⟨D⟩^r f‖_{L²} = ‖f‖_{H^r}`.  Uniqueness of `g` is item
21.10. -/
theorem exists_realizes_sobolevSymbol {r : ℝ} {f : CylinderL2 d n}
    (hf : f ∈ sobolevSubspace r) :
    ∃ g : CylinderL2 d n, Realizes (sobolevSymbol r) f g ∧ ‖g‖ = sobolevNorm r f :=
  exists_realizes_weightSymbol (measurable_sobolevWeight r)
    (fun k η => (sobolevWeight_pos r k η).le) hf

/-- **Item 23.52** (tex A **Def 5.5**'s real display form):

`‖f‖²_{H^r} = ∑ₖ ∫ ⟨k, η⟩^{2r} |f̂(k, η)|² dη`,

here in the `(⟨k, η⟩^r)²` shape; `sobolevNorm_sq_eq_tsum_integral_rpow` is the `⟨k, η⟩^{2r}`
variant.  Mixed and constant-free. -/
theorem sobolevNorm_sq_eq_tsum_integral {r : ℝ} {f : CylinderL2 d n}
    (hf : f ∈ sobolevSubspace r) :
    sobolevNorm r f ^ 2
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          (mixedBracket k η ^ r) ^ 2 * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 :=
  weightedNorm_sq_eq_tsum_integral (measurable_sobolevWeight r)
    (fun k η => (sobolevWeight_pos r k η).le) hf

/-- **Item 23.52** (variant).  The same identity with the source's single `rpow` exponent `2r`:

`‖f‖²_{H^r} = ∑ₖ ∫ ⟨k, η⟩^{2r} |f̂(k, η)|² dη`. -/
theorem sobolevNorm_sq_eq_tsum_integral_rpow {r : ℝ} {f : CylinderL2 d n}
    (hf : f ∈ sobolevSubspace r) :
    sobolevNorm r f ^ 2
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          mixedBracket k η ^ (2 * r) * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)),
      (mixedBracket k η ^ r) ^ 2 = mixedBracket k η ^ (2 * r) := by
    intro k η
    rw [← Real.rpow_natCast (mixedBracket k η ^ r) 2, ← Real.rpow_mul (mixedBracket_pos k η).le]
    norm_num [mul_comm]
  rw [sobolevNorm_sq_eq_tsum_integral hf]
  simp only [hpt]

end CylinderFourier
