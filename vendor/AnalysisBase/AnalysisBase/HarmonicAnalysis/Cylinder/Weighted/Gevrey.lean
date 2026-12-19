import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.Sobolev

/-!
# Mixed Gevrey spaces on the cylinder

Blueprint item 23C — tex A **Def 6.4** (`S_{𝒢^{s,λ,σ}}`), **Def 6.5** (`𝒢^{s,λ,σ}` and its norm),
**Prop 6.6** (the norm axioms), **Lemma 6.7** (zero radius: `𝒢^{s,0,σ} = H^σ`, with equal norms),
**Lemma 6.8** (monotonicity in the radius `λ`), **Lemma 6.9** (monotonicity in the Sobolev
correction `σ`), and tex A §7's Gevrey half: **Def 7.3** and **Lemma 7.4**.  On the tex B side:
**Def 7** and **Thm 1(c)**, transported from the pointwise weight to the functional and the space.

## Three `partial` fidelity rows close here

The items-18–21 audit recorded `sobolevGevreyWeight_mono_sigma` (19.5),
`sobolevGevreyWeight_mono_lam` (19.6) and `sobolevGevreyWeight_lam_zero` (19.9) as `partial`
against tex A Lemmas 6.9, 6.8 and 6.7, because only the *pointwise weight* clause existed.  The
missing clauses are supplied here:

* tex A **Lemma 6.7** = 19.9 (weight) + `gevreyFourierSq_lam_zero` (functional) +
  `gevreySubspace_lam_zero` (spaces) + `gevreyNorm_lam_zero` (equal norms);
* tex A **Lemma 6.8** = 19.6 (weight) + `gevreyFourierSq_mono_lam` +
  `gevreySubspace_mono_lam` + `gevreyNorm_mono_lam`;
* tex A **Lemma 6.9** = 19.5 (weight) + `gevreyFourierSq_mono_sigma` +
  `gevreySubspace_mono_sigma` + `gevreyNorm_mono_sigma`.

Note the **direction** of the inclusions: a larger radius or a larger Sobolev correction gives a
*smaller* space and a *larger* norm.

## Parameter order and naming

`(σ, lam, s)` throughout, matching `sobolevGevreyWeight` (item 19.1) and tex B's `W_{σ,λ,s}`; tex A
writes the same object as `G^{s,λ,σ}`, so the argument order is **reordered** relative to tex A.
`lam` spells the source's Gevrey radius `λ`, which cannot be a Lean identifier.

## Totality versus the source's parameter ranges

All definitions and all four norm axioms hold for **all real** `(σ, lam, s)`, where tex A Def 6.1
restricts to `0 < s ≤ 1`, `λ, σ ≥ 0`.  Those ranges are genuinely needed exactly once, in
`norm_le_gevreyNorm` (`𝒢^{s,λ,σ} ⊆ L²`, which needs `0 ≤ σ` and `0 ≤ lam`).  tex A Def 6.1 itself
emits no declaration: it is a parameter-range convention, not a construction.

## Normalization

Constant-free; `gevreyFourierSq_zero_params` / `gevreyNorm_zero_params` (`W_{0,0,s} = 1`) is the
second tripwire for the convention, after `sobolevNorm_zero_eq_norm`.  No `Real.pi`, no `n = d`.

## Main declarations

* `gevreyFourierSq` (23.53), `gevreySubspace` (23.54), `gevreyNorm` (23.55),
  `mem_gevreySubspace_iff` (23.56).
* `gevreyNorm_smul` (23.57), `gevreyNorm_add_le` (23.58), `gevreyNorm_eq_zero_iff` (23.59) —
  with `weightedNorm_nonneg`, these are tex A **Prop 6.6**.
* `gevreyFourierSq_lam_zero` (23.60), `gevreySubspace_lam_zero` (23.61), `gevreyNorm_lam_zero`
  (23.62) — tex A **Lemma 6.7**.
* `gevreyFourierSq_mono_lam` (23.63), `gevreySubspace_mono_lam` (23.64), `gevreyNorm_mono_lam`
  (23.65) — tex A **Lemma 6.8**.
* `gevreyFourierSq_mono_sigma` (23.66), `gevreySubspace_mono_sigma` (23.67),
  `gevreyNorm_mono_sigma` (23.68) — tex A **Lemma 6.9**.
* `gevreyFourierSq_mono`, `gevreySubspace_mono`, `gevreyNorm_mono` (23.69) — tex B **Thm 1(c)**,
  transported.
* `gevreyFourierSq_zero_params`, `gevreyNorm_zero_params` (23.70), `norm_le_gevreyNorm` (23.71).
* `gevreySymbol` (23.72, tex A **Def 7.3**), `norm_eq_gevreyNorm_of_realizes` (23.73),
  `exists_realizes_gevreySymbol` (23.74) — tex A **Lemma 7.4** —
  `gevreyNorm_sq_eq_tsum_integral` (23.75) and its tex B Def 7 display variant.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-! ## Items 23.53–23.56 — the Gevrey functional, space and norm  [tex A **Defs 6.4/6.5**] -/

/-- **Item 23.53.  The Gevrey square functional** (tex A **Def 6.4**, `S_{𝒢^{s,λ,σ}}`; tex B
**Def 7**'s `‖a‖²_{ℓ²_k L²_η(W_{σ,λ,s})}`), mixed and constant-free.

Zero adapter glue: `sobolevGevreyWeight σ lam s` already **is** a `MixedWeight d n`, by gate
`D2-a`. -/
noncomputable def gevreyFourierSq (σ lam s : ℝ) (f : CylinderL2 d n) : ℝ≥0∞ :=
  weightedFourierSq (sobolevGevreyWeight σ lam s) f

/-- **Item 23.54.  The mixed Gevrey space** (tex A **Def 6.5**, `𝒢^{s,λ,σ}(T^d)`), as a
`Submodule ℂ (CylinderL2 d n)`.  The generic layer's measurability argument is discharged by
`measurable_sobolevGevreyWeight` (item 23.28). -/
noncomputable def gevreySubspace (σ lam s : ℝ) : Submodule ℂ (CylinderL2 d n) :=
  weightedSubspace (sobolevGevreyWeight σ lam s) (measurable_sobolevGevreyWeight σ lam s)

/-- **Item 23.55.  The Gevrey norm** (tex A **Def 6.5**, norm clause).  Total, hence junk-valued
off `gevreySubspace σ lam s` — disclosed weakening (i); see `weightedNorm`. -/
noncomputable def gevreyNorm (σ lam s : ℝ) (f : CylinderL2 d n) : ℝ :=
  weightedNorm (sobolevGevreyWeight σ lam s) f

/-- **Item 23.56.** -/
theorem mem_gevreySubspace_iff {σ lam s : ℝ} {f : CylinderL2 d n} :
    f ∈ gevreySubspace σ lam s ↔ gevreyFourierSq σ lam s f ≠ ⊤ := Iff.rfl

/-! ## Items 23.57–23.59 — the norm axioms  [tex A **Prop 6.6**] -/

/-- **Item 23.57** (tex A **Prop 6.6**, homogeneity).  Hypothesis-free, all real parameters. -/
theorem gevreyNorm_smul (σ lam s : ℝ) (c : ℂ) (f : CylinderL2 d n) :
    gevreyNorm σ lam s (c • f) = ‖c‖ * gevreyNorm σ lam s f :=
  weightedNorm_smul (sobolevGevreyWeight σ lam s) c f

/-- **Item 23.58** (tex A **Prop 6.6**, triangle inequality).  Sharp; the generic measurability
hypothesis is discharged, so disclosed weakening (h) appears on no Gevrey-level statement. -/
theorem gevreyNorm_add_le (σ lam s : ℝ) {f g : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam s) (hg : g ∈ gevreySubspace σ lam s) :
    gevreyNorm σ lam s (f + g) ≤ gevreyNorm σ lam s f + gevreyNorm σ lam s g :=
  weightedNorm_add_le (measurable_sobolevGevreyWeight σ lam s)
    (sobolevGevreyWeight_nonneg σ lam s) hf hg

/-- **Item 23.59** (tex A **Prop 6.6**, definiteness).  Positivity of the weight holds for all real
parameters (item 19.2), so no parameter-range hypothesis is needed. -/
theorem gevreyNorm_eq_zero_iff (σ lam s : ℝ) {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam s) : gevreyNorm σ lam s f = 0 ↔ f = 0 :=
  weightedNorm_eq_zero_iff (measurable_sobolevGevreyWeight σ lam s)
    (sobolevGevreyWeight_pos σ lam s) hf

/-! ## Items 23.60–23.62 — zero radius collapses to Sobolev  [tex A **Lemma 6.7**] -/

/-- **Item 23.60** (tex A **Lemma 6.7**, functional clause).  One of the three clauses the
items-18–21 audit deferred to item 23. -/
theorem gevreyFourierSq_lam_zero (σ s : ℝ) (f : CylinderL2 d n) :
    gevreyFourierSq σ 0 s f = sobolevFourierSq σ f := by
  rw [gevreyFourierSq, sobolevFourierSq, sobolevWeight_eq_sobolevGevreyWeight_lam_zero σ s]

/-- **Item 23.61** (tex A **Lemma 6.7**, set clause): `𝒢^{s,0,σ} = H^σ`. -/
theorem gevreySubspace_lam_zero (σ s : ℝ) :
    (gevreySubspace σ 0 s : Submodule ℂ (CylinderL2 d n)) = sobolevSubspace σ :=
  weightedSubspace_congr_weight (fun k η => sobolevGevreyWeight_lam_zero σ s k η) _ _

/-- **Item 23.62** (tex A **Lemma 6.7**, norm clause, "with equal norms"). -/
theorem gevreyNorm_lam_zero (σ s : ℝ) (f : CylinderL2 d n) :
    gevreyNorm σ 0 s f = sobolevNorm σ f := by
  rw [gevreyNorm, sobolevNorm, sobolevWeight_eq_sobolevGevreyWeight_lam_zero σ s]

/-! ## Items 23.63–23.65 — monotonicity in the Gevrey radius  [tex A **Lemma 6.8**] -/

/-- **Item 23.63** (tex A **Lemma 6.8**, functional clause).  The source's `0 ≤ λ₁` is dropped as
unnecessary (item 19.6). -/
theorem gevreyFourierSq_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (σ s : ℝ)
    (f : CylinderL2 d n) : gevreyFourierSq σ lam₁ s f ≤ gevreyFourierSq σ lam₂ s f :=
  weightedFourierSq_mono_weight (fun k η => sobolevGevreyWeight_mono_lam h σ s k η) f

/-- **Item 23.64** (tex A **Lemma 6.8**, inclusion clause): **larger radius, smaller space**. -/
theorem gevreySubspace_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (σ s : ℝ) :
    (gevreySubspace σ lam₂ s : Submodule ℂ (CylinderL2 d n)) ≤ gevreySubspace σ lam₁ s := by
  intro f hf
  exact ne_top_of_le_ne_top hf (gevreyFourierSq_mono_lam h σ s f)

/-- **Item 23.65** (tex A **Lemma 6.8**, norm clause). -/
theorem gevreyNorm_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (σ s : ℝ) {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam₂ s) : gevreyNorm σ lam₁ s f ≤ gevreyNorm σ lam₂ s f :=
  weightedNorm_mono_weight (fun k η => sobolevGevreyWeight_mono_lam h σ s k η) hf

/-! ## Items 23.66–23.68 — monotonicity in the Sobolev correction  [tex A **Lemma 6.9**] -/

/-- **Item 23.66** (tex A **Lemma 6.9**, functional clause).  The source's `0 ≤ σ₁` is dropped as
unnecessary (item 19.5). -/
theorem gevreyFourierSq_mono_sigma {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) (lam s : ℝ) (f : CylinderL2 d n) :
    gevreyFourierSq σ₁ lam s f ≤ gevreyFourierSq σ₂ lam s f :=
  weightedFourierSq_mono_weight (fun k η => sobolevGevreyWeight_mono_sigma h lam s k η) f

/-- **Item 23.67** (tex A **Lemma 6.9**, inclusion clause). -/
theorem gevreySubspace_mono_sigma {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) (lam s : ℝ) :
    (gevreySubspace σ₂ lam s : Submodule ℂ (CylinderL2 d n)) ≤ gevreySubspace σ₁ lam s := by
  intro f hf
  exact ne_top_of_le_ne_top hf (gevreyFourierSq_mono_sigma h lam s f)

/-- **Item 23.68** (tex A **Lemma 6.9**, norm clause). -/
theorem gevreyNorm_mono_sigma {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) (lam s : ℝ) {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ₂ lam s) : gevreyNorm σ₁ lam s f ≤ gevreyNorm σ₂ lam s f :=
  weightedNorm_mono_weight (fun k η => sobolevGevreyWeight_mono_sigma h lam s k η) hf

/-! ## Item 23.69 — the joint monotonicity  [tex B **Thm 1(c)**, transported] -/

/-- **Item 23.69** (tex B **Thm 1(c)**, functional clause).  Both source hypotheses `0 ≤ σ₁`,
`0 ≤ λ₁` dropped, as in item 19.7. -/
theorem gevreyFourierSq_mono {σ₁ σ₂ lam₁ lam₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hlam : lam₁ ≤ lam₂) (s : ℝ)
    (f : CylinderL2 d n) : gevreyFourierSq σ₁ lam₁ s f ≤ gevreyFourierSq σ₂ lam₂ s f :=
  le_trans (gevreyFourierSq_mono_lam hlam σ₁ s f) (gevreyFourierSq_mono_sigma hσ lam₂ s f)

/-- **Item 23.69** (tex B **Thm 1(c)**, inclusion clause). -/
theorem gevreySubspace_mono {σ₁ σ₂ lam₁ lam₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hlam : lam₁ ≤ lam₂) (s : ℝ) :
    (gevreySubspace σ₂ lam₂ s : Submodule ℂ (CylinderL2 d n)) ≤ gevreySubspace σ₁ lam₁ s := by
  intro f hf
  exact ne_top_of_le_ne_top hf (gevreyFourierSq_mono hσ hlam s f)

/-- **Item 23.69** (tex B **Thm 1(c)**, norm clause). -/
theorem gevreyNorm_mono {σ₁ σ₂ lam₁ lam₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hlam : lam₁ ≤ lam₂) (s : ℝ)
    {f : CylinderL2 d n} (hf : f ∈ gevreySubspace σ₂ lam₂ s) :
    gevreyNorm σ₁ lam₁ s f ≤ gevreyNorm σ₂ lam₂ s f :=
  weightedNorm_mono_weight (fun k η => sobolevGevreyWeight_mono hσ hlam s k η) hf

/-! ## Items 23.70–23.71 — the unweighted case, and `𝒢 ⊆ L²` -/

/-- **Item 23.70** (tex B **Def 6**'s unweighted case `W_{0,0,s} = 1`):

`S_{𝒢^{s,0,0}}(f) = ‖f‖²_{L²}`,  constant **1**.

The second normalization tripwire of the slice. -/
theorem gevreyFourierSq_zero_params (s : ℝ) (f : CylinderL2 d n) :
    gevreyFourierSq 0 0 s f = ‖f‖ₑ ^ 2 := by
  rw [gevreyFourierSq,
    weightedFourierSq_congr_weight (W₂ := (1 : MixedWeight d n)) (fun k η => by simp),
    weightedFourierSq_one]

/-- **Item 23.70** (norm clause): `‖f‖_{𝒢^{s,0,0}} = ‖f‖_{L²}`, with no `(2π)^{d/2}`. -/
theorem gevreyNorm_zero_params (s : ℝ) (f : CylinderL2 d n) : gevreyNorm 0 0 s f = ‖f‖ := by
  have h : weightedFourierSq (sobolevGevreyWeight (0 : ℝ) 0 s) f = ‖f‖ₑ ^ 2 :=
    gevreyFourierSq_zero_params s f
  rw [gevreyNorm, weightedNorm, h, ENNReal.toReal_pow, ← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg f), Real.sqrt_sq (norm_nonneg f)]

/-- **Item 23.71** (tex A **Lemma 6.3**'s consequence, `𝒢^{s,λ,σ} ⊆ L²`):

`‖f‖_{L²} ≤ ‖f‖_{𝒢^{s,λ,σ}}`  for `0 ≤ σ`, `0 ≤ λ`,  constant `1`.

This is the one place in the Gevrey layer where the source's parameter ranges are genuinely
needed. -/
theorem norm_le_gevreyNorm {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    {f : CylinderL2 d n} (hf : f ∈ gevreySubspace σ lam s) : ‖f‖ ≤ gevreyNorm σ lam s f :=
  norm_le_weightedNorm (one_le_sobolevGevreyWeight hσ hlam s) hf

/-! ## Items 23.72–23.75 — the Gevrey multiplier symbol  [tex A **Def 7.3**, **Lemma 7.4**] -/

/-- **Item 23.72.  The Gevrey multiplier symbol** (tex A **Def 7.3**, `A_{s,λ,σ}(D)`): the
coefficient multiplier with symbol `(k, η) ↦ ⟨k, η⟩^σ exp(λ⟨k, η⟩^s)`. -/
noncomputable def gevreySymbol (σ lam s : ℝ) : MixedSymbol d n :=
  weightSymbol (sobolevGevreyWeight σ lam s)

/-- **Item 23.73** (tex A **Lemma 7.4**, norm clause):

`‖A_{s,λ,σ}(D) f‖_{L²} = ‖f‖_{𝒢^{s,λ,σ}}`.

**Stronger than the source**: every realization, no membership hypothesis on `f`. -/
theorem norm_eq_gevreyNorm_of_realizes (σ lam s : ℝ) {f g : CylinderL2 d n}
    (hr : Realizes (gevreySymbol σ lam s) f g) : ‖g‖ = gevreyNorm σ lam s f :=
  norm_eq_weightedNorm_of_realizes (measurable_sobolevGevreyWeight σ lam s)
    (sobolevGevreyWeight_nonneg σ lam s) hr

/-- **Item 23.74** (tex A **Lemma 7.4**, packaged): for `f ∈ 𝒢^{s,λ,σ}` the multiplier
`A_{s,λ,σ}(D) f` is realized in `L²`, with `L²`-norm equal to `‖f‖_{𝒢^{s,λ,σ}}`.  Uniqueness of `g`
is item 21.10. -/
theorem exists_realizes_gevreySymbol {σ lam s : ℝ} {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam s) :
    ∃ g : CylinderL2 d n, Realizes (gevreySymbol σ lam s) f g ∧ ‖g‖ = gevreyNorm σ lam s f :=
  exists_realizes_weightSymbol (measurable_sobolevGevreyWeight σ lam s)
    (sobolevGevreyWeight_nonneg σ lam s) hf

/-- **Item 23.75** (tex A **Def 6.4** / tex B **Def 7**, real display form):

`‖f‖²_{𝒢^{s,λ,σ}} = ∑ₖ ∫ (⟨k, η⟩^σ exp(λ⟨k, η⟩^s))² |f̂(k, η)|² dη`.

`gevreyNorm_sq_eq_tsum_integral_rpow` is tex B Def 7's own second display, with the exponents
distributed. -/
theorem gevreyNorm_sq_eq_tsum_integral (σ lam s : ℝ) {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam s) :
    gevreyNorm σ lam s f ^ 2
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          (mixedBracket k η ^ σ * Real.exp (lam * mixedBracket k η ^ s)) ^ 2
            * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 :=
  weightedNorm_sq_eq_tsum_integral (measurable_sobolevGevreyWeight σ lam s)
    (sobolevGevreyWeight_nonneg σ lam s) hf

/-- **Item 23.75** (variant) — tex B **Def 7**'s second display verbatim:

`‖f‖²_{𝒢^{s,λ,σ}} = ∑ₖ ∫ ⟨k, η⟩^{2σ} exp(2λ⟨k, η⟩^s) |f̂(k, η)|² dη`. -/
theorem gevreyNorm_sq_eq_tsum_integral_rpow (σ lam s : ℝ) {f : CylinderL2 d n}
    (hf : f ∈ gevreySubspace σ lam s) :
    gevreyNorm σ lam s f ^ 2
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          mixedBracket k η ^ (2 * σ) * Real.exp (2 * lam * mixedBracket k η ^ s)
            * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)),
      (mixedBracket k η ^ σ * Real.exp (lam * mixedBracket k η ^ s)) ^ 2
        = mixedBracket k η ^ (2 * σ) * Real.exp (2 * lam * mixedBracket k η ^ s) := by
    intro k η
    have h1 : (mixedBracket k η ^ σ) ^ 2 = mixedBracket k η ^ (2 * σ) := by
      rw [← Real.rpow_natCast (mixedBracket k η ^ σ) 2, ← Real.rpow_mul (mixedBracket_pos k η).le]
      norm_num [mul_comm]
    have h2 : (2 : ℝ) * lam * mixedBracket k η ^ s
        = lam * mixedBracket k η ^ s + lam * mixedBracket k η ^ s := by ring
    rw [mul_pow, h1, sq, ← Real.exp_add, h2]
  rw [gevreyNorm_sq_eq_tsum_integral σ lam s hf]
  simp only [hpt]

/-! ## Addition for Phase-3 slice 2 — Sobolev–Gevrey monotonicity on the coefficient side

Phase-3 slice 2 item P3.2.9 (source `sgWeightedMixedCoeffSquare_mono`).  Placed **here** and not in
`Weighted/CoeffSq.lean`: that module is deliberately weight-agnostic and does not import
`Multiplier/Weight`, so `sobolevGevreyWeight` is not in scope there.  This is the lowest module that
sees both `weightedCoeffSq` (22.3) and `sobolevGevreyWeight` (19.1). -/

/-- **Phase-3 slice 2, item 9.  Sobolev–Gevrey monotonicity of the weighted functional on a bare
coefficient field** (source `sgWeightedMixedCoeffSquare_mono`):

`σ₁ ≤ σ₂`, `λ₁ ≤ λ₂`  ⟹  `𝓜(W_{σ₁,λ₁,s} a) ≤ 𝓜(W_{σ₂,λ₂,s} a)`.

**Stronger than the source**, which routes through its own `sgWeight_nonneg`: item 22.10 needs no
nonnegativity of the weight at all, so no hypothesis beyond `hσ`/`hlam` appears — in particular
none on `s` and none on the signs of `σ₁`, `λ₁`.

**Deliberately wider than `gevreyFourierSq_mono` (item 23.69)** and not a special case of it in
either direction: this is on the **coefficient** side, an arbitrary `a : CoeffIndex d n → ℂ` with no
`L²` membership, whereas 23.69 is welded to `CylinderL2 d n`.  23.69 *is* the specialization of this
statement at `a = Fcyl d n f`; do not "simplify" one into the other. -/
theorem weightedCoeffSq_mono_sobolevGevreyWeight {σ₁ σ₂ lam₁ lam₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hlam : lam₁ ≤ lam₂) (s : ℝ) (a : CoeffIndex d n → ℂ) :
    weightedCoeffSq (sobolevGevreyWeight σ₁ lam₁ s) a
      ≤ weightedCoeffSq (sobolevGevreyWeight σ₂ lam₂ s) a :=
  weightedCoeffSq_mono_weight (fun k η => sobolevGevreyWeight_mono hσ hlam s k η) a

/-! ## Additions for Phase-3 slice 3 — joint measurability of the weight and of its reciprocal

Phase-3 slice 3 items P3.3.10a and P3.3.10b (sources `measurable_mSymbol`,
`measurable_mSymbolInv`), re-homing the joint (M005) half of
`TestProject/PDE/HarmonicAnalysis/GevreySymbolBounds.lean`.  Placed **here** for the same reason as
slice 2's item 9: `Multiplier/Weight.lean` does not see `CoeffIndex`, and `Weighted/CoeffSq.lean`
deliberately does not import `Multiplier/Weight`, so this is the lowest module that sees both
`measurable_weight_uncurry` (22.2) and `sobolevGevreyWeight` (19.1).

The source's index space `LatticeVec d × X n = ℤ^d × ℝ^n` **is** `CoeffIndex d n` after re-typing,
and both sides reduce joint measurability by the *same* Mathlib lemma,
`measurable_from_prod_countable_right` (the source calls it directly; the repo calls it inside
22.2), the first factor being the countable one.  Nothing here transports a measure: the
velocity-frequency leg's Borel structure comes from `EuclideanSpace`'s norm and every statement is
re-proved natively on it, so no `coordToEuclidean` adapter appears.

Both statements are about the **real curried weight** `sobolevGevreyWeight`, uncurried to
`CoeffIndex d n → ℝ`; neither is about `gevreySymbol` (23.72), which is the ℂ-valued multiplier
symbol `MixedSymbol d n`. -/

/-- **Phase-3 slice 3, item 10a** (source `measurable_mSymbol`).  The Sobolev–Gevrey weight is
**jointly** measurable on `CoeffIndex d n = (Fin d → ℤ) × EuclideanSpace ℝ (Fin n)`, for all real
`(σ, lam, s)`.

A one-line composition of `measurable_weight_uncurry` (22.2) with
`measurable_sobolevGevreyWeight` (23.28); named because the source names it and because the joint
form is what the measure theory consumes.

**Stronger than the source**, whose `measurable_mSymbol` is the `σ = 0` case (via
`sobolevGevreyWeight_sigma_zero`). -/
theorem measurable_sobolevGevreyWeight_uncurry (σ lam s : ℝ) :
    Measurable fun p : CoeffIndex d n => sobolevGevreyWeight σ lam s p.1 p.2 :=
  measurable_weight_uncurry (measurable_sobolevGevreyWeight σ lam s)

/-- **Phase-3 slice 3, item 10b** (source `measurable_mSymbolInv`).  The **reciprocal** weight is
jointly measurable on `CoeffIndex d n`.

Same composition, over `measurable_sobolevGevreyWeight_inv` (item 9) — which itself goes through
continuity, the source's own route.  Recall `(W_{σ,λ,s})⁻¹ = W_{-σ,-λ,s}`
(`sobolevGevreyWeight_inv`), so this is also `measurable_sobolevGevreyWeight_uncurry` at negated
parameters; it is stated in `⁻¹` spelling because that is the shape the consumers use.

**Stronger than the source** — general `σ`. -/
theorem measurable_sobolevGevreyWeight_inv_uncurry (σ lam s : ℝ) :
    Measurable fun p : CoeffIndex d n => (sobolevGevreyWeight σ lam s p.1 p.2)⁻¹ :=
  measurable_weight_uncurry (W := fun k η => (sobolevGevreyWeight σ lam s k η)⁻¹)
    fun k => measurable_sobolevGevreyWeight_inv σ lam s k

end CylinderFourier
