import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Identities

/-!
# Coefficient-level Fourier multipliers on the cylinder, and their realizations

Blueprint item 21 — tex A §3 (Def 3.1–3.4, Lemma 3.5, Lemma 3.6, Def 3.7, Prop 3.8, Remark 3.9)
and tex B Def 12, in the mixed setting `L²(T^d × R^n)`.

This module is deliberately **symbol-agnostic**: it imports only `Plancherel/Identities` and
*not* `Multiplier/Weight` or `Multiplier/Bracket`.  A multiplier symbol here is an arbitrary
function `MixedSymbol d n = CoeffIndex d n → ℂ`; combining this layer with the Sobolev–Gevrey
weight of items 19–20 is a later slice's job.

## The design: total at the coefficient level, hypothesis-carrying at the function level

This is fork `F2-partial`, which is tex A Remark 3.9's own design intent:

* `formalCoeff m f = m · f̂` (tex A **Def 3.3**) is **total** — every symbol, every `f`, no
  measurability and no summability hypothesis.  It asserts nothing about the existence of a
  function `m(D)f`.
* `Realizes m f g` (tex A **Def 3.4**, tex B **Def 12**) is likewise **total in the symbol**: the
  `Prop` "`ĝ = m · f̂`" needs no hypothesis on `m` at all.
* Only the *function* `m(D)f` (`multiplierApply`, tex A **Def 3.7**) requires a hypothesis, namely
  membership of the formal coefficient field in `L²` — exactly the source's `∑ₖ |m f̂|² < ∞`.

There is deliberately **no total bounded-symbol CLM wrapper** (the locked `F2-partial` decision);
every bound below is per-`f` and hypothesis-carrying, as tex A §3 states it.

## tex A Def 3.2 is already formalized — in Mathlib

Tex A Def 3.2, the coefficient-level multiplier *on a sequence*, `(M_m a)(k) := m(k) a(k)`, is
Mathlib's pointwise `Pi` multiplication `m * a`, with defining equation `Pi.mul_apply`.  **No
declaration is emitted for it here**; this docstring is the record of the correspondence.  (The
distinct statement tex A Def 3.3 — the sequence `m · f̂` attached to a *function* `f` — is
`formalCoeff` below.)  The symbol product `m₂ * m₁` appearing in `realizes_comp` is that same
`Pi` multiplication.

## Why `Realizes` is an a.e. statement (and not anything else)

`Fcyl d n g` is an element of `CoeffL2 d n = Lp ℂ 2 (coeffMeasure d n)`, i.e. an
a.e.-equivalence class, **not** a function `CoeffIndex d n → ℂ`.  So the source's
"`ĝ(k, η) = m(k, η) f̂(k, η)` for all `k, η`" has no literal Lean transcription, and `Realizes`
is stated `coeffMeasure`-a.e.  Two consequences worth stating explicitly:

* it costs nothing on the lattice leg — counting measure has no nonempty null set, so
  `ae_slice_of_realizes` upgrades the a.e. statement to "**for every** `k`, for a.e. `η`";
* the source's literal `∀ k η` hypothesis shape survives as the sufficient condition
  `realizes_of_forall`, so every source-shaped realization is one of ours.

Two shapes were rejected: a slice-wise formulation via `coeffSlice` would force boundedness of
`m` into the *definition* (multiplication by `m (k, ·)` on `L²(dη)` is not defined otherwise),
destroying totality; and a formulation via `positionCoeff` cannot state tex B Def 12 at all,
since `positionCoeff` has already integrated out `η`.

## Disclosed weakenings (human-approved 2026-07-26)

* **(e)** `Realizes` requires `ĝ = m · f̂` only `coeffMeasure`-almost everywhere, where tex A
  Def 3.4 / tex B Def 12 say "for all `k, η`".  Forced by `Lp` being an a.e.-class; exact on the
  lattice leg; the tex-literal shape remains available as `realizes_of_forall`.
* **(f)** `exists_unique_realizes_of_tsum_lintegral_lt_top`, `exists_unique_realizes_of_bound` and
  `boundedMultiplier` carry `AEStronglyMeasurable m (coeffMeasure d n)`, which has no counterpart
  in tex A Lemma 3.6 / Prop 3.8: there the symbol lives on `ℤ^d`, where every function is
  measurable, whereas here the velocity frequency `η` ranges over a continuum.  The *estimates*
  (`norm_le_of_realizes`, `norm_le_of_realizes_of_forall`, `norm_le_ciSup_of_realizes`) need no
  measurability at all.
* **(g)** The `ℓ^∞` bound is stated as an explicit uniform constant `C`, bound **outside** `f`,
  `g` and the frequency in the type; the source's literal supremum form
  `‖m‖_{ℓ^∞} = sup_k |m(k)|` is also provided, as `norm_le_ciSup_of_realizes` under `BddAbove`.

## Normalization: no constant, and no `n = d`

Tex A Prop 3.8's displayed chain
`‖m(D)f‖² = (2π)^d ∑|m f̂|² ≤ ‖m‖_∞² (2π)^d ∑|f̂|² = ‖m‖_∞² ‖f‖²` is **normalization
independent**: the `(2π)^d` cancels between the two Parseval applications.  So no `(2π)`-factor
appears anywhere in this module in either convention, and `Real.pi` must never occur here — an
occurrence would mean something has been mis-normalized.  Likewise `d` and `n` are independent
throughout: no statement carries an `n = d` hypothesis.

The bound `norm_le_of_realizes` is proved by `Lp` domination against `(C : ℂ) • Fcyl d n f`, not
by `plancherel` plus `tsum_le_tsum`; the latter route would need `Summable` side conditions for
both series, which the `Lp` route avoids entirely.

## Main declarations

* `MixedSymbol` (21.1), `formalCoeff` (21.3) — tex A Def 3.1, Def 3.3.
* `Realizes` (21.6) — tex A Def 3.4 / tex B Def 12 — with `realizes_iff` (21.7),
  `realizes_of_forall` (21.8), `ae_slice_of_realizes` (21.9).
* `realize_unique` (21.10) — tex A Lemma 3.5.
* `memLp_formalCoeff_of_tsum_lintegral_lt_top` (21.11),
  `exists_unique_realizes_of_tsum_lintegral_lt_top` (21.12) — tex A Lemma 3.6.
* `multiplierApply` (21.13) — tex A Def 3.7 — with `realizes_multiplierApply` (21.14),
  `multiplierApply_eq_of_realizes` (21.15), `norm_multiplierApply` (21.16).
* `memLp_formalCoeff_of_bound` (21.17), `exists_unique_realizes_of_bound` (21.18),
  `norm_le_of_realizes` (21.19), `norm_le_of_realizes_of_forall` (21.20),
  `boundedMultiplier` (21.21), `norm_le_ciSup_of_realizes` (21.22) — tex A Prop 3.8.
* Algebra of realizations: `realizes_one` (21.23), `realizes_congr_symbol` (21.24),
  `realizes_add` (21.25), `realizes_smul` (21.26), `realizes_comp` (21.27).
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal InnerProductSpace CylinderFourier

variable {d n : ℕ}

/-! ## Items 21.1–21.5 — the symbol and the formal coefficient field -/

/-- **Item 21.1.  A mixed Fourier multiplier symbol** (tex A **Def 3.1**; tex B **Def 12**'s
`A : ℤ^d × R^n → ℂ`): a complex-valued function on the mixed coefficient index set.

**Uncurried** on `CoeffIndex d n`, matching the measure `coeffMeasure d n` against which its
measurability and boundedness hypotheses are stated.  The source's curried reading `m(k, η)` is
`m (k, η)`; `realizes_of_forall` and `ae_slice_of_realizes` supply `∀ k η` entry points so no
caller is forced into pair syntax. -/
abbrev MixedSymbol (d n : ℕ) : Type := CoeffIndex d n → ℂ

/-- **Item 21.3.  The formal coefficient field of a multiplier** (tex A **Def 3.3**):

`(m[D]f)^_formal (k, η) := m(k, η) f̂(k, η)`.

**Total**: defined for every symbol and every `f`, with no summability and no measurability
hypothesis, and asserting nothing about the existence of a function `m(D)f`.  It ranges over bare
functions rather than `CoeffL2 d n` precisely because membership in `L²` is separate content
(`memLp_formalCoeff_of_tsum_lintegral_lt_top`, `memLp_formalCoeff_of_bound`). -/
noncomputable def formalCoeff (m : MixedSymbol d n) (f : CylinderL2 d n) :
    CoeffIndex d n → ℂ :=
  fun p => m p * (Fcyl d n f : CoeffIndex d n → ℂ) p

/-- **Item 21.4.**  The defining equation of `formalCoeff`, by `rfl`. -/
theorem formalCoeff_apply (m : MixedSymbol d n) (f : CylinderL2 d n) (p : CoeffIndex d n) :
    formalCoeff m f p = m p * (Fcyl d n f : CoeffIndex d n → ℂ) p := rfl

/-- **Item 21.5.**  A measurable symbol has a.e.-strongly-measurable formal coefficients.
Extracted once because every existence statement below needs it. -/
theorem aestronglyMeasurable_formalCoeff {m : MixedSymbol d n}
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) (f : CylinderL2 d n) :
    AEStronglyMeasurable (formalCoeff m f) (coeffMeasure d n) :=
  hm.mul (Lp.aestronglyMeasurable (Fcyl d n f))

/-! ## Items 21.6–21.9 — realization  [tex A **Def 3.4**, tex B **Def 12**] -/

/-- **Item 21.6.  `g` realizes the multiplier `m` applied to `f`** (tex A **Def 3.4**; tex B
**Def 12**):

`ĝ = m · f̂`  `coeffMeasure`-almost everywhere.

**Total in the symbol** — no measurability, no boundedness, no summability hypothesis appears in
the `Prop`.  Disclosed weakening (e): the source states the coefficient identity at every
`(k, η)`, which is not expressible for an `Lp` class; see the module docstring, and
`realizes_of_forall` for the tex-literal sufficient condition.

`Realizes` is a `def`, so it unfolds: downstream files should rewrite with `realizes_iff` rather
than `simp [Realizes]`, or `Realizes` will vanish from goal displays. -/
def Realizes (m : MixedSymbol d n) (f g : CylinderL2 d n) : Prop :=
  (Fcyl d n g : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n] formalCoeff m f

/-- **Item 21.7.**  The unfolding lemma for `Realizes`. -/
theorem realizes_iff {m : MixedSymbol d n} {f g : CylinderL2 d n} :
    Realizes m f g ↔
      (Fcyl d n g : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n] formalCoeff m f := Iff.rfl

/-- **Item 21.8.  The tex-literal sufficient condition.**  Tex A Def 3.4 / tex B Def 12's
hypothesis "`ĝ(k, η) = m(k, η) f̂(k, η)` for all `k, η`" implies `Realizes`, so every
source-shaped realization is one of ours. -/
theorem realizes_of_forall {m : MixedSymbol d n} {f g : CylinderL2 d n}
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)),
      (Fcyl d n g : CoeffIndex d n → ℂ) (k, η)
        = m (k, η) * (Fcyl d n f : CoeffIndex d n → ℂ) (k, η)) :
    Realizes m f g :=
  Filter.Eventually.of_forall fun p => h p.1 p.2

/-- **Item 21.9.  The slice form: for *every* `k`, a.e. in `η`.**  The lattice leg carries no
a.e. caveat, because counting measure has no nonempty null set
(`CylinderFourier.ae_slice_of_ae_coeffMeasure`).  This is the honest content of the rejected
slice-wise formulation of `Realizes`: it is a consequence, not a definition.

The converse — gluing per-`k` a.e. statements back into an a.e. statement on the product — needs
measurability of `m` and a measurable-null-set argument, and is deliberately not proved here. -/
theorem ae_slice_of_realizes {m : MixedSymbol d n} {f g : CylinderL2 d n}
    (h : Realizes m f g) (k : Fin d → ℤ) :
    ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (Fcyl d n g : CoeffIndex d n → ℂ) (k, η)
        = m (k, η) * (Fcyl d n f : CoeffIndex d n → ℂ) (k, η) :=
  ae_slice_of_ae_coeffMeasure h k

/-! ## Items 21.10–21.12 — uniqueness and existence  [tex A **Lemma 3.5**, **Lemma 3.6**] -/

/-- **Item 21.10.  Uniqueness of realizations** (tex A **Lemma 3.5**).  With the weakest possible
hypotheses: the two candidates need only agree with `m · f̂` almost everywhere, and the conclusion
is equality in `L²`, matching the source's "`g₁ = g₂` in `L²`".  No hypothesis on `m`. -/
theorem realize_unique {m : MixedSymbol d n} {f g₁ g₂ : CylinderL2 d n}
    (h₁ : Realizes m f g₁) (h₂ : Realizes m f g₂) : g₁ = g₂ :=
  fourier_uniqueness d n (h₁.trans h₂.symm)

/-- **Item 21.11.  The source's summability hypothesis `∑ₖ ∫ |m f̂|² < ∞` gives `L²` membership**
of the formal coefficient field — tex A Lemma 3.6's hypothesis, in the `∫⁻`/`≠ ⊤` spelling fixed
by the synthesis layer (chosen so that no integrability side condition is needed). -/
theorem memLp_formalCoeff_of_tsum_lintegral_lt_top {m : MixedSymbol d n}
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) (f : CylinderL2 d n)
    (h : (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
        ‖m (k, η) * (Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2) ≠ ⊤) :
    MemLp (formalCoeff m f) 2 (coeffMeasure d n) :=
  memLp_coeffMeasure_of_tsum_lintegral_lt_top (aestronglyMeasurable_formalCoeff hm f) h

/-- **Item 21.12.  Existence and uniqueness of the realization from square-summable
coefficients** (tex A **Lemma 3.6**).

Given `∑ₖ ∫ |m(k, η) f̂(k, η)|² dη < ∞`, there is a **unique** `g ∈ L²(T^d × R^n)` realizing `m`
applied to `f`.

Disclosed weakening (f): the hypothesis `AEStronglyMeasurable m (coeffMeasure d n)` has no
counterpart in tex A Lemma 3.6, where the symbol lives on `ℤ^d` and measurability is automatic.
Everything else is exact — the conclusion is `∃!`, not `∃`, and no constant and no `n = d`
appears. -/
theorem exists_unique_realizes_of_tsum_lintegral_lt_top (d n : ℕ) (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) (f : CylinderL2 d n)
    (h : (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
        ‖m (k, η) * (Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2) ≠ ⊤) :
    ∃! g : CylinderL2 d n, Realizes m f g :=
  exists_unique_of_tsum_lintegral_lt_top d n (aestronglyMeasurable_formalCoeff hm f) h

/-! ## Items 21.13–21.16 — the realized multiplier `m(D)f`  [tex A **Def 3.7**] -/

/-- **Item 21.13.  The realized `L²` multiplier `m(D)f`** (tex A **Def 3.7**): package the formal
coefficient field as an element of `CoeffL2 d n` and synthesize with `Fcyl.symm`.

The hypothesis `hmem` *is* the source's summability condition (bridged to its literal
`∑ₖ ∫ |m f̂|² < ∞` spelling by `memLp_formalCoeff_of_tsum_lintegral_lt_top`).  `MemLp` is a
`Prop`, so proof irrelevance makes the value independent of which proof is supplied; no
well-definedness lemma is needed.

This is fork `F2-partial` as designed: the *function* `m(D)f` exists only against an explicit
hypothesis, while the coefficient object `formalCoeff` is total. -/
noncomputable def multiplierApply (m : MixedSymbol d n) (f : CylinderL2 d n)
    (hmem : MemLp (formalCoeff m f) 2 (coeffMeasure d n)) : CylinderL2 d n :=
  (Fcyl d n).symm (hmem.toLp (formalCoeff m f))

/-- **Item 21.14.**  `m(D)f` realizes `m` applied to `f` — the defining property in tex A
Def 3.7. -/
theorem realizes_multiplierApply (m : MixedSymbol d n) (f : CylinderL2 d n)
    (hmem : MemLp (formalCoeff m f) 2 (coeffMeasure d n)) :
    Realizes m f (multiplierApply m f hmem) := by
  rw [realizes_iff, multiplierApply, LinearIsometryEquiv.apply_symm_apply]
  exact hmem.coeFn_toLp

/-- **Item 21.15.**  `m(D)f` is *the* realization: any realization equals it.  This makes the
construction in `multiplierApply` invisible downstream. -/
theorem multiplierApply_eq_of_realizes {m : MixedSymbol d n} {f g : CylinderL2 d n}
    (hmem : MemLp (formalCoeff m f) 2 (coeffMeasure d n)) (h : Realizes m f g) :
    multiplierApply m f hmem = g :=
  realize_unique (realizes_multiplierApply m f hmem) h

/-- **Item 21.16.**  The synthesis step is an isometry (constant `1`, every `(d, n)`): the norm of
`m(D)f` is the norm of its coefficient field. -/
theorem norm_multiplierApply (m : MixedSymbol d n) (f : CylinderL2 d n)
    (hmem : MemLp (formalCoeff m f) 2 (coeffMeasure d n)) :
    ‖multiplierApply m f hmem‖ = ‖hmem.toLp (formalCoeff m f)‖ :=
  norm_Fcyl_symm d n _

/-! ## Items 21.17–21.22 — the bounded multiplier theorem  [tex A **Prop 3.8**] -/

/-- **Item 21.17.**  A uniformly bounded symbol keeps the formal coefficient field in `L²` —
tex A Prop 3.8's first step `∑ |m f̂|² ≤ ‖m‖_∞² ∑ |f̂|² < ∞`, with the supremum replaced by an
explicit constant bound (weakening (g); the literal supremum form is
`norm_le_ciSup_of_realizes`). -/
theorem memLp_formalCoeff_of_bound {m : MixedSymbol d n}
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ}
    (hC : ∀ᵐ p ∂(coeffMeasure d n), ‖m p‖ ≤ C) (f : CylinderL2 d n) :
    MemLp (formalCoeff m f) 2 (coeffMeasure d n) := by
  refine MemLp.of_le_mul (c := C) (Lp.memLp (Fcyl d n f))
    (aestronglyMeasurable_formalCoeff hm f) ?_
  filter_upwards [hC] with p hp
  rw [formalCoeff_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

/-- **Item 21.18.  Existence clause of the bounded multiplier theorem** (tex A **Prop 3.8**): a
uniformly bounded symbol is realized on every `f`, by a unique element of `L²`.

Disclosed weakening (f): the added hypothesis `AEStronglyMeasurable m (coeffMeasure d n)`. -/
theorem exists_unique_realizes_of_bound (d n : ℕ) (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ}
    (hC : ∀ᵐ p ∂(coeffMeasure d n), ‖m p‖ ≤ C) (f : CylinderL2 d n) :
    ∃! g : CylinderL2 d n, Realizes m f g := by
  refine ⟨multiplierApply m f (memLp_formalCoeff_of_bound hm hC f),
    realizes_multiplierApply m f _, fun g hg => ?_⟩
  exact realize_unique hg (realizes_multiplierApply m f _)

/-- **Item 21.19.  Estimate clause of the bounded multiplier theorem** (tex A **Prop 3.8**):

`‖g‖ ≤ C ‖f‖`  for **every** realization `g` of a symbol bounded a.e. by `C`.

Stronger than the source in three ways: it bounds every realization, not only the constructed
`m(D)f`; it needs no measurability of `m`; and the constant is bound **outside** `f`, `g` and the
frequency in the type (`C` is a parameter and `hC` quantifies `p` after it), so the type itself
certifies that `C` depends neither on `f` nor on the frequency.

`0 ≤ C` is an explicit hypothesis only because `hC` is stated a.e.; with the `∀ p` form
(`norm_le_of_realizes_of_forall`) it comes for free.

Proved by `Lp` domination against `(C : ℂ) • Fcyl d n f`: **no `∑'`, no summability side
condition**, unlike the `plancherel` + `tsum_le_tsum` route. -/
theorem norm_le_of_realizes {m : MixedSymbol d n} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂(coeffMeasure d n), ‖m p‖ ≤ C) {f g : CylinderL2 d n} (h : Realizes m f g) :
    ‖g‖ ≤ C * ‖f‖ := by
  have hdom : ‖Fcyl d n g‖ ≤ ‖((C : ℂ) • Fcyl d n f : CoeffL2 d n)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, hC, Lp.coeFn_smul (C : ℂ) (Fcyl d n f)] with p hp hpC hpsmul
    rw [hp, formalCoeff_apply, norm_mul, hpsmul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right hpC (norm_nonneg _)
  rw [norm_Fcyl] at hdom
  calc ‖g‖ ≤ ‖((C : ℂ) • Fcyl d n f : CoeffL2 d n)‖ := hdom
    _ = C * ‖f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0, norm_Fcyl]

/-- **Item 21.20.**  The bound with the tex-literal pointwise hypothesis shape
(`sup_k |m(k)| ≤ ‖m‖_{ℓ^∞}`, i.e. a bound at every frequency).  Nonnegativity of `C` is free
here, because `CoeffIndex d n` is inhabited for **every** `(d, n)`, including `d = 0` and
`n = 0`. -/
theorem norm_le_of_realizes_of_forall {m : MixedSymbol d n} {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    {f g : CylinderL2 d n} (h : Realizes m f g) : ‖g‖ ≤ C * ‖f‖ :=
  norm_le_of_realizes ((norm_nonneg _).trans (hC ((0 : Fin d → ℤ), 0)))
    (Filter.Eventually.of_forall hC) h

/-- **Item 21.21.  The bounded multiplier theorem on `L²`** (tex A **Prop 3.8**), packaged: a
symbol bounded by `C` at every frequency is realized on every `f`, with `‖g‖ ≤ C ‖f‖`.

The source's `‖m‖_{ℓ^∞}` is presented as the explicit uniform constant `C` (weakening (g); the
literal supremum form is `norm_le_ciSup_of_realizes`), and the added measurability hypothesis is
weakening (f).  Uniqueness of the witness is `exists_unique_realizes_of_bound` /
`realize_unique`, kept separate so the `∃!` is not entangled with the estimate.

No `(2π)`-factor: the source's `(2π)^d` cancels between the two Parseval applications. -/
theorem boundedMultiplier (d n : ℕ) (m : MixedSymbol d n)
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (f : CylinderL2 d n) : ∃ g : CylinderL2 d n, Realizes m f g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨g, hg, -⟩ :=
    exists_unique_realizes_of_bound d n m hm (Filter.Eventually.of_forall hC) f
  exact ⟨g, hg, norm_le_of_realizes_of_forall hC hg⟩

/-- **Item 21.22.  The estimate in the source's literal supremum form** — tex A Prop 3.8's
`‖m‖_{ℓ^∞} := sup_k |m(k)|`:

`‖g‖ ≤ (⨆ p, ‖m p‖) · ‖f‖`.

`BddAbove (Set.range fun p => ‖m p‖)` is the honest transcription of the source's
`‖m‖_{ℓ^∞} < ∞`. -/
theorem norm_le_ciSup_of_realizes {m : MixedSymbol d n}
    (hbdd : BddAbove (Set.range fun p => ‖m p‖)) {f g : CylinderL2 d n} (h : Realizes m f g) :
    ‖g‖ ≤ (⨆ p, ‖m p‖) * ‖f‖ :=
  norm_le_of_realizes_of_forall (fun p => le_ciSup hbdd p) h

/-! ## Items 21.23–21.27 — algebra of realizations

Helper statements with no source label of their own; each is a prerequisite of the weighted layer
(which applies a weight symbol to a coefficient field that is itself a realization) and of tex B
Thm 5's no-commutator bridge (which composes two symbols). -/

/-- **Item 21.23.**  The constant symbol `1` is realized by `f` itself. -/
theorem realizes_one (f : CylinderL2 d n) : Realizes 1 f f :=
  Filter.Eventually.of_forall fun p => by rw [formalCoeff_apply, Pi.one_apply, one_mul]

/-- **Item 21.24.**  A.e.-equal symbols have the same realizations — needed because weights are
handed over as a.e.-classes. -/
theorem realizes_congr_symbol {m m' : MixedSymbol d n} (hmm : m =ᵐ[coeffMeasure d n] m')
    {f g : CylinderL2 d n} (h : Realizes m f g) : Realizes m' f g := by
  filter_upwards [h, hmm] with p hp hpm
  rw [hp, formalCoeff_apply, formalCoeff_apply, hpm]

/-- **Item 21.25.**  Realization is additive in the input (the source's linearity of the
coefficient map, transported to realizations). -/
theorem realizes_add {m : MixedSymbol d n} {f₁ f₂ g₁ g₂ : CylinderL2 d n}
    (h₁ : Realizes m f₁ g₁) (h₂ : Realizes m f₂ g₂) : Realizes m (f₁ + f₂) (g₁ + g₂) := by
  filter_upwards [h₁, h₂, Lp.coeFn_add (Fcyl d n g₁) (Fcyl d n g₂),
    Lp.coeFn_add (Fcyl d n f₁) (Fcyl d n f₂)] with p hp₁ hp₂ hpg hpf
  rw [formalCoeff_apply] at hp₁ hp₂ ⊢
  rw [map_add, hpg, Pi.add_apply, hp₁, hp₂, map_add, hpf, Pi.add_apply, mul_add]

/-- **Item 21.26.**  Realization is homogeneous in the input. -/
theorem realizes_smul {m : MixedSymbol d n} (c : ℂ) {f g : CylinderL2 d n}
    (h : Realizes m f g) : Realizes m (c • f) (c • g) := by
  filter_upwards [h, Lp.coeFn_smul c (Fcyl d n g), Lp.coeFn_smul c (Fcyl d n f)]
    with p hp hpg hpf
  rw [formalCoeff_apply] at hp ⊢
  rw [map_smul, hpg, Pi.smul_apply, hp, map_smul, hpf, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

/-- **Item 21.27.**  Realizations compose, with the symbol product in operator order: if `g`
realizes `m₁` on `f` and `h` realizes `m₂` on `g`, then `h` realizes `m₂ * m₁` on `f`.  The
composition law tex B Thm 5 consumes (apply the Sobolev–Gevrey weight to an already-realized
field).  `m₂ * m₁` is Mathlib's pointwise `Pi` product, i.e. tex A Def 3.2. -/
theorem realizes_comp {m₁ m₂ : MixedSymbol d n} {f g h : CylinderL2 d n}
    (h₁ : Realizes m₁ f g) (h₂ : Realizes m₂ g h) : Realizes (m₂ * m₁) f h := by
  filter_upwards [h₁, h₂] with p hp₁ hp₂
  rw [hp₂, formalCoeff_apply, hp₁, formalCoeff_apply, formalCoeff_apply, Pi.mul_apply, mul_assoc]

end CylinderFourier
