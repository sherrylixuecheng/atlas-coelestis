import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# Mixed Plancherel, Fourier uniqueness, and `L²` Fourier synthesis

Blueprint items 15, 16 and 17 — the three headline consequences of the mixed transform `Fcyl`,
stated in the source `.tex`'s own language.

## Tex correspondence (corrected numbering, human-confirmed 2026-07-25)

Tex A shares a single counter across `definition/lemma/proposition/theorem`, so §2 reads
Def 2.1, Def 2.2, Lemma 2.3, Def 2.4, **Thm 2.5** (Plancherel, inner-product form), **Thm 2.6**
(Parseval, norm form), **Thm 2.7** (`L²` Fourier synthesis), **Lemma 2.8** (Fourier uniqueness in
`L²`).  Hence:

* item 15 ↔ tex A **Thm 2.6** (`plancherel`) and **Thm 2.5** (`plancherel_inner`), plus tex B
  Def 3 with the `(2π)^{n-d}` demoted per fork `F1-A`;
* item 16 ↔ tex A **Lemma 2.8** (*not* "Lemma 2.7");
* item 17 ↔ tex A **Thm 2.7** (*not* "Thm 2.6").

## Normalization: constant `1` everywhere

Every identity below has Plancherel constant exactly `1`, for **every** pair `(d, n)`
(forks `F0-native`/`F1-A`).  The source's balanced `(2π)^{n-d}` — i.e. the
`(2π)^n ‖F‖² = (2π)^d ∑ₖ ∫ |f̂|²` form — is blueprint item 24 and is deliberately **out of scope
here**; it is not a one-line corollary, because the velocity leg differs from the tex's by a
frequency dilation, not a scalar (audit finding A1, see
`AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral`).

## Disclosed weakening (c) — `AEStronglyMeasurable` in the synthesis theorem

`exists_unique_of_tsum_lintegral_lt_top` (item 17.3) carries the hypothesis
`AEStronglyMeasurable a (coeffMeasure d n)`, which has **no counterpart in tex A Thm 2.7**.  It is
unavoidable once the coefficient variable `η` ranges over a continuum: in the tex's torus-only
setting the coefficients form a sequence on `ℤ^d` and every such sequence is measurable.  Nothing
else about item 17 is weakened.  (Human-approved weakening (c), 2026-07-25.)

## Honest scope note

`Fcyl_injective`, `fourier_uniqueness`, `fourier_uniqueness_of_forall`, `fourier_synthesis` and
`norm_Fcyl_symm` are one-line consequences of `Fcyl` being a `LinearIsometryEquiv` — the
mathematical content is item 13's.  The genuinely new statements of this module are the
coefficient-level forms that need the slice layer: `plancherel_positionCoeff` (15.3) with
`summable_normSq_positionCoeff`, `fourier_uniqueness_positionCoeff` (16.4), and
`memLp_coeffMeasure_of_tsum_lintegral_lt_top` / `exists_unique_of_tsum_lintegral_lt_top`
(17.2/17.3).

## Main declarations

* `plancherel` (15.1), `plancherel_inner` (15.2), `plancherel_positionCoeff` (15.3) and its
  summability companion `summable_normSq_positionCoeff`.
* `Fcyl_injective` (16.1), `fourier_uniqueness` (16.2), `fourier_uniqueness_of_forall` (16.3),
  `fourier_uniqueness_positionCoeff` (16.4).
* `fourier_synthesis` (17.1), `memLp_coeffMeasure_of_tsum_lintegral_lt_top` (17.2),
  `exists_unique_of_tsum_lintegral_lt_top` (17.3), `norm_Fcyl_symm` (17.4).
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal InnerProductSpace CylinderFourier

/-! ## Item 15 — mixed Plancherel  [tex A Thm 2.6 / Thm 2.5, tex B Def 3] -/

/-- **Item 15.1.  Mixed Plancherel/Parseval, constant `1`** (tex A Thm 2.6, mixed):

`‖F‖² = ∑ₖ ∫ |(Fcyl d n F) (k, η)|² dη`.

The right-hand side is literally the source `.tex`'s coefficient functional `𝓜`.  No
`(2π)^{n-d}`: the source-normalized form is blueprint item 24, out of scope here. -/
theorem plancherel (d n : ℕ) (F : CylinderL2 d n) :
    ‖F‖ ^ 2 = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
      ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  rw [← norm_Fcyl d n F, coeffL2_normSq_eq_tsum_integral]

/-- **Item 15.2.  Polarized mixed Plancherel** (tex A Thm 2.5, mixed): the inner-product form,

`⟪F, G⟫ = ∑ₖ ∫ conj ((Fcyl F) (k, η)) * (Fcyl G) (k, η) dη`.

Equivalent to `plancherel` by polarization; recorded separately because it is the form the
bounded-multiplier layer (blueprint item 21) consumes. -/
theorem plancherel_inner (d n : ℕ) (F G : CylinderL2 d n) :
    ⟪F, G⟫_ℂ = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
      (starRingEnd ℂ) ((Fcyl d n F : CoeffIndex d n → ℂ) (k, η))
        * (Fcyl d n G : CoeffIndex d n → ℂ) (k, η) := by
  rw [← inner_Fcyl d n F G, coeffL2_inner_eq_tsum_integral]

/-- **Item 15.3.  Fibered `ℓ²_k L²_v` Plancherel**:

`‖F‖² = ∑ₖ ‖f_k‖²_{L²(dv)}`,  where `f_k = positionCoeff d n k F`.

This is the form the weighted/Sobolev layer (blueprint items 22–23) consumes: it sums the squared
`L²(dv)` norms of the **position** Fourier coefficients, before any velocity transform.  Constant
`1`; the velocity transform is unitary, so `positionCoeff` and the coefficient slices have the
same norms. -/
theorem plancherel_positionCoeff (d n : ℕ) (F : CylinderL2 d n) :
    ‖F‖ ^ 2 = ∑' k : Fin d → ℤ, ‖positionCoeff d n k F‖ ^ 2 := by
  rw [← norm_Fcyl d n F, normSq_eq_tsum_normSq_coeffSlice]
  refine tsum_congr fun k => ?_
  rw [coeffSlice_Fcyl, Plancherel.VelocityFactor.norm_velocityFtₗᵢ]

/-- **Item 15.3, summability companion.**  The `ℓ²_k` family of item 15.3 is genuinely
**summable**: `Summable fun k => ‖f_k‖²_{L²(dv)}`.

`plancherel_positionCoeff` on its own does *not* deliver this — a non-summable family of
nonnegative reals has `tsum` `0` by Mathlib's convention, so the identity there would hold
vacuously whenever `‖F‖ = 0`.  Summability is a separate fact, and it comes from square
integrability of `Fcyl d n F` against `count ⊗ volume`: the `η`-marginal
`k ↦ ∫ ‖(Fcyl F) (k, η)‖² dη` is `Measure.count`-integrable
(`MeasureTheory.Integrable.integral_prod_left`), and `count`-integrability *is*
summability (`MeasureTheory.integrable_count_iff`).

This is what discharges the `Summable` side conditions of the source-normalized `η`-Sobolev
functional downstream (`SourceNormalized/EtaDeriv.lean`, items 25.16/25.19). -/
theorem summable_normSq_positionCoeff (d n : ℕ) (F : CylinderL2 d n) :
    Summable fun k : Fin d → ℤ => ‖positionCoeff d n k F‖ ^ 2 := by
  have hnsq : Integrable (fun p => ‖(Fcyl d n F : CoeffIndex d n → ℂ) p‖ ^ 2)
      ((Measure.count : Measure (Fin d → ℤ)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← coeffMeasure_eq_prod]
    exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (Fcyl d n F))).mp (Lp.memLp (Fcyl d n F))
  have hcount : Summable fun k : Fin d → ℤ =>
      ‖∫ η : EuclideanSpace ℝ (Fin n), ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, η)‖ ^ 2‖ :=
    integrable_count_iff.mp hnsq.integral_prod_left
  refine hcount.congr fun k => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun η => by positivity),
    ← normSq_coeffSlice_eq_integral (Fcyl d n F) k, coeffSlice_Fcyl,
    Plancherel.VelocityFactor.norm_velocityFtₗᵢ]

/-! ## Item 16 — Fourier uniqueness  [tex A **Lemma 2.8**] -/

/-- **Item 16.1.**  The mixed transform is injective. -/
theorem Fcyl_injective (d n : ℕ) : Function.Injective (Fcyl d n) :=
  (Fcyl d n).injective

/-- **Item 16.2.  Fourier uniqueness in `L²`** (tex A Lemma 2.8, mixed).  This is the *strongest*
form, i.e. the one with the weakest hypothesis: the coefficients need agree only
`coeffMeasure`-almost everywhere.  (In the tex's torus-only setting the coefficient measure is
counting measure, where a.e. = everywhere, so this genuinely subsumes the source statement.) -/
theorem fourier_uniqueness (d n : ℕ) {F G : CylinderL2 d n}
    (h : (Fcyl d n F : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n]
      (Fcyl d n G : CoeffIndex d n → ℂ)) : F = G :=
  Fcyl_injective d n (Lp.ext h)

/-- **Item 16.3.  Fourier uniqueness, pointwise hypothesis.**  The shape most downstream callers
reach for: equality of *all* coefficients.  Formally weaker than `fourier_uniqueness`; both are
exported. -/
theorem fourier_uniqueness_of_forall (d n : ℕ) {F G : CylinderL2 d n}
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)),
      (Fcyl d n F : CoeffIndex d n → ℂ) (k, η)
        = (Fcyl d n G : CoeffIndex d n → ℂ) (k, η)) : F = G :=
  fourier_uniqueness d n (Filter.Eventually.of_forall fun p => h p.1 p.2)

/-- **Item 16.4.  Fourier uniqueness from the position coefficients** — the closest mixed analogue
of tex A Lemma 2.8's *hypothesis shape* ("the same Fourier coefficient for every `k`").

Via `CoeffIntegral.coeFn_positionCoeff` (blueprint item 14.26) the hypothesis reads, literally:
for every `k` and a.e. `v`, `∫_{Q_d} F(x, v) e^{-ik·x} dx = ∫_{Q_d} G(x, v) e^{-ik·x} dx` — the
source statement verbatim, with no velocity transform involved. -/
theorem fourier_uniqueness_positionCoeff (d n : ℕ) {F G : CylinderL2 d n}
    (h : ∀ k : Fin d → ℤ, positionCoeff d n k F = positionCoeff d n k G) : F = G := by
  refine Fcyl_injective d n (eq_of_forall_coeffSlice_eq fun k => ?_)
  rw [coeffSlice_Fcyl, coeffSlice_Fcyl, h k]

/-! ## Item 17 — `L²` Fourier synthesis  [tex A **Thm 2.7**] -/

/-- **Item 17.1.  Fourier synthesis, packaged form.**  Every coefficient field in `CoeffL2` is the
mixed transform of exactly one cylinder function.  Weak in the hypothesis (it presupposes `a` is
*given* as an element of `CoeffL2 d n`); the faithful analogue of tex A Thm 2.7, which starts from
a bare square-summable family, is `exists_unique_of_tsum_lintegral_lt_top`. -/
theorem fourier_synthesis (d n : ℕ) (a : CoeffL2 d n) : ∃! F : CylinderL2 d n, Fcyl d n F = a := by
  refine ⟨(Fcyl d n).symm a, (Fcyl d n).apply_symm_apply a, fun F hF => ?_⟩
  rw [← hF, LinearIsometryEquiv.symm_apply_apply]

/-- **Item 17.2.  The source's summability condition `𝓜(a) < ∞` is exactly membership in
`CoeffL2`.**  Stated with `∫⁻` and `≠ ⊤` so that no integrability side condition is needed; the
converse direction is `coeffL2_normSq_eq_tsum_integral` (blueprint item 10). -/
theorem memLp_coeffMeasure_of_tsum_lintegral_lt_top {d n : ℕ} {a : CoeffIndex d n → ℂ}
    (hm : AEStronglyMeasurable a (coeffMeasure d n))
    (h : (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a (k, η)‖ₑ ^ 2) ≠ ⊤) :
    MemLp a 2 (coeffMeasure d n) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  have hmeas : AEMeasurable (fun p => ‖a p‖ₑ ^ 2) (coeffMeasure d n) := hm.enorm.pow_const 2
  have hint : ∫⁻ p, ‖a p‖ₑ ^ 2 ∂(coeffMeasure d n) ≠ ⊤ := by
    rw [lintegral_coeffMeasure_eq_tsum_lintegral hmeas]
    exact h
  have hsq : eLpNorm a 2 (coeffMeasure d n) ^ 2 ≠ ⊤ := by
    rw [eLpNorm_two_sq _ _ hm]
    exact hint
  refine lt_top_iff_ne_top.mpr fun htop => ?_
  rw [htop] at hsq
  simp at hsq

/-- **Item 17.3.  `L²` Fourier synthesis** (tex A Thm 2.7, mixed).  Given a coefficient field `a`
with finite source functional `𝓜(a) = ∑ₖ ∫ |a(k, η)|² dη < ∞`, there is a **unique**
`F ∈ L²(T^d × R^n)` whose mixed Fourier coefficients are `a` (a.e.).

**Disclosed added hypothesis** `AEStronglyMeasurable a (coeffMeasure d n)`, with no counterpart in
the tex; see the module docstring, weakening (c).  Everything else is exact: no constant, no
`n = d`, and the conclusion is `∃!`, not merely `∃`. -/
theorem exists_unique_of_tsum_lintegral_lt_top (d n : ℕ) {a : CoeffIndex d n → ℂ}
    (hm : AEStronglyMeasurable a (coeffMeasure d n))
    (h : (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a (k, η)‖ₑ ^ 2) ≠ ⊤) :
    ∃! F : CylinderL2 d n, (Fcyl d n F : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n] a := by
  have hmem : MemLp a 2 (coeffMeasure d n) :=
    memLp_coeffMeasure_of_tsum_lintegral_lt_top hm h
  refine ⟨(Fcyl d n).symm (hmem.toLp a), ?_, fun F hF => ?_⟩
  · simp only [LinearIsometryEquiv.apply_symm_apply]
    exact MemLp.coeFn_toLp hmem
  · refine fourier_uniqueness d n ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hF.trans (MemLp.coeFn_toLp hmem).symm

/-- **Item 17.4.**  The synthesis map is an isometry: tex A Thm 2.7's "moreover" clause
`‖f‖² = (2π)^d ∑ₖ |a(k)|²` in native normalization, i.e. with constant `1`.  Combine with
`plancherel` for the `∑ₖ ∫` form; the `(2π)^d` is blueprint item 24. -/
theorem norm_Fcyl_symm (d n : ℕ) (a : CoeffL2 d n) : ‖(Fcyl d n).symm a‖ = ‖a‖ :=
  (Fcyl d n).symm.norm_map a

end CylinderFourier
