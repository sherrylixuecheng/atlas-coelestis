import Mathlib
import LandauDamping.Base.CoordSobolev
import LandauDamping.Base.FieldTrace.FiberSobolev.WeightSplit

/-!
# The S3 Sobolev sup-embedding -- P00A `M007.e`/`M007.f`/`M007.g`

The end of the `M007` chain, and its deliverable: for `g` in the S3 regularity bundle and
integer `q > d/2`,

    ∀ η, ‖g η‖ ≤ C_q · ‖g‖_{W^{q,2}},        C_q := CqCore d q > 0,

on the packet surface `X d`. Three steps:

* **`M007.e`** sup-by-inversion. `𝓖 := 𝓕 g ∈ L¹` (from `M007.d`) makes Fourier inversion
  available, and `g ξ = ∫ η, 𝐞⟪η,ξ⟫ • 𝓖 η` bounded by the integral of the norm gives
  `‖g ξ‖ ≤ ‖𝓖‖_{L¹}` -- the character being unimodular.
* **`M007.f`** assembly on `E`, chaining `M007.e` with `M007.d`. Purely algebraic.
* **`M007.g`** transport to `X d`. **This is the `X d` / `EuclideanSpace` seam the Stage-5
  blueprint flags as the crux of the block**, and it arrives here.

## `M007.g`: the seam, and what is actually delicate about it

The two spaces share the *same underlying vector space* `Fin d → ℝ` with equivalent norms --
`X d` the sup norm, `EuclideanSpace ℝ (Fin d)` the Euclidean one -- so the map between them is
the identity on elements. Nothing about measure or integration is subtle: `WithLp.toLp 2` is
measure-preserving, so every `∫ ‖·‖²` transfers.

**The one delicate point is the coordinate-partial reconciliation.** `CoordSobolev.coordDerivX`
differentiates along `Pi.single j 1`; `coordDerivE` along `EuclideanSpace.single j 1`. These are
the *same vector*, but the derivatives are taken in different normed spaces, so the identity is
a chain rule through the continuous linear equivalence `piLpCLE d : E ≃L[ℝ] (Fin d → ℝ)`, not a
coercion. Once that is set up for one coordinate (Lemma A) it iterates (Lemma B) and folds
(Lemma C) -- and the fold step is only available because `CoordSobolev.iteratedCoordDerivX` and
`iteratedCoordDerivE` were **defined with the same `foldr` over `List.finRange d`**. That
deliberate agreement, recorded in both modules, is what makes the seam three short inductions
instead of a re-derivation.

So the blueprint's top risk was real but localized: it lives in `coordDerivX_pullback` and the
two inductions above it, roughly 40 lines, and nothing downstream of `iteratedCoordDerivX_eq_E`
sees it again.

## `EuclideanFourierBridge` collapses to three declarations

The source routes `M007.g` through `PDE/HarmonicAnalysis/EuclideanFourierBridge.lean`, a
220-line module. **Measured against this block, it reduces to three declarations used in exactly
one milestone**: `xToEuclidean`, `euclideanToX` and `xToEuclidean_measurePreserving` are
referenced 29/19/several times inside `M007.g` and **zero times anywhere else** in
`FieldTrace` -- not in the rest of `FiberSobolev`, not in `FieldBound`, not in
`PullbackField`. The other 200 lines (`sourceVelocityFourierEuclidean`, `euclideanFourierL2`,
the Schwartz square lemmas) are unreferenced here.

All three are thin wrappers over Mathlib -- `WithLp.toLp 2`, `WithLp.ofLp`, and
`PiLp.volume_preserving_toLp` -- so they are **declared locally here rather than by porting the
module.** This is the same pattern the staging plan records for `PhaseMixing` ("2,790 ln reduces
to two lemmas"), and it is now the third case; the rule generalizes.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1072-1363 (milestones
`M007.e`, `M007.f`, `M007.g`) at TestProject tag `phase4-reference` (`d806e17`), with the three
bridge declarations from `PDE/HarmonicAnalysis/EuclideanFourierBridge.lean` lines 33-54.
Statements and proofs verbatim; `iteratedCoordDerivX`/`etaSobolevNorm` are
`CoordSobolev.`-qualified from Stage 5 slice 1, and one `show` became `change`.
-/

open MeasureTheory
open MultiIndex
open Geometry
open CoordSobolev
open FourierTransform Complex
open scoped BigOperators ENNReal NNReal FourierTransform RealInnerProductSpace Real
open scoped ContDiff

namespace FieldTrace

variable {d : ℕ}

/-! ## `M007.e` -- sup by Fourier inversion -/

/-- **`M007.e` (continuity).** `g` in the S3 bundle is continuous, immediately from `ContDiff`.

Recorded separately because it is what makes the pointwise bound below meaningful as a `C⁰`
statement, and because `D-2`'s `densityTrace_wellDefined` consumes exactly this in slice 6. -/
theorem continuous_of_S3RegE (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) :
    Continuous g :=
  hg.1.continuous

/-- **`M007.e` (Fourier inversion).** `𝓕⁻ (𝓕 g) = g` for `g` in the S3 bundle with `d < 2q`.

Mathlib's `Continuous.fourierInv_fourier_eq` wants `Continuous g`, `Integrable g` and
`Integrable (𝓕 g)`. The **third is the whole point of `M007.a`-`M007.d`**: it is
`integrable_fourier`, and it is where `d < 2q` was spent. -/
theorem fourierInv_fourier_eq_of_S3RegE (q : ℕ) (hq : d < 2 * q)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) :
    𝓕⁻ (𝓕 g) = g := by
  have hg_int : Integrable g := by
    have h := hg.2.1 (fun _ => 0) (by simp)
    rwa [iteratedCoordDerivE_zero] at h
  exact (hg.1.continuous).fourierInv_fourier_eq hg_int (integrable_fourier q hq hg)

/-- **The `M007.e` deliverable.** `∀ ξ, ‖g ξ‖ ≤ ∫ ‖𝓕 g‖`, i.e. sup bounded by the `L¹` norm of
the transform.

Inversion writes `g ξ` as an integral against a **unimodular** character, so
`norm_integral_le_integral_norm` loses nothing. This is the step that turns an integral bound
into a *pointwise* one, and the reason the final deliverable is `∀ η` rather than an `sSup`. -/
theorem norm_le_L1_fourier (q : ℕ) (hq : d < 2 * q)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖g ξ‖ ≤ ∫ η, ‖𝓕 g η‖ := by
  have hinv : 𝓕⁻ (𝓕 g) = g := fourierInv_fourier_eq_of_S3RegE q hq hg
  have hrepr : g ξ = ∫ η, Real.fourierChar (inner ℝ η ξ) • 𝓕 g η := by
    conv_lhs => rw [← hinv]
    exact Real.fourierInv_eq (𝓕 g) ξ
  rw [hrepr]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun η => ?_))
  simp only [Circle.norm_smul]

/-! ## `M007.f` -- the core embedding on `EuclideanSpace` -/

/-- **The `M007.f` constant** `C_q := √(Mq · C_{d,q})`. Named and opaque-positive; consumers read
only `CqCore_pos`. -/
noncomputable def CqCore (d q : ℕ) : ℝ := Real.sqrt (Mq d q * bracketAggConst d q)

/-- `0 < C_q` when `d < 2q`. Both factors of the radicand are positive -- `Mq_pos` needs `d < 2q`,
`bracketAggConst_pos` is unconditional. -/
theorem CqCore_pos (d q : ℕ) (hq : d < 2 * q) : 0 < CqCore d q :=
  Real.sqrt_pos.mpr (mul_pos (Mq_pos d q hq) (bracketAggConst_pos d q))

/-- **The `M007.f` deliverable.** The core S3 embedding on `E`:

    ∀ ξ, ‖g ξ‖ ≤ C_q · √(∑_{|α|≤q} ∫ ‖∂^α g‖²).

Nothing new: `M007.e` then `M007.d`, with the constant splitting by `Real.sqrt_mul`. -/
theorem norm_le_CqCore_sobolev (q : ℕ) (hq : d < 2 * q)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖g ξ‖
      ≤ CqCore d q
        * Real.sqrt (∑ α ∈ multiIndexLeDeg d q, ∫ x, ‖iteratedCoordDerivE α g x‖ ^ 2) := by
  refine (norm_le_L1_fourier q hq hg ξ).trans ((fourier_L1_bound q hq hg).trans_eq ?_)
  rw [CqCore, Real.sqrt_mul (Mq_pos d q hq).le, Real.sqrt_mul (bracketAggConst_pos d q).le]
  ring

/-! ## `M007.g` -- the bridge to `X d`, and the deliverable

The three bridge declarations first. All are thin Mathlib wrappers; see the module docstring for
why the source's 220-line `EuclideanFourierBridge` is not ported. -/

/-- `X n → EuclideanSpace ℝ (Fin n)`: the identity on `Fin n → ℝ`, re-normed. -/
noncomputable def xToEuclidean {n : ℕ} : X n → EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2

/-- The inverse re-norming `EuclideanSpace ℝ (Fin n) → X n`. -/
noncomputable def euclideanToX {n : ℕ} : EuclideanSpace ℝ (Fin n) → X n :=
  WithLp.ofLp

theorem euclideanToX_xToEuclidean {n : ℕ} (x : X n) : euclideanToX (xToEuclidean x) = x := rfl

theorem xToEuclidean_euclideanToX {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    xToEuclidean (euclideanToX x) = x :=
  WithLp.toLp_ofLp 2 x

/-- **The measure-theoretic half of the bridge, and it is free.** Both spaces carry the Lebesgue
measure of `Fin n → ℝ`, so the re-norming is measure-preserving -- Mathlib's
`PiLp.volume_preserving_toLp`. This is why every `∫ ‖·‖²` transfers with no constant. -/
theorem xToEuclidean_measurePreserving (n : ℕ) :
    MeasurePreserving (xToEuclidean (n := n))
      (volume : Measure (X n)) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  PiLp.volume_preserving_toLp (Fin n)

/-- The `PiLp` continuous-linear-equiv `E ≃L[ℝ] X d`. Its coercion is `euclideanToX` and its
`symm`'s coercion is `xToEuclidean`, both by `rfl` -- so it *is* the identity on the shared
vector space, carrying the two equivalent norms. **The chain rule through it is what reconciles
`coordDerivX` with `coordDerivE`.** -/
noncomputable abbrev piLpCLE (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- **`M007.g` Lemma A -- the single delicate step of the whole seam.**
`∂_{x_j}(hE ∘ xToEuclidean) = (∂_{ξ_j} hE) ∘ xToEuclidean`.

Chain rule through `piLpCLE`, and the key computation is
`(piLpCLE d).symm (Pi.single j 1) = EuclideanSpace.single j 1` -- true by `rfl`, because the two
"single" vectors *are* the same element of `Fin d → ℝ`. Everything else in `M007.g` is
bookkeeping on top of this. -/
theorem coordDerivX_pullback (j : Fin d)
    {hE : EuclideanSpace ℝ (Fin d) → ℂ} (hdE : Differentiable ℝ hE) :
    coordDerivX j (fun x => hE (xToEuclidean x))
      = fun x => coordDerivE j hE (xToEuclidean x) := by
  funext x
  have hΦ : HasFDerivAt (fun y : (Fin d → ℝ) => xToEuclidean y)
      ((piLpCLE d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) x :=
    (piLpCLE d).symm.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => hE (xToEuclidean y))
      ((fderiv ℝ hE (xToEuclidean x)).comp
        ((piLpCLE d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))) x :=
    (hdE (xToEuclidean x)).hasFDerivAt.comp x hΦ
  rw [coordDerivX_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ hE (xToEuclidean x) ((piLpCLE d).symm (Pi.single j (1 : ℝ))) = _
  have hsingle : (piLpCLE d).symm (Pi.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := rfl
  rw [hsingle]; rfl

/-- **`M007.g` Lemma B.** Lemma A through an iterate; the intermediates stay differentiable
because `contDiff_iterate_coordDerivE_of_le` keeps them `C^1`.

Regime: every `d`, `j`, `m`, and `hE` of class `C^N` with `m ≤ N` -- **exactly the `m`
derivatives the identity mentions**, no Clairaut and so no budget slack. -/
theorem iterate_coordDerivX_pullback (j : Fin d) (m : ℕ) {N : ℕ}
    {hE : EuclideanSpace ℝ (Fin d) → ℂ} (hcE : ContDiff ℝ (N : WithTop ℕ∞) hE) (hN : m ≤ N) :
    (coordDerivX j)^[m] (fun x => hE (xToEuclidean x))
      = fun x => ((coordDerivE j)^[m] hE) (xToEuclidean x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      coordDerivX_pullback j
        ((contDiff_iterate_coordDerivE_of_le j m (n := 1) hcE (by omega)).differentiable
          (by norm_num)),
      Function.iterate_succ_apply']

/-- **`M007.g` Lemma C.** Lemma B through the `foldr`. **This step exists only because the two
multi-index derivatives were defined with the same fold**; if either had chosen a different
order the seam would need a genuine commutation argument here. -/
theorem foldr_coordDerivX_pullback (l : List (Fin d)) (α : Fin d → ℕ) {N : ℕ}
    {hE : EuclideanSpace ℝ (Fin d) → ℂ} (hcE : ContDiff ℝ (N : WithTop ℕ∞) hE)
    (hN : (l.map α).sum ≤ N) :
    l.foldr (fun j f => (coordDerivX j)^[α j] f) (fun x => hE (xToEuclidean x))
      = fun x => (l.foldr (fun j f => (coordDerivE j)^[α j] f) hE) (xToEuclidean x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hN
    rw [List.foldr_cons, ih (by omega),
      iterate_coordDerivX_pullback a (α a)
        (contDiff_foldDeriv_of_le t α (n := α a) hcE (by omega)) le_rfl,
      List.foldr_cons]

/-- **`M007.g`, the reconciliation.** `∂_x^α g = (∂_ξ^α gₑ) ∘ xToEuclidean` for `C^∞` `g`, where
`gₑ := g ∘ euclideanToX`. The precise `iteratedCoordDerivX ↔ iteratedCoordDerivE` identity, and
**the last place in the block where the `X d`/`E` distinction is visible.** -/
theorem iteratedCoordDerivX_eq_E (α : Fin d → ℕ) {N : ℕ} {g : X d → ℂ}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : (∑ i, α i) ≤ N) :
    iteratedCoordDerivX α g
      = fun x => iteratedCoordDerivE α (fun ξ => g (euclideanToX ξ)) (xToEuclidean x) := by
  have hgE : ContDiff ℝ (N : WithTop ℕ∞)
      (fun ξ : EuclideanSpace ℝ (Fin d) => g (euclideanToX ξ)) :=
    hg.comp (piLpCLE d).contDiff
  rw [iteratedCoordDerivX, iteratedCoordDerivE]
  exact foldr_coordDerivX_pullback (List.finRange d) α hgE (by rwa [← Fin.sum_univ_def])

/-- **`M007.g`, integral transfer.** `∫_{X d} ‖∂_x^α g‖² = ∫_E ‖∂_ξ^α gₑ‖²`: the reconciliation
plus measure-preservation. No constant, because the re-norming preserves Lebesgue measure. -/
theorem integral_normSq_iteratedCoordDerivX_eq_E (α : Fin d → ℕ) {N : ℕ} {g : X d → ℂ}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : (∑ i, α i) ≤ N) :
    ∫ η : X d, ‖iteratedCoordDerivX α g η‖ ^ 2
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖iteratedCoordDerivE α (fun ζ => g (euclideanToX ζ)) ξ‖ ^ 2 := by
  have hrec := iteratedCoordDerivX_eq_E α hg hN
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  calc ∫ η : X d, ‖iteratedCoordDerivX α g η‖ ^ 2
      = ∫ η : X d,
          ‖iteratedCoordDerivE α (fun ζ => g (euclideanToX ζ)) (xToEuclidean η)‖ ^ 2 := by
        simp only [hrec]
    _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖iteratedCoordDerivE α (fun ζ => g (euclideanToX ζ)) ξ‖ ^ 2 :=
        (xToEuclidean_measurePreserving d).integral_comp hemb
          (fun ξ => ‖iteratedCoordDerivE α (fun ζ => g (euclideanToX ζ)) ξ‖ ^ 2)

/-- **`M007.g`, norm bridge.** `CoordSobolev.etaSobolevNormSq q g` *is* the `E`-side radicand of
`norm_le_CqCore_sobolev` at `gₑ`. Termwise from the integral transfer. -/
theorem etaSobolevNormSq_eq_E (q : ℕ) {N : ℕ} {g : X d → ℂ}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : q ≤ N) :
    etaSobolevNormSq q g
      = ∑ α ∈ multiIndexLeDeg d q,
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            ‖iteratedCoordDerivE α (fun ζ => g (euclideanToX ζ)) ξ‖ ^ 2 := by
  rw [etaSobolevNormSq_def]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  rw [mem_multiIndexLeDeg] at hα
  exact integral_normSq_iteratedCoordDerivX_eq_E α hg (by omega)

/-- **The `X d` regularity bundle**, mirror of `S3RegE`: `C^{q+2}` plus `L¹`/`L²` of every
coordinate-iterated partial of order `≤ q`.

**This is the exact hypothesis `M008`/`M009` discharge for the Gaussian-convolution fibre**, and
it is the packet-facing predicate: consumers state their regularity here, never on `E`.

**The first clause is finite, deliberately.** It read `ContDiff ℝ ∞` until
`MATH-R9-limit-class-membership` item (a): that was strictly stronger than anything any consumer
uses, and it made the bundle *structurally unsatisfiable* at the `ε` limit, whose zeroth fibre's
`η`-derivatives are the retained velocity moments -- a range finite by design (`GATE P20-B`
branch (B-γ)), so no `C^∞` witness exists anywhere in the system. The differentiation range is
`q`, as the two `L^p` clauses say; the `+2` is Mathlib's Clairaut budget for the fold identity
the Fourier chain runs on (`FieldTrace.coordDerivE_iteratedCoordDerivE_of_le`, read at
`|β| + 1 ≤ q`), and is documented in `FiberSobolev/CoordDerivE.lean`. A regularized (`ε > 0`)
producer discharges it from `C^∞` by `CoordSobolev.contDiff_nat_of_infty`. -/
def S3RegX (q : ℕ) (g : X d → ℂ) : Prop :=
  ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) g
  ∧ (∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → Integrable (iteratedCoordDerivX β g))
  ∧ (∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → MemLp (iteratedCoordDerivX β g) 2)

/-- **`M007.g`, bundle transfer.** `S3RegX q g → S3RegE q gₑ`. `C^∞` by composition with the
smooth equivalence; `Integrable` and `MemLp` along the measure-preserving re-norming, in both
cases *via* the coordinate reconciliation -- which is why Lemma A had to come first. -/
theorem S3RegE_of_S3RegX (q : ℕ) {g : X d → ℂ} (hg : S3RegX q g) :
    S3RegE q (fun ξ => g (euclideanToX ξ)) := by
  have hgE : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞)
      (fun ξ : EuclideanSpace ℝ (Fin d) => g (euclideanToX ξ)) :=
    hg.1.comp (piLpCLE d).contDiff
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  refine ⟨hgE, ?_, ?_⟩
  · intro β hβ
    have hrec := iteratedCoordDerivX_eq_E β hg.1 (by omega)
    have hfun : (iteratedCoordDerivE β (fun ξ => g (euclideanToX ξ))) ∘ xToEuclidean
        = iteratedCoordDerivX β g := by
      funext x; simp only [Function.comp_apply, hrec]
    rw [← (xToEuclidean_measurePreserving d).integrable_comp_emb hemb
      (g := iteratedCoordDerivE β (fun ξ => g (euclideanToX ξ))), hfun]
    exact hg.2.1 β hβ
  · intro β hβ
    have hrec := iteratedCoordDerivX_eq_E β hg.1 (by omega)
    have haesm : AEStronglyMeasurable
        (iteratedCoordDerivE β (fun ξ => g (euclideanToX ξ))) volume :=
      (contDiff_iteratedCoordDerivE_of_le β (n := 0) hgE (by omega)).continuous.aestronglyMeasurable
    have hfun : (iteratedCoordDerivE β (fun ξ => g (euclideanToX ξ))) ∘ xToEuclidean
        = iteratedCoordDerivX β g := by
      funext x; simp only [Function.comp_apply, hrec]
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    have heq := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) haesm
      (xToEuclidean_measurePreserving d)
    rw [hfun] at heq
    rw [← heq]
    exact (hg.2.2 β hβ).eLpNorm_lt_top

/-- **`M007.g` deliverable (continuity).** `g` in the `X d` S3 bundle is continuous. -/
theorem sobolev_sup_embedding_continuous (q : ℕ) {g : X d → ℂ} (hg : S3RegX q g) :
    Continuous g :=
  hg.1.continuous

/-- **THE `M007` DELIVERABLE.** The S3 Sobolev sup-embedding `W^{q,2}(ℝ^d) ↪ C⁰_b` on the packet
surface: for `g` in the `X d` bundle and integer `q > d/2`,

    ∀ η, ‖g η‖ ≤ CqCore d q · etaSobolevNorm q g,      0 < CqCore d q  (`CqCore_pos`).

**Pointwise, not an `sSup`** -- deliberately, so that `M009` can evaluate it at the single point
`η = k·t`, which is exactly what `densityTrace` is. That choice is the reason `M007.e` was
routed through Fourier inversion rather than through an `L^∞` norm estimate. -/
theorem sobolev_sup_embedding (q : ℕ) (hq : d < 2 * q) {g : X d → ℂ} (hg : S3RegX q g)
    (η : X d) :
    ‖g η‖ ≤ CqCore d q * etaSobolevNorm q g := by
  have hgE := S3RegE_of_S3RegX q hg
  have hbound := norm_le_CqCore_sobolev q hq hgE (xToEuclidean η)
  rw [etaSobolevNorm_def, etaSobolevNormSq_eq_E q hg.1 (by omega)]
  exact hbound

end FieldTrace
