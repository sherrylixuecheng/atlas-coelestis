import Coelestis.Electromagnetism.BiotSavartNewtonPotential
import CoelestisShared.SquareBoundaryLoop
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# EL-17 · Stokes' theorem for a parametrized square and Ampère's law without `hStokes`

`magnetostatic_ampere_circulation_of_current` (`Electromagnetism.BiotSavartNewtonPotential`) still
assumes Stokes' identity `hStokes` for the curl of the Newton potential on the loop and the spanning
surface. Here Stokes' theorem is proved for the class of spanning surfaces used by
`magnetostaticFlux`: a C² map `Σ : ℝ × ℝ → Space 3` restricted to the unit square `[0,1]²`, whose
boundary loop is the image of the four edges, counterclockwise in the parameter plane
(`Coelestis.Shared.squareBoundaryLoop`). Within this class `hStokes` holds, so the Ampère
circulation law follows from the current alone (`hLoop` stays).

Setting and assumptions: `V : Space 3 → ℝ³` is C¹ on all of `Space 3`; `Σ` is C² on all of `ℝ²`
(only its values on `[0,1]²` enter; a C² map on the closed square extends). The surface need not
be embedded: self-intersections and degenerate points are allowed, as in the textbook
parametrized version.

**Proof sketch.** Pull the 1-form `ω x = ⟪V x, ·⟫` back to the square:
`P = ω(Σ)(∂ₛΣ)`, `Q = ω(Σ)(∂ₜΣ)`. Green's theorem on the square is Mathlib's divergence theorem
on a box (`integral2_divergence_prod_of_hasFDerivAt`, FTC + Fubini). The chain rule gives
`∂ₛQ - ∂ₜP = Dω(∂ₛΣ)(∂ₜΣ) - Dω(∂ₜΣ)(∂ₛΣ)`, the second-derivative terms cancelling by the
symmetry of `D²Σ` (C² is used here), and the antisymmetrised derivative of `ω` is
`⟪curl V, ∂ₛΣ × ∂ₜΣ⟫`. The four boundary terms of Green's theorem are the four edge integrals of
the boundary loop (`curveIntegral_trans`, `curveIntegral_symm`).

Not covered: surfaces that are only piecewise C² or C¹, general oriented surfaces with boundary
given otherwise than by one parametrized square, and loops not presented as such a boundary.

Catalogue id: EL-17. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space Matrix MeasureTheory Set Coelestis.Shared
open scoped InnerProductSpace unitInterval Interval

/-! ### Edge paths -/

private theorem curveIntegralFun_edgePath {c : ℝ → Space 3} (hc : Continuous c)
    (hd : Differentiable ℝ c) (ω : Space 3 → Space 3 →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ I) :
    curveIntegralFun ω (edgePath c hc) t = ω (c t) (deriv c t) := by
  have heq : EqOn (edgePath c hc).extend c I := fun s hs => by
    rw [Path.extend_apply _ hs]
    rfl
  rw [curveIntegralFun_def, heq ht, derivWithin_congr heq (heq ht),
    (hd t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]

private theorem curveIntegral_edgePath {c : ℝ → Space 3} (hc : Continuous c)
    (hd : Differentiable ℝ c) (ω : Space 3 → Space 3 →L[ℝ] ℝ) :
    curveIntegral ω (edgePath c hc) = ∫ t in (0 : ℝ)..1, ω (c t) (deriv c t) := by
  rw [curveIntegral_def]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact curveIntegralFun_edgePath hc hd ω ht

private theorem curveIntegrable_edgePath {c : ℝ → Space 3} (hc : Continuous c)
    (hc1 : ContDiff ℝ 1 c) {ω : Space 3 → Space 3 →L[ℝ] ℝ} (hω : Continuous ω) :
    CurveIntegrable ω (edgePath c hc) := by
  have hcont : Continuous fun t => ω (c t) (deriv c t) :=
    (hω.comp hc).clm_apply (hc1.continuous_deriv le_rfl)
  refine (intervalIntegrable_congr ?_).2 (hcont.intervalIntegrable 0 1)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  exact curveIntegralFun_edgePath hc (hc1.differentiable one_ne_zero) ω (Ioc_subset_Icc_self ht)

/-- The curve integral around the boundary loop is the signed sum of the four edge integrals. -/
private theorem curveIntegral_squareBoundaryLoop {surface : ℝ → ℝ → Space 3}
    (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2)
    {ω : Space 3 → Space 3 →L[ℝ] ℝ} (hω : Continuous ω) :
    curveIntegral ω (squareBoundaryLoop surface hSurf.continuous) =
      (∫ s in (0 : ℝ)..1, ω (surface s 0) (deriv (fun s => surface s 0) s)) +
      (∫ t in (0 : ℝ)..1, ω (surface 1 t) (deriv (fun t => surface 1 t) t)) -
      (∫ s in (0 : ℝ)..1, ω (surface s 1) (deriv (fun s => surface s 1) s)) -
      (∫ t in (0 : ℝ)..1, ω (surface 0 t) (deriv (fun t => surface 0 t) t)) := by
  have hh (c : ℝ) : ContDiff ℝ 1 fun s => surface s c :=
    (hSurf.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hv (c : ℝ) : ContDiff ℝ 1 fun t => surface c t :=
    (hSurf.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have i1 := curveIntegrable_edgePath (hh 0).continuous (hh 0) hω
  have i2 := curveIntegrable_edgePath (hv 1).continuous (hv 1) hω
  have i3 := curveIntegrable_symm.2 (curveIntegrable_edgePath (hh 1).continuous (hh 1) hω)
  have i4 := curveIntegrable_symm.2 (curveIntegrable_edgePath (hv 0).continuous (hv 0) hω)
  unfold squareBoundaryLoop
  rw [curveIntegral_trans ((i1.trans i2).trans i3) i4, curveIntegral_trans (i1.trans i2) i3,
    curveIntegral_trans i1 i2, curveIntegral_symm, curveIntegral_symm,
    curveIntegral_edgePath _ ((hh 0).differentiable one_ne_zero),
    curveIntegral_edgePath _ ((hv 1).differentiable one_ne_zero),
    curveIntegral_edgePath _ ((hh 1).differentiable one_ne_zero),
    curveIntegral_edgePath _ ((hv 0).differentiable one_ne_zero)]
  ring

/-! ### Green's theorem for the pulled-back 1-form -/

/-- The surface as a map on `ℝ × ℝ`. -/
private noncomputable def sqMap (surface : ℝ → ℝ → Space 3) (p : ℝ × ℝ) : Space 3 :=
  surface p.1 p.2

/-- `Q = ω(Σ)(∂ₜΣ)`. -/
private noncomputable def pullQ (ω : Space 3 → Space 3 →L[ℝ] ℝ) (surface : ℝ → ℝ → Space 3)
    (p : ℝ × ℝ) : ℝ :=
  ω (sqMap surface p) (fderiv ℝ (sqMap surface) p (0, 1))

/-- `-P = -ω(Σ)(∂ₛΣ)`. -/
private noncomputable def pullNegP (ω : Space 3 → Space 3 →L[ℝ] ℝ) (surface : ℝ → ℝ → Space 3)
    (p : ℝ × ℝ) : ℝ :=
  -ω (sqMap surface p) (fderiv ℝ (sqMap surface) p (1, 0))

private theorem partial_s {surface : ℝ → ℝ → Space 3} (hd : Differentiable ℝ (sqMap surface))
    (s t : ℝ) : deriv (fun u => surface u t) s = fderiv ℝ (sqMap surface) (s, t) (1, 0) := by
  have h := (hd (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact h.deriv

private theorem partial_t {surface : ℝ → ℝ → Space 3} (hd : Differentiable ℝ (sqMap surface))
    (s t : ℝ) : deriv (fun u => surface s u) t = fderiv ℝ (sqMap surface) (s, t) (0, 1) := by
  have h := (hd (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact h.deriv

/-- Chain rule and symmetry of `D²Σ`: `∂ₛQ - ∂ₜP = Dω(∂ₛΣ)(∂ₜΣ) - Dω(∂ₜΣ)(∂ₛΣ)`. -/
private theorem pull_curl {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 (sqMap surface))
    {ω : Space 3 → Space 3 →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (p : ℝ × ℝ) :
    fderiv ℝ (pullQ ω surface) p (1, 0) + fderiv ℝ (pullNegP ω surface) p (0, 1) =
      fderiv ℝ ω (sqMap surface p) (fderiv ℝ (sqMap surface) p (1, 0))
          (fderiv ℝ (sqMap surface) p (0, 1)) -
        fderiv ℝ ω (sqMap surface p) (fderiv ℝ (sqMap surface) p (0, 1))
          (fderiv ℝ (sqMap surface) p (1, 0)) := by
  have hΦd : Differentiable ℝ (sqMap surface) := hSurf.differentiable (by norm_num)
  have hDΦd : Differentiable ℝ (fderiv ℝ (sqMap surface)) :=
    (hSurf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hc : HasFDerivAt (fun q => ω (sqMap surface q))
      ((fderiv ℝ ω (sqMap surface p)).comp (fderiv ℝ (sqMap surface) p)) p :=
    ((hω.differentiable one_ne_zero) (sqMap surface p)).hasFDerivAt.comp p (hΦd p).hasFDerivAt
  have hB (v : ℝ × ℝ) := (hDΦd p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hQ := hc.clm_apply (hB (0, 1))
  have hP := (hc.clm_apply (hB (1, 0))).neg
  have hsym := (hSurf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  rw [show fderiv ℝ (pullQ ω surface) p = _ from hQ.fderiv,
    show fderiv ℝ (pullNegP ω surface) p = _ from hP.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.neg_apply, ContinuousLinearMap.comp_zero, zero_add]
  rw [hsym (1, 0) (0, 1)]
  ring

/-- Stokes' theorem for a C¹ 1-form on a C² parametrized square, with the curl term written as the
antisymmetrised derivative of the 1-form. -/
private theorem stokes_square_oneForm {surface : ℝ → ℝ → Space 3}
    (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2)
    {ω : Space 3 → Space 3 →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) :
    curveIntegral ω (squareBoundaryLoop surface hSurf.continuous) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (fderiv ℝ ω (surface s t) (fderiv ℝ (fun u => surface u t) s 1)
            (fderiv ℝ (surface s) t 1) -
          fderiv ℝ ω (surface s t) (fderiv ℝ (surface s) t 1)
            (fderiv ℝ (fun u => surface u t) s 1)) := by
  have hΦ : ContDiff ℝ 2 (sqMap surface) := hSurf
  have hΦd : Differentiable ℝ (sqMap surface) := hΦ.differentiable (by norm_num)
  have hD1 : ContDiff ℝ 1 fun p => fderiv ℝ (sqMap surface) p := hΦ.fderiv_right (by norm_num)
  have hc1 : ContDiff ℝ 1 fun p => ω (sqMap surface p) := hω.comp (hΦ.of_le (by norm_num))
  have hQ : ContDiff ℝ 1 (pullQ ω surface) := hc1.clm_apply (hD1.clm_apply contDiff_const)
  have hP : ContDiff ℝ 1 (pullNegP ω surface) := (hc1.clm_apply (hD1.clm_apply contDiff_const)).neg
  have hInt : IntegrableOn (fun x => fderiv ℝ (pullQ ω surface) x (1, 0) +
      fderiv ℝ (pullNegP ω surface) x (0, 1)) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) :=
    (((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)
  have hG := integral2_divergence_prod_of_hasFDerivAt (pullQ ω surface) (pullNegP ω surface)
    (fderiv ℝ (pullQ ω surface)) (fderiv ℝ (pullNegP ω surface)) 0 0 1 1
    hQ.continuous.continuousOn hP.continuous.continuousOn
    (fun x _ => ((hQ.differentiable one_ne_zero) x).hasFDerivAt)
    (fun x _ => ((hP.differentiable one_ne_zero) x).hasFDerivAt) hInt
  rw [curveIntegral_squareBoundaryLoop hSurf hω.continuous]
  have hrhs : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (fderiv ℝ ω (surface s t) (fderiv ℝ (fun u => surface u t) s 1)
            (fderiv ℝ (surface s) t 1) -
          fderiv ℝ ω (surface s t) (fderiv ℝ (surface s) t 1)
            (fderiv ℝ (fun u => surface u t) s 1))) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        fderiv ℝ (pullQ ω surface) (s, t) (1, 0) + fderiv ℝ (pullNegP ω surface) (s, t) (0, 1) := by
    refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
    rw [pull_curl hΦ hω (s, t)]
    have hs := partial_s hΦd s t
    have ht := partial_t hΦd s t
    simp only [_root_.deriv] at hs ht
    simp only [hs, ht]
    rfl
  rw [hrhs, hG]
  simp only [pullQ, pullNegP, intervalIntegral.integral_neg, ← partial_s hΦd, ← partial_t hΦd]
  simp only [sqMap]
  ring

/-! ### The curl of a vector field as an antisymmetrised derivative -/

/-- `v ↦ ⟪v, ·⟫` from `ℝ³` to linear forms on `Space 3`. -/
private noncomputable def oneFormCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space 3 →L[ℝ] ℝ :=
  (innerSL ℝ : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ).comp
    ((Space.basis (d := 3)).repr.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space 3)

private theorem oneForm_eq (V : Space 3 → EuclideanSpace ℝ (Fin 3)) :
    (fun x => innerSL ℝ (Space.mk (V x).ofLp)) = fun x => oneFormCLM (V x) :=
  rfl

private theorem fderiv_oneForm_antisymm {V : Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hV : Differentiable ℝ V) (x u w : Space 3) :
    fderiv ℝ (fun y => innerSL ℝ (Space.mk (V y).ofLp)) x u w -
        fderiv ℝ (fun y => innerSL ℝ (Space.mk (V y).ofLp)) x w u =
      ⟪(∇ ⨯ V) x, WithLp.toLp 2 (u.val ⨯₃ w.val)⟫_ℝ := by
  have hD : fderiv ℝ (fun y => innerSL ℝ (Space.mk (V y).ofLp)) x =
      oneFormCLM.comp (fderiv ℝ V x) := by
    rw [oneForm_eq]
    exact (oneFormCLM.hasFDerivAt.comp x (hV x).hasFDerivAt).fderiv
  have happ (a b : Space 3) : fderiv ℝ (fun y => innerSL ℝ (Space.mk (V y).ofLp)) x a b =
      ∑ i, (∑ j, a j * (∂[j] V x) i) * b i := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_eq_sum_deriv]
    simp [oneFormCLM, Space.inner_eq_sum, Fin.sum_univ_three]
    ring
  rw [happ, happ]
  simp only [curl, deriv_euclid hV]
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
  ring

/-- A C² vector field has a C¹ curl. -/
private theorem curl_contDiff_one {A : Space 3 → EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ 2 A) :
    ContDiff ℝ 1 (∇ ⨯ A) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hd (k j : Fin 3) : ContDiff ℝ 1 (∂[j] (fun x => A x k)) :=
    ((contDiff_euclidean.1 hA k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hd _ _).sub (hd _ _)

/-! ### Main results -/

/-- Stokes' theorem for a C² parametrized square: the circulation of a C¹ field `V` around the
boundary loop of `Σ : [0,1]² → Space 3` equals the flux of `curl V` through `Σ` with normal
`∂ₛΣ × ∂ₜΣ`. -/
theorem stokes_parametrizedSquare {V : Space 3 → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ 1 V)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (V x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      magnetostaticFlux (∇ ⨯ V) surface := by
  have hω : ContDiff ℝ 1 fun x => innerSL ℝ (Space.mk (V x).ofLp) := by
    rw [oneForm_eq]
    exact oneFormCLM.contDiff.comp hV
  rw [stokes_square_oneForm hSurf hω]
  unfold magnetostaticFlux
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  exact fderiv_oneForm_antisymm (hV.differentiable one_ne_zero) _ _ _

/-- Ampère's circulation law for the Biot–Savart field of a steady current (C², divergence-free,
vanishing outside a compact set `K`) around the boundary loop of a C² parametrized square lying
outside `K`. No Stokes hypothesis remains. -/
theorem magnetostatic_ampere_circulation_of_current_square (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2)
    (hLoop : ∀ t : unitInterval, squareBoundaryLoop surface hSurf.continuous t ∉ K) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      μ₀ * magnetostaticFlux J surface :=
  magnetostatic_ampere_circulation_of_current μ₀ hK hJ hJ_support hDiv _ surface hLoop
    (stokes_parametrizedSquare
      (curl_contDiff_one (magnetostaticPotential_contDiff_of_current μ₀ hK hJ hJ_support)) hSurf)

end Coelestis.Electromagnetism
