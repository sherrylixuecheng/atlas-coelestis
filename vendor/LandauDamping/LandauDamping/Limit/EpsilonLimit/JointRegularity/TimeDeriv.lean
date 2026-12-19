import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsLimit
import LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv

/-!
# R8 Stage 2h — the reconstruction is `C¹` in `(t, x, v)` **jointly**

With `JointRegularity/RhsClass.lean`'s bound in hand, the time direction of the classical
reconstruction costs no further estimate: `∂_t â₀` lies in the *same* joint Gevrey decay class as
`â₀`, so the two interchanges the blueprint's Checkpoint 2 needs — termwise differentiation of the
lattice series and differentiation under the velocity integral — run against majorants of exactly
the shape Stage 1 already produces.

## Why the derivative is taken jointly and not slot by slot

Separate differentiability in `t` and in `(x, v)` would **not** give `C¹_{t,x,v}`: a function can
have every partial derivative at a point and fail to be differentiable there.  So the whole
construction below is carried out in the single variable `p = (t, x, v)`:

* the lattice series is differentiated jointly in `(t, z)` by
  `hasFDerivAt_tsum_of_isPreconnected` on the **open, preconnected** set `(0,T) × T^d`, against the
  summable majorant `latticeTermBound + latticeTermFDerivBound` — the first summand paying for the
  time slot (through the equation `∂_t â₀ = unregProfileRhs` and its new bound) and the second for
  the position slot (through `ik`, exactly as in `ProfileDeriv.lean`);
* the velocity integral is then differentiated jointly in `(t, x, v)` by
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` on the same open set, against
  `timeDerivBound`, which is `SpaceDeriv.lean`'s `derivBound` plus one more copy of the
  zeroth velocity moment for the time slot.

The open interval is not cosmetic: `hasDerivAt_limitCoeffRep` is a *two-sided* derivative statement
and is available only on `(0,T)`, because `limitCoeffRep` is totalized by zero off the horizon
(see `PointwiseEquation.lean`'s "The interval, disclosed").

## One rate for two fields

`â₀(t)` and `∂_t â₀(t)` come with different Gevrey pairs — `(gevreySupConst d P 0 M, λ†(T))` and
`(limitRhsConst, limitRhsRate)`.  `HasMixedGevreyDecay.mono` puts both at the common pair
`(max C C′, min λ λ′)`, after which every majorant below mentions a single `(C, λ)`.  Weakening is
free here: every use is an upper bound.

Interval and regime: `t ∈ (0, T)`, every position, every velocity.  Gevrey order `P.s ∈ (1/3,1)`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Weakening a decay class -/

/-- **The decay class is monotone**: a larger amplitude and a smaller rate. -/
theorem HasMixedGevreyDecay.mono {a : MixedCoeffField d d} {C lam s C' lam' : ℝ}
    (h : HasMixedGevreyDecay a C lam s) (hC : C ≤ C') (hlam' : 0 < lam') (hle : lam' ≤ lam) :
    HasMixedGevreyDecay a C' lam' s where
  lam_pos := hlam'
  s_pos := h.s_pos
  fiber_cont := h.fiber_cont
  norm_le := fun k eta => by
    have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ s :=
      (Real.rpow_pos_of_pos (mixedBracket_pos k eta) s).le
    have hexp : Real.exp (-(lam * mixedBracket k eta ^ s))
        ≤ Real.exp (-(lam' * mixedBracket k eta ^ s)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hle hbr
      linarith
    calc ‖a k eta‖ ≤ C * Real.exp (-(lam * mixedBracket k eta ^ s)) := h.norm_le k eta
      _ ≤ C * Real.exp (-(lam' * mixedBracket k eta ^ s)) :=
          mul_le_mul_of_nonneg_left hexp h.const_nonneg
      _ ≤ C' * Real.exp (-(lam' * mixedBracket k eta ^ s)) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

/-! ## The three coordinate projections of `ℝ × (T^d × ℝ^d)` -/

/-- The `(time, position)` projection of the full variable, as a continuous linear map. -/
def timeSpaceProj (d : ℕ) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × X d) :=
  (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).prod
    ((ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.snd ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))))

@[simp] theorem timeSpaceProj_apply (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    timeSpaceProj d p = (p.1, p.2.1) := rfl

/-- The velocity projection of the full variable. -/
def velProj (d : ℕ) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))).comp
    (ContinuousLinearMap.snd ℝ ℝ (X d × EuclideanSpace ℝ (Fin d)))

@[simp] theorem velProj_apply (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    velProj d p = p.2.2 := rfl

theorem norm_timeSpaceProj_le : ‖timeSpaceProj d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, timeSpaceProj_apply, Prod.norm_def, Prod.norm_def]
  refine max_le (le_max_left _ _) ?_
  exact le_trans (le_max_left ‖p.2.1‖ ‖p.2.2‖)
    (le_trans (le_max_right ‖p.1‖ ‖p.2‖) (le_of_eq rfl))

theorem norm_velProj_le : ‖velProj d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, velProj_apply, Prod.norm_def]
  exact le_trans (le_max_right ‖p.2.1‖ ‖p.2.2‖) (le_max_right ‖p.1‖ ‖p.2‖)

/-! ## The joint `(t, z)` derivative of the lattice series -/

/-- **The `(t, z)`-derivative of one term of the lattice series.**

Leibniz on `A(t,k,η)·e_k(z)`: the time slot differentiates the coefficient, whose derivative is the
right-hand side `R` of the profile equation, and the position slot differentiates the character,
pulling down `ik`. -/
def latticeProdTermFDeriv (A R : ℝ → MixedCoeffField d d) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (q : ℝ × X d) : (ℝ × X d) →L[ℝ] ℂ :=
  A q.1 k eta • ((fourierModeFDeriv k q.2).comp (ContinuousLinearMap.snd ℝ ℝ (X d)))
    + fourierMode k q.2 • ((ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight (R q.1 k eta))

/-- The `(t, z)`-free majorant of the differentiated term: the position slot's
`latticeTermFDerivBound` plus the time slot's `latticeTermBound`, both at one common Gevrey pair. -/
def latticeProdTermBound (C lam s : ℝ) (d : ℕ) (k : LatticeVec d) : ℝ :=
  latticeTermFDerivBound C lam s d k + latticeTermBound C lam s d k

theorem summable_latticeProdTermBound {C lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    Summable (latticeProdTermBound C lam s d) := by
  have h1 : Summable (latticeTermFDerivBound C lam s d) :=
    summable_latticeTermFDerivBound_of_pos hlam hs C
  have h2 : Summable (latticeTermBound C lam s d) := by
    have hlam2 : (0 : ℝ) < lam / 2 := by linarith
    exact (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 hs).mul_left _
  exact h1.add h2

/-- **The differentiated term obeys the majorant**, uniformly in the time, the position and the
velocity frequency — provided both the field and the equation's right-hand side lie in the *same*
decay class, which is what `HasMixedGevreyDecay.mono` arranges. -/
theorem norm_latticeProdTermFDeriv_le {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) {q : ℝ × X d} (hq : q.1 ∈ S) :
    ‖latticeProdTermFDeriv A R k eta q‖ ≤ latticeProdTermBound C lam s d k := by
  have hA := hdec q.1 hq
  have hR := hdecR q.1 hq
  have hsnd := ContinuousLinearMap.norm_snd_le ℝ ℝ (X d)
  have hfst := ContinuousLinearMap.norm_fst_le ℝ ℝ (X d)
  have h1 : ‖A q.1 k eta • ((fourierModeFDeriv k q.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (X d)))‖
      ≤ latticeTermFDerivBound C lam s d k := by
    rw [norm_smul]
    refine le_trans ?_ (hA.norm_latticeTermFDeriv_le q.2 eta k)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fourierModeFDeriv k q.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ (X d)‖
        ≤ ‖fourierModeFDeriv k q.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)
      _ = ‖fourierModeFDeriv k q.2‖ := mul_one _
  have h2 : ‖fourierMode k q.2 • ((ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight
        (R q.1 k eta))‖
      ≤ latticeTermBound C lam s d k := by
    refine le_trans ?_ (hR.norm_latticeTerm_le q.2 eta k)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_mul]
    have hstep : ‖fourierMode k q.2‖
          * (‖ContinuousLinearMap.fst ℝ ℝ (X d)‖ * ‖R q.1 k eta‖)
        ≤ ‖fourierMode k q.2‖ * (1 * ‖R q.1 k eta‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hfst (norm_nonneg _)
    calc ‖fourierMode k q.2‖ * (‖ContinuousLinearMap.fst ℝ ℝ (X d)‖ * ‖R q.1 k eta‖)
        ≤ ‖fourierMode k q.2‖ * (1 * ‖R q.1 k eta‖) := hstep
      _ = ‖R q.1 k eta‖ * ‖fourierMode k q.2‖ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [latticeProdTermBound]
  exact add_le_add h1 h2

/-- **The lattice series is differentiable in `(t, z)` jointly**, with the termwise derivative.

The `tsum` is the definition, so no splitting of the series into a time part and a position part is
ever performed; `hasFDerivAt_tsum_of_isPreconnected` needs only the summable majorant and one point
of convergence. -/
def latticeProfileProdFDeriv (A R : ℝ → MixedCoeffField d d) (q : ℝ × X d)
    (eta : EuclideanSpace ℝ (Fin d)) : (ℝ × X d) →L[ℝ] ℂ :=
  ∑' k : LatticeVec d, latticeProdTermFDeriv A R k eta q

theorem hasFDerivAt_latticeProfile_prod {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hS' : IsPreconnected S)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (heq : ∀ t ∈ S, ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r => A r k xi) (R t k xi) t)
    (hlam : 0 < lam) (hs : 0 < s)
    (eta : EuclideanSpace ℝ (Fin d)) {q : ℝ × X d}
    (hq : q ∈ S ×ˢ (Set.univ : Set (X d))) :
    HasFDerivAt (fun r : ℝ × X d => latticeProfile (A r.1) r.2 eta)
      (latticeProfileProdFDeriv A R q eta) q := by
  have hopen : IsOpen (S ×ˢ (Set.univ : Set (X d))) := hS.prod isOpen_univ
  have hconn : IsPreconnected (S ×ˢ (Set.univ : Set (X d))) := hS'.prod isPreconnected_univ
  refine hasFDerivAt_tsum_of_isPreconnected
    (u := latticeProdTermBound C lam s d)
    (f := fun (k : LatticeVec d) (r : ℝ × X d) => A r.1 k eta * fourierMode k r.2)
    (f' := fun (k : LatticeVec d) (r : ℝ × X d) => latticeProdTermFDeriv A R k eta r)
    (summable_latticeProdTermBound hlam hs) hopen hconn ?_ ?_ hq ?_ hq
  · intro k r hr
    have h1 : HasFDerivAt (fun r' : ℝ × X d => A r'.1 k eta)
        ((ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight (R r.1 k eta)) r := by
      have hd := (heq r.1 hr.1 k eta).hasFDerivAt
      have hcomp := hd.comp r (ContinuousLinearMap.fst ℝ ℝ (X d)).hasFDerivAt
      have hEq : (ContinuousLinearMap.toSpanSingleton ℝ (R r.1 k eta)).comp
            (ContinuousLinearMap.fst ℝ ℝ (X d))
          = (ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight (R r.1 k eta) := by
        refine ContinuousLinearMap.ext fun p => ?_
        simp [ContinuousLinearMap.toSpanSingleton_apply]
      rw [hEq] at hcomp
      exact hcomp
    have h2 : HasFDerivAt (fun r' : ℝ × X d => fourierMode k r'.2)
        ((fourierModeFDeriv k r.2).comp (ContinuousLinearMap.snd ℝ ℝ (X d))) r :=
      (hasFDerivAt_fourierMode' k r.2).comp r
        (ContinuousLinearMap.snd ℝ ℝ (X d)).hasFDerivAt
    exact h1.mul h2
  · intro k r hr
    exact norm_latticeProdTermFDeriv_le hdec hdecR k eta hr.1
  · exact (hdec q.1 hq.1).summable_latticeTerm q.2 eta

/-! ## The differentiated series inherits the velocity-frequency decay -/

/-- The total mass of the `(t, z)`-differentiated majorant. -/
def latticeProdFDerivConst (C lam s : ℝ) (d : ℕ) : ℝ :=
  latticeProfileFDerivConst C lam s d + latticeProfileConst C lam s d

/-- The differentiated term, with the velocity-frequency factor kept.  Same two estimates as
`norm_latticeProdTermFDeriv_le`, run off `norm_le_split` instead of the `η`-discarded form. -/
theorem norm_latticeProdTermFDeriv_le_jbr {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) {q : ℝ × X d} (hq : q.1 ∈ S) :
    ‖latticeProdTermFDeriv A R k eta q‖
      ≤ latticeProdTermBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
  have hA := hdec q.1 hq
  have hR := hdecR q.1 hq
  have hC0 := hA.const_nonneg
  have hsnd := ContinuousLinearMap.norm_snd_le ℝ ℝ (X d)
  have hfst := ContinuousLinearMap.norm_fst_le ℝ ℝ (X d)
  have h1 : ‖A q.1 k eta • ((fourierModeFDeriv k q.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (X d)))‖
      ≤ latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    rw [norm_smul]
    have hop : ‖(fourierModeFDeriv k q.2).comp (ContinuousLinearMap.snd ℝ ℝ (X d))‖
        ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖fourierModeFDeriv k q.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ (X d)‖
          ≤ ‖fourierModeFDeriv k q.2‖ * 1 :=
            mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)
        _ = ‖fourierModeFDeriv k q.2‖ := mul_one _
        _ ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) :=
            norm_fourierModeFDeriv_le k q.2
    calc ‖A q.1 k eta‖ * ‖(fourierModeFDeriv k q.2).comp (ContinuousLinearMap.snd ℝ ℝ (X d))‖
        ≤ (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
              * Real.exp (-(lam / 2 * jbr eta ^ s))))
            * (fourierModeNormalization d * (Cdim d * latticeNorm k)) :=
          mul_le_mul (hA.norm_le_split k eta) hop (norm_nonneg _)
            (mul_nonneg hC0 (by positivity))
      _ = latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
          rw [latticeTermFDerivBound]; ring
  have h2 : ‖fourierMode k q.2 • ((ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight
        (R q.1 k eta))‖
      ≤ latticeTermBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_fourierMode]
    have hstep : fourierModeNormalization d
          * (‖ContinuousLinearMap.fst ℝ ℝ (X d)‖ * ‖R q.1 k eta‖)
        ≤ fourierModeNormalization d
          * (1 * (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
              * Real.exp (-(lam / 2 * jbr eta ^ s))))) := by
      refine mul_le_mul_of_nonneg_left ?_ (fourierModeNormalization_nonneg d)
      exact mul_le_mul hfst (hR.norm_le_split k eta) (norm_nonneg _) zero_le_one
    calc fourierModeNormalization d * (‖ContinuousLinearMap.fst ℝ ℝ (X d)‖ * ‖R q.1 k eta‖)
        ≤ fourierModeNormalization d
            * (1 * (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
                * Real.exp (-(lam / 2 * jbr eta ^ s))))) := hstep
      _ = latticeTermBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
          rw [latticeTermBound]; ring
  refine (norm_add_le _ _).trans ?_
  rw [latticeProdTermBound]
  calc ‖A q.1 k eta • ((fourierModeFDeriv k q.2).comp (ContinuousLinearMap.snd ℝ ℝ (X d)))‖
        + ‖fourierMode k q.2 • ((ContinuousLinearMap.fst ℝ ℝ (X d)).smulRight (R q.1 k eta))‖
      ≤ latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s))
          + latticeTermBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) :=
        add_le_add h1 h2
    _ = (latticeTermFDerivBound C lam s d k + latticeTermBound C lam s d k)
          * Real.exp (-(lam / 2 * jbr eta ^ s)) := by ring

/-- **The `(t, z)`-differentiated series decays in the velocity frequency** at the same Gevrey
rate as the series itself, with the two lattice constants added. -/
theorem norm_latticeProfileProdFDeriv_le {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s) (hlam : 0 < lam) (hs : 0 < s)
    {q : ℝ × X d} (hq : q.1 ∈ S) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖latticeProfileProdFDeriv A R q eta‖
      ≤ latticeProdFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
  have hsumB : Summable (latticeProdTermBound C lam s d) :=
    summable_latticeProdTermBound (d := d) hlam hs
  have hsumN : Summable (fun k : LatticeVec d => ‖latticeProdTermFDeriv A R k eta q‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_latticeProdTermFDeriv_le hdec hdecR k eta hq) hsumB
  have hmassF : ∑' k : LatticeVec d, latticeTermFDerivBound C lam s d k
      = latticeProfileFDerivConst C lam s d := rfl
  have hmass : ∑' k : LatticeVec d, latticeProdTermBound C lam s d k
      = latticeProdFDerivConst C lam s d := by
    have h1 : Summable (latticeTermFDerivBound C lam s d) :=
      summable_latticeTermFDerivBound_of_pos hlam hs C
    have hlam2 : (0 : ℝ) < lam / 2 := by linarith
    have h2 : Summable (latticeTermBound C lam s d) :=
      (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 hs).mul_left _
    have hsplit : ∑' k : LatticeVec d, latticeProdTermBound C lam s d k
        = (∑' k : LatticeVec d, latticeTermFDerivBound C lam s d k)
          + ∑' k : LatticeVec d, latticeTermBound C lam s d k := by
      rw [← Summable.tsum_add h1 h2]
      exact tsum_congr fun k => rfl
    have hmassB : ∑' k : LatticeVec d, latticeTermBound C lam s d k
        = latticeProfileConst C lam s d := by
      have hterm : ∀ k : LatticeVec d, latticeTermBound C lam s d k
          = fourierModeNormalization d * C
            * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := fun k => rfl
      rw [tsum_congr hterm, tsum_mul_left]
      rfl
    rw [hsplit, hmassF, hmassB, latticeProdFDerivConst]
  calc ‖latticeProfileProdFDeriv A R q eta‖
      ≤ ∑' k : LatticeVec d, ‖latticeProdTermFDeriv A R k eta q‖ :=
        norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' k : LatticeVec d,
          latticeProdTermBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) :=
        hsumN.tsum_le_tsum (fun k => norm_latticeProdTermFDeriv_le_jbr hdec hdecR k eta hq)
          (hsumB.mul_right _)
    _ = latticeProdFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
        rw [tsum_mul_right, hmass]

/-- The differentiated series is continuous in the velocity frequency — the measurability input of
the parametric-integral step. -/
theorem continuous_latticeProfileProdFDeriv_freq {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s) (hlam : 0 < lam) (hs : 0 < s)
    {q : ℝ × X d} (hq : q.1 ∈ S) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfileProdFDeriv A R q eta) := by
  refine continuous_tsum (fun k => ?_) (summable_latticeProdTermBound (d := d) hlam hs)
    (fun k eta => norm_latticeProdTermFDeriv_le hdec hdecR k eta hq)
  refine Continuous.add ?_ ?_
  · exact ((hdec q.1 hq).fiber_cont k).smul continuous_const
  · refine (continuous_const (y := fourierMode k q.2)).smul ?_
    exact (StrongDual.smulRightL ℝ (ℝ × X d) ℂ
      (ContinuousLinearMap.fst ℝ ℝ (X d))).continuous.comp ((hdecR q.1 hq).fiber_cont k)

/-! ## The joint derivative of the inversion's integrand -/

/-- **The joint `(t, x, v)`-derivative of the integrand of the velocity inversion**, by Leibniz:
the differentiated lattice series on the `(t, z)` slots and the velocity multiplier `iη` on the
velocity slot. -/
def profileIntegrandProdFDeriv (A R : ℝ → MixedCoeffField d d)
    (eta : EuclideanSpace ℝ (Fin d)) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  latticeProfile (A p.1) p.2.1 eta •
      ((velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)).comp (velProj d))
    + velocityMode eta p.2.2 •
      ((latticeProfileProdFDeriv A R (p.1, p.2.1) eta).comp (timeSpaceProj d))

/-- The `(t, x, v)`-free majorant of the jointly differentiated integrand: `SpaceDeriv.lean`'s
`derivBound` with the lattice constant enlarged by the time slot's copy. -/
def timeDerivBound (C lam s : ℝ) (d : ℕ) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (latticeProfileConst C lam s d * ‖eta‖ + latticeProdFDerivConst C lam s d) *
    Real.exp (-(lam / 2 * jbr eta ^ s))

theorem integrable_timeDerivBound {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (C : ℝ) :
    Integrable (timeDerivBound C lam s d) volume := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  have h1 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d * (‖eta‖ ^ 1 * Real.exp (-(lam / 2 * jbr eta ^ s)))) volume :=
    (integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d) hlam2 hs 1).const_mul _
  have h0 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProdFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    (integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 hs).const_mul _
  refine (h1.add h0).congr (Filter.Eventually.of_forall fun eta => ?_)
  simp only [Pi.add_apply, timeDerivBound, pow_one]
  ring

/-- **The integrand is differentiable in `(t, x, v)` jointly.**  Both factors are compositions with
continuous linear projections, so `HasFDerivAt.mul` assembles the two landed pieces. -/
theorem hasFDerivAt_profileIntegrand_prod {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hS' : IsPreconnected S)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (heq : ∀ t ∈ S, ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r => A r k xi) (R t k xi) t)
    (hlam : 0 < lam) (hs : 0 < s)
    (eta : EuclideanSpace ℝ (Fin d)) {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ S) :
    HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        latticeProfile (A r.1) r.2.1 eta * velocityMode eta r.2.2)
      (profileIntegrandProdFDeriv A R eta p) p := by
  have hinner : HasFDerivAt (fun r : ℝ × X d => latticeProfile (A r.1) r.2 eta)
      (latticeProfileProdFDeriv A R (p.1, p.2.1) eta) (timeSpaceProj d p) :=
    hasFDerivAt_latticeProfile_prod hS hS' hdec hdecR heq hlam hs eta
      (q := (p.1, p.2.1)) ⟨hp, Set.mem_univ _⟩
  have h1 : HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      latticeProfile (A r.1) r.2.1 eta)
      ((latticeProfileProdFDeriv A R (p.1, p.2.1) eta).comp (timeSpaceProj d)) p := by
    have hcomp := hinner.comp p (timeSpaceProj d).hasFDerivAt
    exact hcomp
  have hinner2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => velocityMode eta w)
      (velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)) (velProj d p) :=
    hasFDerivAt_velocityMode eta p.2.2
  have h2 : HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      velocityMode eta r.2.2)
      ((velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)).comp (velProj d)) p := by
    have hcomp := hinner2.comp p (velProj d).hasFDerivAt
    exact hcomp
  exact h1.mul h2

/-- The jointly differentiated integrand obeys the `(t, x, v)`-free majorant. -/
theorem norm_profileIntegrandProdFDeriv_le {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s) (hlam : 0 < lam) (hs : 0 < s)
    (eta : EuclideanSpace ℝ (Fin d)) {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ S) :
    ‖profileIntegrandProdFDeriv A R eta p‖ ≤ timeDerivBound C lam s d eta := by
  have hvel : ‖(velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)).comp (velProj d)‖
      ≤ ‖eta‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)‖ * ‖velProj d‖
        ≤ ‖eta‖ * 1 :=
          mul_le_mul (norm_velocityModeFDeriv_le eta p.2.2) norm_velProj_le
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖eta‖ := mul_one _
  have hpos : ‖(latticeProfileProdFDeriv A R (p.1, p.2.1) eta).comp (timeSpaceProj d)‖
      ≤ ‖latticeProfileProdFDeriv A R (p.1, p.2.1) eta‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖latticeProfileProdFDeriv A R (p.1, p.2.1) eta‖ * ‖timeSpaceProj d‖
        ≤ ‖latticeProfileProdFDeriv A R (p.1, p.2.1) eta‖ * 1 :=
          mul_le_mul_of_nonneg_left norm_timeSpaceProj_le (norm_nonneg _)
      _ = ‖latticeProfileProdFDeriv A R (p.1, p.2.1) eta‖ := mul_one _
  have hP := (hdec p.1 hp).norm_latticeProfile_le p.2.1 eta
  have hDP := norm_latticeProfileProdFDeriv_le hdec hdecR hlam hs (q := (p.1, p.2.1)) hp eta
  have hstep : ‖profileIntegrandProdFDeriv A R eta p‖
      ≤ ‖latticeProfile (A p.1) p.2.1 eta‖ * ‖eta‖
          + ‖latticeProfileProdFDeriv A R (p.1, p.2.1) eta‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_velocityMode, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hvel (norm_nonneg _)) hpos
  refine hstep.trans ?_
  have h1 : ‖latticeProfile (A p.1) p.2.1 eta‖ * ‖eta‖
      ≤ latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) * ‖eta‖ :=
    mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  rw [timeDerivBound]
  nlinarith [hDP, h1]

/-- The jointly differentiated integrand is continuous in the velocity frequency — the
measurability input of the parametric-integral theorem. -/
theorem continuous_profileIntegrandProdFDeriv_freq {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s) (hlam : 0 < lam) (hs : 0 < s)
    {p : ℝ × X d × EuclideanSpace ℝ (Fin d)} (hp : p.1 ∈ S) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      profileIntegrandProdFDeriv A R eta p) := by
  have hvm : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => velocityMode eta p.2.2) :=
    continuous_velocityMode_freq p.2.2
  have h1 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile (A p.1) p.2.1 eta •
        ((velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)).comp (velProj d))) := by
    refine ((hdec p.1 hp).continuous_latticeProfile_freq p.2.1).smul ?_
    have hI : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => Complex.I • velocityInnerCLM eta) :=
      (continuous_const (y := Complex.I)).smul continuous_velocityInnerCLM
    exact (hvm.smul hI).clm_comp continuous_const
  have h2 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      velocityMode eta p.2.2 •
        ((latticeProfileProdFDeriv A R (p.1, p.2.1) eta).comp (timeSpaceProj d))) :=
    hvm.smul ((continuous_latticeProfileProdFDeriv_freq hdec hdecR hlam hs
      (q := (p.1, p.2.1)) hp).clm_comp continuous_const)
  exact h1.add h2

/-! ## The joint derivative of the reconstruction -/

/-- **The joint `(t, x, v)`-derivative of the reconstruction**: the inversion of the jointly
differentiated integrand, at the same `(2π)^{-d}` normalization. -/
def reconstructionProdFDeriv (A R : ℝ → MixedCoeffField d d)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  (velocitySynthesisNormalization d : ℂ) •
    ∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandProdFDeriv A R eta p

/-- **Blueprint Checkpoint 2, in full: `F` is Fréchet differentiable in `(t, x, v)` jointly.**

Differentiation under the velocity integral, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, on
the open set `S × T^d × ℝ^d` and against the `(t,x,v)`-free majorant `timeDerivBound`.  The `∂_t`
slot is carried by the equation hypothesis `heq` together with the decay hypothesis `hdecR` on its
right-hand side — which is precisely what `JointRegularity/RhsClass.lean` supplies and what the
register entry `MATH-R8-time-derivative-decay` records as previously missing. -/
theorem hasFDerivAt_reconstruction_prod {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hS' : IsPreconnected S)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hdecR : ∀ t ∈ S, HasMixedGevreyDecay (R t) C lam s)
    (heq : ∀ t ∈ S, ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r => A r k xi) (R t k xi) t)
    (hlam : 0 < lam) (hs : 0 < s)
    {p : ℝ × X d × EuclideanSpace ℝ (Fin d)} (hp : p.1 ∈ S) :
    HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        reconstruction A r.1 r.2.1 r.2.2)
      (reconstructionProdFDeriv A R p) p := by
  set Sp : Set (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
    S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) with hSp
  have hopen : IsOpen Sp := hS.prod isOpen_univ
  have hmem : Sp ∈ nhds p := hopen.mem_nhds ⟨hp, Set.mem_univ _⟩
  have hint : HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile (A r.1) r.2.1 eta * velocityMode eta r.2.2)
      (∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandProdFDeriv A R eta p) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := timeDerivBound C lam s d) (s := Sp)
      (F' := fun (r : ℝ × X d × EuclideanSpace ℝ (Fin d)) (eta : EuclideanSpace ℝ (Fin d)) =>
        profileIntegrandProdFDeriv A R eta r)
      hmem ?_ ?_ ?_ ?_ (integrable_timeDerivBound hlam hs C) ?_
    · filter_upwards [hmem] with r hr
      exact (((hdec r.1 hr.1).continuous_latticeProfile_freq r.2.1).mul
        (continuous_velocityMode_freq r.2.2)).aestronglyMeasurable
    · exact (hdec p.1 hp).integrable_profileIntegrand (p.2.1, p.2.2)
    · exact (continuous_profileIntegrandProdFDeriv_freq hdec hdecR hlam hs
        hp).aestronglyMeasurable
    · filter_upwards with eta r hr
      exact norm_profileIntegrandProdFDeriv_le hdec hdecR hlam hs eta hr.1
    · filter_upwards with eta r hr
      exact hasFDerivAt_profileIntegrand_prod hS hS' hdec hdecR heq hlam hs eta hr.1
  have hfun : (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        reconstruction A r.1 r.2.1 r.2.2)
      = fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          (velocitySynthesisNormalization d : ℂ) *
            ∫ eta : EuclideanSpace ℝ (Fin d),
              latticeProfile (A r.1) r.2.1 eta * velocityMode eta r.2.2 := by
    funext r
    rw [reconstruction_def, profileReconstruction_def, velocitySynthesis_def]
  rw [hfun, reconstructionProdFDeriv]
  exact hint.const_mul _

/-! ## The instance at the landed `ε`-limit -/

/-- The `ε`-limit's coefficient family, as a time-indexed field. -/
def EpsilonLimitEquationSetup.coeffFamily {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : ℝ → MixedCoeffField d d :=
  fun t => D.toEpsilonLimitSetup.limitCoeffRep t

/-- Its time derivative, the profile equation's right-hand side at `α = 0`. -/
def EpsilonLimitEquationSetup.rhsFamily {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : ℝ → MixedCoeffField d d :=
  fun t => unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
    (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0

/-- The common Gevrey amplitude of the coefficient family and of its time derivative. -/
def EpsilonLimitEquationSetup.jointConst {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : ℝ :=
  max (gevreySupConst d P 0 D.toEpsilonLimitSetup.M) (limitRhsConst D)

/-- Their common Gevrey rate. -/
def EpsilonLimitEquationSetup.jointRate {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : ℝ :=
  min (lam P D.toEpsilonLimitSetup.T) (limitRhsRate D)

theorem EpsilonLimitEquationSetup.jointRate_pos {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : 0 < D.jointRate :=
  lt_min (lam_pos P D.toEpsilonLimitSetup.T) (limitRhsRate_pos D)

/-- **The coefficient family, at the common pair.**  `HasMixedGevreyDecay.mono` applied to the
horizon-uniform instance of `JointRegularity/Uniform.lean`. -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_coeffFamily {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasMixedGevreyDecay (D.coeffFamily t) D.jointConst D.jointRate P.s :=
  (D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon ht).mono
    (le_max_left _ _) D.jointRate_pos (min_le_left _ _)

/-- **The time derivative, at the same common pair.**  `HasMixedGevreyDecay.mono` applied to
`RhsLimit.lean`'s instance — the new estimate. -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_rhsFamily {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasMixedGevreyDecay (D.rhsFamily t) D.jointConst D.jointRate P.s :=
  (D.hasMixedGevreyDecay_unregProfileRhs ht).mono
    (le_max_right _ _) D.jointRate_pos (min_le_right _ _)

/-- **The joint `(t, x, v)`-derivative of the classical reconstruction at the landed `ε`-limit.** -/
def EpsilonLimitEquationSetup.classicalReconstructionProdFDeriv {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  reconstructionProdFDeriv D.coeffFamily D.rhsFamily p

/-- **Blueprint Checkpoint 2, closed: `F` is Fréchet differentiable in `(t, x, v)` jointly**, at
every interior horizon time, with **no** hypothesis beyond the setup.

This is the statement `JointRegularity.lean`'s docstring records as "not established here, and the
joint `C¹_{t,x,v}` statement appears nowhere in this tree".  What was missing was the pointwise
decay of `∂_t â₀`; with `RhsLimit.lean` it is available, and the two interchanges go through
against `timeDerivBound` exactly as the space-only ones went through against `derivBound`.

The interval is the **open** horizon `(0,T)`, inherited from
`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`: `limitCoeffRep` is totalized by zero off the
horizon, so a two-sided `t`-derivative at the endpoints is not a statement about the limit. -/
theorem EpsilonLimitEquationSetup.hasFDerivAt_classicalReconstruction_prod {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasFDerivAt (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.toEpsilonLimitSetup.classicalReconstruction r.1 r.2.1 r.2.2)
      (D.classicalReconstructionProdFDeriv p) p := by
  have hsub : Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T
      ⊆ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self
  exact hasFDerivAt_reconstruction_prod (A := D.coeffFamily) (R := D.rhsFamily)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun t ht => D.hasMixedGevreyDecay_coeffFamily (hsub ht))
    (fun t ht => D.hasMixedGevreyDecay_rhsFamily (hsub ht))
    (fun t ht k xi => D.hasDerivAt_limitCoeffRep ht k xi)
    D.jointRate_pos (s_pos P) hp

/-- **The `∂_t` slot of blueprint Checkpoint 2, explicitly.**  At each fixed position and velocity,
the classical reconstruction is differentiable in the time on the open horizon, with the derivative
read off the joint one along the line `r ↦ (r, x, v)`.

This is the direction the register entry `MATH-R8-time-derivative-decay` blocked. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_classicalReconstruction_time {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.classicalReconstruction r x v)
      (D.classicalReconstructionProdFDeriv (t, (x, v)) (1, 0)) t := by
  have hline : HasDerivAt (fun r : ℝ => (r, (x, v))) ((1 : ℝ), (0 : X d × EuclideanSpace ℝ (Fin d)))
      t := (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, v))
  have hjoint := D.hasFDerivAt_classicalReconstruction_prod (p := (t, (x, v))) ht
  exact hjoint.comp_hasDerivAt t hline

/-- **`F ∈ C¹` in the time alone is strictly weaker than the joint statement**, and is recorded
only because it is the shape the source's classical-solution definition reads.  It follows from
`hasDerivAt_classicalReconstruction_time` by `HasDerivAt.differentiableAt`. -/
theorem EpsilonLimitEquationSetup.differentiableAt_classicalReconstruction_time
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun r : ℝ => D.toEpsilonLimitSetup.classicalReconstruction r x v) t :=
  (D.hasDerivAt_classicalReconstruction_time ht x v).differentiableAt

/-- **`F` is differentiable in all three variables simultaneously on the open horizon** — the
`DifferentiableOn` form of `hasFDerivAt_classicalReconstruction_prod`. -/
theorem EpsilonLimitEquationSetup.differentiableOn_classicalReconstruction_prod
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    DifferentiableOn ℝ (fun r : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.toEpsilonLimitSetup.classicalReconstruction r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  fun _p hp =>
    ((D.hasFDerivAt_classicalReconstruction_prod hp.1).differentiableAt).differentiableWithinAt

end

end Limit

end LandauDamping
