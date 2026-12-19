import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
import LandauDamping.Limit.EpsilonLimit.HkmClass.Fold
import LandauDamping.Base.CoordSobolev.ParamIntegralCoord

/-!
# R9 Stage 1d — **the velocity-moment naming identity at the `ε` limit**

This is the statement four previous R9 attempts identified as the single missing fact, and that
`MATH-R9-sobolev-trace-obstruction`'s trigger names verbatim:

> the finite `η`-derivative naming identities `∂_η^α a_0 = i^{|α|} a_α` … land for the
> epsilon-limit family at some order `q > d/2`.

It lands here, at every order `m` for which the retained moment budget leaves room:
`m + 1 + q ≤ ⌊P.m⌋` with `d < 2q`.

## The mechanism, in one paragraph

`HkmClass/MomentRep.lean` produces, for every retained `β`, a pointwise limit
`limitMomentRep β` of the regularized `β`-th moments, and the convergence is **uniform in the
velocity frequency on all of `ℝ^d`** — because the scalar majorant of the Sobolev sup trace depends
on the two regularization scales alone.  Each regularized fibre is smooth, and its Fréchet
derivative in the position-space chart is, coordinate by coordinate,
`i · a^ε_{β+e_i}` (`Limit.coordDerivX_moment`).  Those `d` coordinate families converge uniformly
too, so `hasFDerivAt_of_tendstoUniformlyOn` transfers the derivative to the limit:

    D(limitMomentRep β)(ζ)  =  ∑_i (proj i).smulRight (i · limitMomentRep (β + e_i) ζ) .

Evaluating at the `i`-th coordinate direction gives `∂_i A_β = i·A_{β+e_i}`, and
`Limit.iteratedCoordDerivX_of_step` (`HkmClass/Fold.lean`) turns those first-order equations into
the full naming identity **without** Clairaut — which matters, because the limiting fibre is
differentiable only as far as the budget reaches and is never known to be `C^∞`.

## What is *not* claimed

Nothing dynamical.  This module says only that the limiting retained moments name the velocity
derivatives of the limiting zeroth moment.  It says nothing about their time evolution, and in
particular it is not, and does not need, the closed per-moment equation that R4
(`MATH-P15E-nonlinear-graph-identification`) was about — that entry is closed as superseded and is
unrelated to this one, exactly as the register records.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode, every velocity frequency.  The two arithmetic
side conditions are the trace order `d < 2q` and the budget `m + 1 + q ≤ ⌊m⌋`; both are conditions
on the *parameters*, not on the solution, and neither strengthens any hypothesis of the
Gevrey-existence workflow.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox Set

open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## The candidate limiting derivative -/

/-- **The candidate Fréchet derivative of the limiting `β`-th fibre**, assembled coordinatewise
from the limiting `(β + e_i)`-th moments.

It is a genuine `X d →L[ℝ] ℂ`, not a list of partial derivatives: that is what
`hasFDerivAt_of_tendstoUniformlyOn` consumes. -/
noncomputable def EpsilonLimitSetup.limitMomentFDeriv {P : LDParameters d}
    (D : EpsilonLimitSetup P) (β : Fin d → ℕ) (t : ℝ) (k : LatticeVec d) (ζ : X d) :
    X d →L[ℝ] ℂ :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
    (Complex.I * D.limitMomentRep (β + Pi.single i (1 : ℕ)) t k (xToEuclidean ζ))

/-- The same expression at a regularized profile: this **is** its Fréchet derivative, by
`Limit.coordDerivX_moment` and `CoordSobolev.fderiv_eq_sum_coordDerivX`. -/
noncomputable def EpsilonLimitSetup.regMomentFDeriv {P : LDParameters d}
    (D : EpsilonLimitSetup P) (eps : ℝ) (β : Fin d → ℕ) (t : ℝ) (k : LatticeVec d) (ζ : X d) :
    X d →L[ℝ] ℂ :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
    (Complex.I * (D.S eps).a t (β + Pi.single i (1 : ℕ)) k (xToEuclidean ζ))

/-- The regularized fibre has the coordinatewise derivative, at every retained `β` with one order
of headroom. -/
theorem EpsilonLimitSetup.hasFDerivAt_regMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + 1 ≤ Nat.floor P.m) (k : LatticeVec d) (ζ : X d) :
    HasFDerivAt (fun z : X d => (D.S eps).a t β k (xToEuclidean z))
      (D.regMomentFDeriv eps β t k ζ) ζ := by
  have hβmem : β ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]; omega
  have hsm : ContDiff ℝ ∞ (fun z : X d => (D.S eps).a t β k (xToEuclidean z)) :=
    contDiff_moment_fibre (fun alpha halpha => (D.S eps).hvel t alpha halpha)
      ((D.C eps heps).hareg t ht) hβmem k
  have hfd : HasFDerivAt (fun z : X d => (D.S eps).a t β k (xToEuclidean z))
      (fderiv ℝ (fun z : X d => (D.S eps).a t β k (xToEuclidean z)) ζ) ζ :=
    (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcoord : ∀ i : Fin d,
      coordDerivX i (fun z : X d => (D.S eps).a t β k (xToEuclidean z)) ζ
        = Complex.I * (D.S eps).a t (β + Pi.single i (1 : ℕ)) k (xToEuclidean ζ) := by
    intro i
    have hβi : β + Pi.single i (1 : ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg, sum_multiIndex_add_single]; omega
    exact congrFun (coordDerivX_moment (fun alpha halpha => (D.S eps).hvel t alpha halpha)
      ((D.C eps heps).hareg t ht) i hβi k) ζ
  have heq : fderiv ℝ (fun z : X d => (D.S eps).a t β k (xToEuclidean z)) ζ
      = D.regMomentFDeriv eps β t k ζ := by
    rw [fderiv_eq_sum_coordDerivX, EpsilonLimitSetup.regMomentFDeriv]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]
  rwa [heq] at hfd

/-! ## Passing the derivative to the limit -/

/-- Rank-one operators on the sup-normed carrier subtract in their scalar slot. -/
theorem smulRight_proj_sub (i : Fin d) (c c' : ℂ) :
    (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight c
        - (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight c'
      = (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (c - c') := by
  ext v
  simp [ContinuousLinearMap.smulRight_apply, smul_sub]

/-- A rank-one sum on the sup-normed carrier is bounded by `d` times the largest scalar slot. -/
theorem norm_sum_smulRight_proj_le (c : Fin d → ℂ) {C : ℝ} (hC : ∀ i, ‖c i‖ ≤ C) :
    ‖∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (c i)‖ ≤ (d : ℝ) * C := by
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ i : Fin d, ‖(ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (c i)‖
      ≤ ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ => (norm_projSmulRight_le i _).trans (hC i)
    _ = (d : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The `d` coordinate families converge **uniformly on all of `X d`**, hence so do the rank-one
sums that assemble them into Fréchet derivatives. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regMomentFDeriv {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ}
    (hβ : (∑ i, β i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    TendstoUniformlyOn (fun eps (z : X d) => D.regMomentFDeriv eps β t k z)
      (fun z => D.limitMomentFDeriv β t k z) (𝓝[Set.Ioi 0] 0) Set.univ := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro delta hdelta
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsmall : (0 : ℝ) < delta / ((d : ℝ) + 1) := by positivity
  have hall : ∀ i : Fin d, ∀ᶠ eps in 𝓝[Set.Ioi 0] 0, ∀ z : X d,
      ‖D.limitMomentRep (β + Pi.single i (1 : ℕ)) t k (xToEuclidean z)
          - (D.S eps).a t (β + Pi.single i (1 : ℕ)) k (xToEuclidean z)‖
        < delta / ((d : ℝ) + 1) := by
    intro i
    have hbi : (∑ j, ((β + Pi.single i (1 : ℕ) : Fin d → ℕ)) j) + q ≤ Nat.floor P.m := by
      rw [sum_multiIndex_add_single]; omega
    have h := D.tendstoUniformlyOn_regMoment_freq hq ht hbi k
    rw [Metric.tendstoUniformlyOn_iff] at h
    filter_upwards [h (delta / ((d : ℝ) + 1)) hsmall] with eps heps z
    simpa only [dist_eq_norm] using heps (xToEuclidean z) (Set.mem_univ _)
  filter_upwards [Filter.eventually_all.mpr hall] with eps heps z _
  rw [dist_eq_norm]
  have hsub : D.limitMomentFDeriv β t k z - D.regMomentFDeriv eps β t k z
      = ∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
          (Complex.I * (D.limitMomentRep (β + Pi.single i (1 : ℕ)) t k (xToEuclidean z)
            - (D.S eps).a t (β + Pi.single i (1 : ℕ)) k (xToEuclidean z))) := by
    rw [EpsilonLimitSetup.limitMomentFDeriv, EpsilonLimitSetup.regMomentFDeriv,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smulRight_proj_sub, ← mul_sub]
  rw [hsub]
  refine lt_of_le_of_lt
    (norm_sum_smulRight_proj_le (C := delta / ((d : ℝ) + 1)) _ (fun i => ?_)) ?_
  · rw [norm_mul, Complex.norm_I, one_mul]
    exact (heps i z).le
  · rw [← mul_div_assoc, div_lt_iff₀ hd1]
    nlinarith

/-- **The limiting fibre is Fréchet differentiable, with the coordinatewise derivative.** -/
theorem EpsilonLimitSetup.hasFDerivAt_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ}
    (hβ : (∑ i, β i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) (ζ : X d) :
    HasFDerivAt (fun z : X d => D.limitMomentRep β t k (xToEuclidean z))
      (D.limitMomentFDeriv β t k ζ) ζ := by
  have hβq : (∑ i, β i) + q ≤ Nat.floor P.m := by omega
  have hβ1 : (∑ i, β i) + 1 ≤ Nat.floor P.m := by omega
  have huni : TendstoUniformlyOnFilter
      (fun eps (z : X d) => D.regMomentFDeriv eps β t k z)
      (fun z : X d => D.limitMomentFDeriv β t k z) (𝓝[Set.Ioi 0] 0) (𝓝 ζ) := by
    refine (D.tendstoUniformlyOn_regMomentFDeriv hq ht hβ k).tendstoUniformlyOnFilter.mono_right ?_
    exact le_principal_iff.mpr Filter.univ_mem
  have hpos : ∀ᶠ p : ℝ × X d in (𝓝[Set.Ioi 0] 0) ×ˢ 𝓝 ζ, p.1 ∈ Set.Ioi (0 : ℝ) :=
    Filter.Eventually.prod_inl self_mem_nhdsWithin (𝓝 ζ)
  have hderiv : ∀ᶠ p : ℝ × X d in (𝓝[Set.Ioi 0] 0) ×ˢ 𝓝 ζ,
      HasFDerivAt (fun z : X d => (D.S p.1).a t β k (xToEuclidean z))
        (D.regMomentFDeriv p.1 β t k p.2) p.2 := by
    filter_upwards [hpos] with p hp
    exact D.hasFDerivAt_regMoment hp (Set.mem_Ici.mpr ht.1) hβ1 k p.2
  exact hasFDerivAt_of_tendstoUniformlyOnFilter huni hderiv
    (Filter.Eventually.of_forall fun z =>
      D.regMoment_tendsto_limitMomentRep hq ht hβq k (xToEuclidean z))

/-- The limiting fibre is differentiable — the `hdiff` slot of
`Limit.iteratedCoordDerivX_of_step`. -/
theorem EpsilonLimitSetup.differentiable_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ}
    (hβ : (∑ i, β i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    Differentiable ℝ (fun z : X d => D.limitMomentRep β t k (xToEuclidean z)) :=
  fun ζ => (D.hasFDerivAt_limitMomentRep hq ht hβ k ζ).differentiableAt

/-- **One coordinate derivative of a limiting moment is the next limiting moment.** -/
theorem EpsilonLimitSetup.coordDerivX_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {β : Fin d → ℕ}
    (hβ : (∑ i, β i) + 1 + q ≤ Nat.floor P.m) (k : LatticeVec d) (i : Fin d) :
    coordDerivX i (fun z : X d => D.limitMomentRep β t k (xToEuclidean z))
      = fun z : X d =>
          Complex.I * D.limitMomentRep (β + Pi.single i (1 : ℕ)) t k (xToEuclidean z) := by
  classical
  funext ζ
  rw [coordDerivX_def, (D.hasFDerivAt_limitMomentRep hq ht hβ k ζ).fderiv,
    EpsilonLimitSetup.limitMomentFDeriv, ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne hj, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ## The naming identity -/

/-- **The velocity-moment naming identity, at the `ε` limit.**

    ∂_η^γ â_0(t, k, ·)  =  i^{|γ|} · â_γ(t, k, ·)  ,      |γ| ≤ m ,

for the pointwise limiting family `Limit.EpsilonLimitSetup.limitMomentRep`, at every horizon time
and every lattice mode, whenever `d < 2q` and `m + 1 + q ≤ ⌊P.m⌋`.

This is the fact `MATH-R9-sobolev-trace-obstruction`'s trigger asks for, and the fact
`MATH-R9-order-zero-gronwall` records as the first of four missing at the `ε` limit.  It is proved
with **no** new estimate: the only analytic inputs are the landed Sobolev sup trace (read at a
shifted base index) and the landed `X_low` Cauchy control, which together make the convergence
uniform in the velocity frequency; everything else is calculus.

Faithfulness: exact (`run_acceleration.md` §1.1's naming predicate, at the `ε` limit, on the
truncated range `|γ| ≤ m`). -/
theorem EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q m : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (hbudget : m + 1 + q ≤ Nat.floor P.m) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d m) (fun β => D.limitMomentRep β t) := by
  intro γ hγ k
  rw [mem_multiIndexLeDeg] at hγ
  have hdiff : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ m →
      Differentiable ℝ (fun z : X d => D.limitMomentRep β t k (xToEuclidean z)) := by
    intro β hβ
    exact D.differentiable_limitMomentRep hq ht (by omega) k
  have hstep : ∀ β : Fin d → ℕ, (∑ i, β i) < m → ∀ i : Fin d,
      coordDerivX i (fun z : X d => D.limitMomentRep β t k (xToEuclidean z))
        = fun z : X d =>
            Complex.I * D.limitMomentRep (β + Pi.single i (1 : ℕ)) t k (xToEuclidean z) := by
    intro β hβ i
    exact D.coordDerivX_limitMomentRep hq ht (by omega) k i
  exact iteratedCoordDerivX_of_step
    (fun β => fun z : X d => D.limitMomentRep β t k (xToEuclidean z)) hdiff hstep hγ

end

end Limit

end LandauDamping
