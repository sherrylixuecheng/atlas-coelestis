import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentL2
import LandauDamping.Limit.EpsilonLimit.HkmClass.Naming

/-!
# R9 Stage 2 — the fibre `S3` bundle at the `ε` limit, and the **one** input it still lacks

`Limit.UnregClass` carries two `S3RegX` bundles of the weighted zeroth fibre, at the two Sobolev
weights `q₀` and `p_mid` (`hS3`, `hS3mid`).  `Limit/RegLicence/S3Fibre.lean` shows that at a
*regularized* profile both are consequences of `L²` fibre data one Cauchy–Schwarz order up, plus
the velocity-moment naming equations, plus smoothness of the **bare** zeroth fibre.

At the `ε` limit the first two of those three inputs are now available:

* the naming equations are `EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep`
  (`HkmClass/Naming.lean`), on the budgeted range `|γ| ≤ m` with `m + 1 + q ≤ ⌊P.m⌋`;
* the `L²` fibre data are `HkmClass/MomentL2.lean`, at **every** Sobolev order `ρ ≥ 0`
  simultaneously — which is strictly more than the regularized route gets, and is why the side
  condition `Limit.s3Admissible` that `Limit.s3RegX_mid_of_gevrey_fin` needs does not reappear
  here.

The third **now does too, and that is what this module gained on 2026-09-06.**

It used to be a hypothesis `hareg`, and could not be anything else: `FieldTrace.S3RegX q g` opened
with `ContDiff ℝ ∞ g`, while the limiting fibre is differentiable only as far as the retained
moment budget reaches — its `η`-derivatives *are* the limiting moments
(`EpsilonLimitSetup.coordDerivX_limitMomentRep`), and those exist only for `|β| + q ≤ ⌊P.m⌋`, so no
`C^∞` witness exists anywhere in the system.  Item (a) of `MATH-R9-limit-class-membership` fixed
that at its root by finitizing `S3RegX`'s regularity clause to the `C^{q+2}` its `L^p` clauses
actually consume, and `EpsilonLimitSetup.contDiff_limitMomentRep` below then supplies that clause
outright, by iterating `HkmClass/Naming.lean`'s one-derivative step.

## What that makes this module

Unconditional: the `ε`-limit family carries the `S3` bundle at every Sobolev weight `ρ ≥ 0`, at the
budgeted order `m`.  **One** thing still separates it from `UnregClass.hS3`/`hS3mid`, and it is
item (b) of `MATH-R9-limit-class-membership`:

* the **order**: the class asks for `S3RegX ⌊P.m⌋`, and the trace that produces the limit costs
  `q > d/2` moments plus the two orders of Clairaut budget that `S3RegX`'s regularity clause
  carries, so only `S3RegX m` with `m + 2 + q ≤ ⌊P.m⌋` is reachable.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode, every Sobolev weight order `ρ ≥ 0`; the
moment order is the budgeted `m` with `m + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The bundle from a joint Gevrey bound -/

/-- **The fibre `S3` bundle from a joint Gevrey bound, at every Sobolev weight.**

`Limit.s3RegX_flat_of_fibre_L2` needs `L²` control of the weighted moment fibres one
Cauchy–Schwarz order `d + 1` above the output weight.  A joint Gevrey bound supplies that at
*every* order at once (`HasMixedGevreyDecay.integrable_sobolevFibre_sq`), so the output weight
`ρ ≥ 0` is free and no admissibility side condition appears.

The three remaining inputs are the naming equations on `|α| ≤ m`, smoothness of the bare zeroth
fibre, and the Gevrey bound at each retained `α` with one common amplitude.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem s3RegX_of_gevreyDecay {A : (Fin d → ℕ) → MixedCoeffField d d} {C lam s : ℝ} (m : ℕ)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d m) A) (k : LatticeVec d)
    (hsm : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
      (fun zeta : X d => A 0 k (xToEuclidean zeta)))
    (hdec : ∀ alpha ∈ multiIndexLeDeg d m, HasMixedGevreyDecay (A alpha) C lam s)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    S3RegX m (fun zeta : X d =>
      ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
        * A 0 k (xToEuclidean zeta)) := by
  have hsig : (0 : ℝ) ≤ rho + ((d : ℝ) + 1) := by positivity
  have hbundle := s3RegX_flat_of_fibre_L2 (sig := rho + ((d : ℝ) + 1)) m A hvel k hsm
    (fun alpha halpha => (hdec alpha halpha).fiber_meas k)
    (fun alpha halpha => by
      simpa only [sobolevGevreyWeight_zero_zero] using
        (hdec alpha halpha).integrable_sobolevFibre_sq hsig k)
  simpa only [add_sub_cancel_right] using hbundle


/-! ## Finite differentiability of the limiting zeroth fibre -/

/-- The rank-one assembly map `c ↦ (proj i).smulRight c`, as a continuous linear map
`ℂ →L[ℝ] (X d →L[ℝ] ℂ)`.

**Named rather than inlined for elaboration cost.** `ContinuousLinearMap.smulRightL` at the
sup-normed carrier is expensive to elaborate under a `∑`, and inlining it inside the induction
below times out at the default heartbeat budget; naming it once costs nothing and the induction
then elaborates well inside the budget. -/
private noncomputable def projSmulRightC (d : ℕ) (i : Fin d) : ℂ →L[ℝ] (X d →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (X d) ℂ (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ)

set_option maxHeartbeats 400000 in
-- One `contDiff_succ_iff_hasFDerivAt` step per order, each unifying a `ContDiff` goal on the
-- sup-normed carrier `X d` against a rank-one sum of moments; the accumulated unification cost of
-- the induction exceeds the default budget although every individual step is cheap. Measured at
-- roughly twice the default; 400000 leaves headroom without hiding a real blow-up.
/-- **The limiting fibre is `C^n`, at every order the retained moment budget reaches.**

`HkmClass/Naming.lean` supplies one derivative at a time: the limit is Fréchet differentiable with
derivative `EpsilonLimitSetup.limitMomentFDeriv`, whose `d` coordinate slots are the *next*
limiting moments.  Iterating that through `contDiff_succ_iff_hasFDerivAt` gives `C^n`, and each
order spends one moment of the budget -- which is exactly why the hypothesis reads
`|β| + n + q ≤ ⌊P.m⌋` and why `C^∞` is *not* available here at any budget.

This is what makes the (finite) regularity clause of `FieldTrace.S3RegX` satisfiable at the `ε`
limit; see `MATH-R9-limit-class-membership` item (a).

Interval and regime: every horizon time `t ∈ [0, T]`, every lattice mode, every velocity
frequency; `d < 2q` and the budget above.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.contDiff_limitMomentRep {P : LDParameters d} (D : EpsilonLimitSetup P)
    {q : ℕ} (hq : d < 2 * q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) :
    ∀ (n : ℕ) (beta : Fin d → ℕ), (∑ i, beta i) + n + q ≤ Nat.floor P.m →
      ContDiff ℝ (n : WithTop ℕ∞)
        (fun z : X d => D.limitMomentRep beta t k (xToEuclidean z)) := by
  intro n
  induction n with
  | zero =>
    intro beta hbeta
    have hcont : Continuous (fun z : X d => D.limitMomentRep beta t k (xToEuclidean z)) :=
      (D.continuous_limitMomentRep_freq hq ht (by omega) k).comp (piLpCLE d).symm.continuous
    have h0 : ContDiff ℝ (0 : WithTop ℕ∞)
        (fun z : X d => D.limitMomentRep beta t k (xToEuclidean z)) :=
      contDiff_zero.mpr hcont
    simpa using h0
  | succ n ih =>
    intro beta hbeta
    have hFD : ContDiff ℝ (n : WithTop ℕ∞)
        (fun z : X d => D.limitMomentFDeriv beta t k z) := by
      have hrw : (fun z : X d => D.limitMomentFDeriv beta t k z)
          = fun z : X d => ∑ i : Fin d, projSmulRightC d i
              (Complex.I
                * D.limitMomentRep (beta + Pi.single i (1 : ℕ)) t k (xToEuclidean z)) := rfl
      rw [hrw]
      refine ContDiff.sum (fun i _ => ?_)
      have hbudget' : (∑ j, ((beta + Pi.single i (1 : ℕ) : Fin d → ℕ)) j) + n + q
          ≤ Nat.floor P.m := by
        rw [sum_multiIndex_add_single]; omega
      have hconst : ContDiff ℝ (n : WithTop ℕ∞) (fun _ : X d => Complex.I) := contDiff_const
      have hih := ih (beta + Pi.single i (1 : ℕ)) hbudget'
      exact ContDiff.continuousLinearMap_comp (projSmulRightC d i) (hconst.mul hih)
    have hder : ∀ z : X d,
        HasFDerivAt (fun w : X d => D.limitMomentRep beta t k (xToEuclidean w))
          (D.limitMomentFDeriv beta t k z) z :=
      fun z => D.hasFDerivAt_limitMomentRep hq ht (by omega) k z
    have hstep : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
        (fun z : X d => D.limitMomentRep beta t k (xToEuclidean z)) := by
      refine contDiff_succ_iff_hasFDerivAt.mpr
        ⟨fun z : X d => D.limitMomentFDeriv beta t k z, hFD, hder⟩
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; ring
    rw [hcast]
    exact hstep

/-- The zeroth fibre of the `ε`-limit family is `C^{m+2}` -- **exactly the regularity clause of
`FieldTrace.S3RegX m`** -- whenever `m + 2 + q ≤ ⌊P.m⌋`.

The two extra orders over the differentiation range `m` are `S3RegX`'s Clairaut budget; see that
definition's docstring and `FiberSobolev/CoordDerivE.lean`.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.contDiff_limitMomentRep_zero {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q m : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (hbudget : m + 2 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
      (fun zeta : X d => D.limitMomentRep 0 t k (xToEuclidean zeta)) := by
  refine D.contDiff_limitMomentRep hq ht k (m + 2) 0 ?_
  have hz : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  omega

/-! ## At the `ε`-limit family -/

/-- **The `S3` bundle at the `ε`-limit family, unconditionally.**

Every input is discharged: the naming equations from `HkmClass/Naming.lean`, the `L²` fibre data
from `HkmClass/MomentL2.lean`, and — since item (a) of `MATH-R9-limit-class-membership` closed on
2026-09-06 — the regularity clause, from `EpsilonLimitSetup.contDiff_limitMomentRep_zero`.  The
hypothesis `hareg` this statement used to carry is gone; its price is one order of budget,
`m + 2 + q ≤ ⌊P.m⌋` where the conditional version read `m + 1 + q ≤ ⌊P.m⌋`.

Faithfulness: weaker: `UnregClass.hS3`/`hS3mid`'s shape at the **budgeted** moment order `m` with
`m + 2 + q ≤ ⌊P.m⌋`, rather than at the class's own order `⌊P.m⌋`. -/
theorem EpsilonLimitSetup.s3RegX_limitMomentRep {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q m : ℕ} (hq : d < 2 * q)
    (hbudget : m + 2 + q ≤ Nat.floor P.m)
    {rho : ℝ} (hrho : 0 ≤ rho) (k : LatticeVec d) :
    S3RegX m (fun zeta : X d =>
      ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
        * D.limitMomentRep 0 t k (xToEuclidean zeta)) := by
  have hdec : ∀ alpha ∈ multiIndexLeDeg d m,
      HasMixedGevreyDecay (D.limitMomentRep alpha t) (gevreyMomentSupConst d P q t D.M)
        (lam P t) P.s := by
    intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha
    exact D.hasMixedGevreyDecay_limitMomentRep ht hq (by omega)
  exact s3RegX_of_gevreyDecay (A := fun beta => D.limitMomentRep beta t) m
    (D.isVelocityMomentFamilyOn_limitMomentRep hq ht (by omega)) k
    (D.contDiff_limitMomentRep_zero hq ht hbudget k) hdec hrho

/-- The same bundle at the landed pointwise zeroth-moment representative
`Limit.EpsilonLimitSetup.limitCoeffRep`, which is the object every `UnregClass` field is about.

Faithfulness: weaker: the same single divergence as `EpsilonLimitSetup.s3RegX_limitMomentRep` —
the budgeted moment order `m` in place of the class's `⌊P.m⌋`. -/
theorem EpsilonLimitSetup.s3RegX_limitCoeffRep {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q m : ℕ} (hq : d < 2 * q)
    (hbudget : m + 2 + q ≤ Nat.floor P.m)
    {rho : ℝ} (hrho : 0 ≤ rho) (k : LatticeVec d) :
    S3RegX m (fun zeta : X d =>
      ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
        * D.limitCoeffRep t k (xToEuclidean zeta)) := by
  have hzero : D.limitMomentRep 0 t = D.limitCoeffRep t :=
    D.limitMomentRep_zero hq (by omega) ht
  have hbase := D.s3RegX_limitMomentRep ht hq hbudget hrho k
  rwa [hzero] at hbase

end

end Limit

end LandauDamping
