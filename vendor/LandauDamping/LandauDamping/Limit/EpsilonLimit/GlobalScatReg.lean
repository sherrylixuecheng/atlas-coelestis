import LandauDamping.Limit.EpsilonLimit.GlobalScatEnergy

/-!
# R11 Part B — `Limit.ScatteringData`'s two pointwise regularity fields at the carrier

`hvelAll` (the two-index velocity-moment naming identity) and `hreg` (the `FieldTrace.S3RegX`
bundle of every retained fibre) are the two fields that are *pointwise* **and** asked at a
nonzero base multi-index.  Both are supplied here at
`Limit.GlobalEquationFamily.scatCoeff`.

## The budget, and why it is quadratic in the retained range

`Limit.GlobalEquationFamily.globalMomentNaming` costs `|α| + |β| + 1 + q` moments and
`Limit.EpsilonLimitSetup.contDiff_limitMomentRep` costs `|α| + n + q`, so asking
`FieldTrace.S3RegX mrange` at **every** `|α| ≤ mrange` costs `2·mrange + 2 + q`: the base index
and the differentiation index each spend the full range.  That is why the retained pointwise
range of a `Limit.ScatteringData` at an `ε`-limit carrier is small — it is *not* the scattering
cutoff `N_scat`, which is `m − 1` and is an `L²` index.  `Limit.pointwise_scattering_budget_impossible`
records the same arithmetic on the other side.

## Interval and regime

`t ≥ 0`; `|α| ≤ mrange`; `d < 2q` and `2·mrange + 2 + q ≤ ⌊m⌋`.

## Main results

* `Limit.GlobalEquationFamily.contDiff_globalMomentRep`
* `Limit.GlobalEquationFamily.velAll_scatCoeff` — `Limit.ScatteringData.hvelAll`
* `Limit.GlobalEquationFamily.s3RegX_scatCoeff` — `Limit.ScatteringData.hreg`
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- **Finite differentiability of a global pointwise moment fibre**, at the budget
`|β| + n + q ≤ ⌊m⌋`: `Limit.EpsilonLimitSetup.contDiff_limitMomentRep` read at the covering
horizon. -/
theorem contDiff_globalMomentRep (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d) (n : ℕ) (beta : Fin d → ℕ)
    (hbeta : (∑ i, beta i) + n + q ≤ Nat.floor P.m) :
    ContDiff ℝ (n : WithTop ℕ∞)
      (fun z : X d => H.globalMomentRep beta t k (xToEuclidean z)) := by
  rw [H.globalMomentRep_eq_horizon beta ht (Nat.ceil t + 1)]
  exact (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.contDiff_limitMomentRep hq
    (H.mem_Icc_horizonCeil ht) k n beta hbeta

/-- **`Limit.ScatteringData.hvelAll` at the scattering carrier.**

On the retained two-index range the carrier is the pointwise limit at both indices, so this is
`Limit.GlobalEquationFamily.globalMomentNaming` verbatim. -/
theorem velAll_scatCoeff (H : GlobalEquationFamily P) {q mrange : ℕ} (hq : d < 2 * q)
    (hbudget : 2 * mrange + 2 + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : 0 ≤ t) {alpha beta : Fin d → ℕ}
    (hab : (∑ i, alpha i) + (∑ i, beta i) ≤ mrange) (k : LatticeVec d) :
    iteratedCoordDerivX beta
        (fun zeta : X d => H.scatCoeff q t alpha k (xToEuclidean zeta))
      = fun zeta : X d =>
          Complex.I ^ (∑ i, beta i) * H.scatCoeff q t (alpha + beta) k (xToEuclidean zeta) := by
  have hsuma : (∑ i, (alpha + beta : Fin d → ℕ) i) = (∑ i, alpha i) + ∑ i, beta i := by
    simp [Finset.sum_add_distrib]
  rw [H.scatCoeff_of_le (by omega) t, H.scatCoeff_of_le (by omega) t]
  exact H.globalMomentNaming hq (by omega) ht hab k

/-- **`Limit.ScatteringData.hreg` at the scattering carrier.**

`Limit.s3RegX_of_gevreyDecay` at the **shifted** family `β ↦ a_{α+β}`: its three inputs are the
naming identity on the shifted range, finite differentiability of the `α`-th fibre, and the joint
Gevrey decay of every shifted moment, and all three are landed at the global carrier once the
budget above is met. The weight is read at order `0`, where it is identically `1`, which is what
turns the weighted conclusion into the bare fibre `hreg` asks for. -/
theorem s3RegX_scatCoeff (H : GlobalEquationFamily P) {q mrange : ℕ} (hq : d < 2 * q)
    (hbudget : 2 * mrange + 2 + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ} (halpha : (∑ i, alpha i) ≤ mrange)
    (k : LatticeVec d) :
    S3RegX mrange (fun zeta : X d => H.scatCoeff q t alpha k (xToEuclidean zeta)) := by
  classical
  have hsum : ∀ beta : Fin d → ℕ,
      (∑ i, (alpha + beta : Fin d → ℕ) i) = (∑ i, alpha i) + ∑ i, beta i := by
    intro beta
    simp [Finset.sum_add_distrib]
  set A : (Fin d → ℕ) → MixedCoeffField d d :=
    fun beta => H.globalMomentRep (alpha + beta) t with hA
  have hA0 : A 0 = H.globalMomentRep alpha t := by
    rw [hA]
    simp
  -- the naming identity on the shifted range
  have hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d mrange) A := by
    intro beta hbeta k'
    rw [mem_multiIndexLeDeg] at hbeta
    rw [hA0, hA]
    exact H.globalMomentNaming hq (by omega) ht (by omega) k'
  -- finite differentiability of the base fibre
  have hsm : ContDiff ℝ ((mrange + 2 : ℕ) : WithTop ℕ∞)
      (fun zeta : X d => A 0 k (xToEuclidean zeta)) := by
    rw [hA0]
    exact H.contDiff_globalMomentRep hq ht k (mrange + 2) alpha (by omega)
  -- the joint Gevrey decay of every shifted moment
  have hdec : ∀ beta ∈ multiIndexLeDeg d mrange,
      HasMixedGevreyDecay (A beta) (gevreyMomentSupConst d P q t H.classConst) (lam P t) P.s := by
    intro beta hbeta
    rw [mem_multiIndexLeDeg] at hbeta
    rw [hA]
    have hs := hsum beta
    exact H.globalMomentGevrey hq ht (by omega)
  have hbundle := s3RegX_of_gevreyDecay (A := A) mrange hvel k hsm hdec (rho := 0) le_rfl
  have hw : ∀ zeta : X d,
      ((sobolevGevreyWeight (0 : ℝ) 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) = 1 := by
    intro zeta
    rw [sobolevGevreyWeight, Real.rpow_zero, zero_mul, Real.exp_zero, mul_one]
    norm_num
  simp only [hw, one_mul, hA0] at hbundle
  rw [H.scatCoeff_of_le (by omega) t]
  exact hbundle

end GlobalEquationFamily

end

end Limit

end LandauDamping
