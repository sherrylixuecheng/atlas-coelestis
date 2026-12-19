import LandauDamping.Physical.CompetitorBracket
import LandauDamping.Physical.CoeffShear
import LandauDamping.Limit.Profile.Unreg

/-!
# The quadratic term at a competitor — `Limit.unregQuad`, realized

`Limit.unregQuad W t a α = shearDot t (bareFieldCoeff W (a 0) t) (dtMoment t a α)` is the
coefficient-space name of the nonlinear term of `eq:unreg-profile`.  This module proves that the
competitor's own family realizes it: for `g` in the physical class `H^K_L` and `2π`-periodic in
position,

    physCompetitorFamily (fun z v => ∑_j E(t, z + t·v)_j · (𝒟ₜ g)_j z v) α
      = shearDot t (bareFieldCoeff W b t) (dtMoment t (physCompetitorFamily g) α) ,

and, at the competitor's own field coefficient `b = physCompetitorFamily g 0`, the right-hand side
is `unregQuad W t (physCompetitorFamily g) α` on the nose.

## What the proof is

Two landed statements meet here and nothing else happens:

* `Limit.physCoeff_physicalField_shearDot` turns the free-transport pullback of the field into the
  lattice sum with the character shift `(k − l, η − t·l)` — which *is* `Limit.shearTerm`'s
  spelling — for **any** family of jointly integrable factors;
* `Limit.physCompetitorFamily_dtBracket` says the factor `(𝒟ₜ g)_j`, weighted by `v^α`, has
  `Limit.dtMoment` for its own coefficient.

The only work is bookkeeping: the velocity weight moves inside the finite `j`-sum, and the
competitor convention's scalar `ν_d(−1)^{|α|}` moves through the lattice sum (`Limit.mul_shearDot`,
unconditional in `ℂ` by `tsum_mul_left`).

## The license that does *not* enter here

`Limit.isVelocityMomentFamily_unregQuad`'s hypothesis `hcomm` (`GATE-E`,
`MATH-P10-shear-momentderiv`) is about passing `∂_η^α` through a lattice sum.  **It does not enter
this module.** What is proved here is a term-by-term identity of integrals at a *fixed* `α`, so the
conditionality attached to `unregQuad`'s velocity-moment interpretation does not propagate into it.
A reader who knows `unregQuad` from the regularized side would otherwise assume it does.
-/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

namespace Limit

variable {d : ℕ}

section

/-! ## A scalar through the shear product -/

/-- A scalar passes through `Limit.shearDot` into its second argument, unconditionally: the lattice
sum is a `tsum` in `ℂ`, where `tsum_mul_left` needs no summability, and the inner sum is finite. -/
theorem mul_shearDot (c : ℂ) (t : ℝ) (Efield : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    c * shearDot t Efield u k eta
      = shearDot t Efield (fun j kk etaa => c * u j kk etaa) k eta := by
  rw [shearDot_apply, shearDot_apply, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The identification -/

/-- **The quadratic term at a competitor** (blueprint item 19.28).

    physCompetitorFamily (∑_j E_j·(𝒟ₜ g)_j) α = shearDot t (bareFieldCoeff W b t)
                                                  (dtMoment t (physCompetitorFamily g) α) .

The field is evaluated along the free-transport characteristic `z + t·v`, which is where the shear
`(k − l, η − t·l)` comes from; the bracket contributes `Limit.dtMoment` at each component.

Regime: every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; `g`
`2π`-periodic in position and in `H^K_L`; the field's coefficients `ℓ¹` in each component. No
smallness, no Gevrey, no `ε`. -/
theorem physCompetitorFamily_fieldDot_dtBracket {K L : ℕ} (hK : 2 ≤ K)
    {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => g x v)
    (hg : MemPhysHkEll K L g) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily
        (fun z v => ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j * dtBracket t j g z v) α k eta
      = shearDot t (bareFieldCoeff W b t) (dtMoment t (physCompetitorFamily g) α) k eta := by
  classical
  set c : ℂ := ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i) with hc
  -- the velocity weight moves inside the finite `j`-sum
  have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v * ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j * dtBracket t j g z v)
      = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) => ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j
            * (CylinderFourier.velMonomial α v * dtBracket t j g z v) := by
    funext z v
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the shear product, at the weighted bracket
  have hshear := physCoeff_physicalField_shearDot (W := W) (b := b) t
    (U := fun (j : Fin d) (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial α v * dtBracket t j g z v)
    hE (fun j => integrable_physMoment_dtBracket hK hg hα hslack t j) k eta
  -- the competitor's convention scalar, moved through the lattice sum
  have hfam : (fun (j : Fin d) (kk : LatticeVec d) (etaa : EuclideanSpace ℝ (Fin d)) =>
        c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v * dtBracket t j g z v) kk etaa)
      = dtMoment t (physCompetitorFamily g) α := by
    funext j kk etaa
    have hleft : c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v * dtBracket t j g z v) kk etaa
        = physCompetitorFamily (dtBracket t j g) α kk etaa := by
      rw [physCompetitorFamily_apply, hc]
      rfl
    rw [hleft, physCompetitorFamily_dtBracket hK hper hg hα hslack t j kk etaa]
  have hlhs : physCompetitorFamily
      (fun z v => ∑ j : Fin d,
        physicalField W b t (z + t • euclideanToX v) j * dtBracket t j g z v) α k eta
      = c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v * ∑ j : Fin d,
            physicalField W b t (z + t • euclideanToX v) j * dtBracket t j g z v) k eta := by
    rw [physCompetitorFamily_apply, hc]
    rfl
  rw [hlhs, hfun, hshear, mul_shearDot, hfam]

/-- **`Limit.unregQuad` at a competitor.** The previous theorem at the competitor's *own* field
coefficient `b = physCompetitorFamily g 0`, which is the only `b` the equation ever uses: then the
right-hand side is `unregQuad W t (physCompetitorFamily g) α` by definition.

Regime: as above. -/
theorem physCompetitorFamily_fieldDot_dtBracket_unregQuad {K L : ℕ} (hK : 2 ≤ K)
    {W : LatticeVec d → ℂ} (t : ℝ)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => g x v)
    (hg : MemPhysHkEll K L g) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily g 0) t l j‖)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily
        (fun z v => ∑ j : Fin d,
          physicalField W (physCompetitorFamily g 0) t (z + t • euclideanToX v) j
            * dtBracket t j g z v) α k eta
      = unregQuad W t (physCompetitorFamily g) α k eta :=
  physCompetitorFamily_fieldDot_dtBracket hK t hper hg hα hslack hE k eta

end

end Limit

end LandauDamping
