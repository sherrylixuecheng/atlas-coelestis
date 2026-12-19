import LandauDamping.Physical.CoeffShear
import LandauDamping.Physical.ClassVelocityStep
import LandauDamping.Physical.Shear

/-!
# Shear covariance at a velocity moment

`Limit.physCoeff_shear` says the free-transport shear acts on the mixed analysis map by a
translation of the velocity frequency.  The equation layer needs it **at a velocity moment**, and
that costs nothing: the monomial `v^α` does not move under the shear, so the moment of the sheared
profile is the shear of the moment.

    physMomentCoeff (w(· + t·)) α k η = physMomentCoeff w α k (η − t·k) .

**This is what replaces the position integration by parts** in the competitor's equation: the
profile of a solution is `g(z,v) = h(z + t·v, v)`, the bracket `𝒟ₜ = ∂_v − t∂_z` that
`Limit.dtMoment` names is `∂_v` read through that change of variables, and transporting to the
unsheared variables first leaves only the velocity multiplier — whose hypotheses are fibrewise in
`x` and are supplied by `LandauDamping/Physical/ClassVelocityStep.lean`.  The position multiplier
`Limit.physCoeff_coordDerivX`, by contrast, wants a dominating function uniform in position, which
the physical class does not give fibrewise.

## Contents

* `Limit.physMomentCoeff_shear` — the identity, with the four analytic hypotheses explicit.
* `Limit.physMomentCoeff_shear_of_memPhysHkEll` — the same for a member of the physical class,
  where all four are discharged: continuity from `ContDiff`, and the two integrability hypotheses
  from `Limit.integrable_physMoment_of_memPhysHkEll` at `u` and at its shear
  (`Limit.memPhysHkEll_shear`, blueprint item 19.16).

## Regime

Every `d`, every `t : ℝ` (no sign condition), every multi-index, mode and velocity frequency; the
class version asks `|α| ≤ L` and the Cauchy–Schwarz slack `d < 2(L − |α|)`, and `2π`-periodicity in
position.  No decay, smallness or Gevrey hypothesis.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The identity -/

/-- **Shear covariance at a velocity moment.**

    physMomentCoeff (fun z v => w (z + t·v) v) α k η = physMomentCoeff w α k (η − t·k) .

`Limit.physCoeff_shear` at the moment `v^α w`; the monomial is untouched by the shear, so nothing
else happens.

Regime: every `d`, `t`, `α`, `k`, `η`; `w` continuous and `2π`-periodic in position, with the
moment and its shear jointly integrable. -/
theorem physMomentCoeff_shear (t : ℝ) (α : Fin d → ℕ)
    {w : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => w x v)
    (hcont : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => w p.1 p.2)
    (hw : Integrable (physMoment α w) (physProdMeasure d))
    (hshear : Integrable
      (physMoment α (fun z v => w (z + t • euclideanToX v) v)) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun z v => w (z + t • euclideanToX v) v) α k eta
      = physMomentCoeff w α k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  classical
  set W : X d → EuclideanSpace ℝ (Fin d) → ℂ := fun x v =>
    CylinderFourier.velMonomial α v * w x v with hW
  have hperW : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => W x v := by
    intro v m x
    have h : w (x + twoPiShift m) v = w x v := hper v m x
    rw [hW]
    change CylinderFourier.velMonomial α v * w (x + twoPiShift m) v
      = CylinderFourier.velMonomial α v * w x v
    rw [h]
  have hcontW : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => W p.1 p.2 := by
    rw [hW]
    exact ((continuous_velMonomial α).comp continuous_snd).mul hcont
  have hWint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => W p.1 p.2)
      (physProdMeasure d) := hw
  have hWshear : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      W (p.1 + t • euclideanToX p.2) p.2) (physProdMeasure d) := hshear
  have hkey := physCoeff_shear (w := W) t hperW hcontW hWint hWshear k eta
  have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v * w (z + t • euclideanToX v) v)
      = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) => W (z + t • euclideanToX v) v := rfl
  rw [physMomentCoeff, physMomentCoeff, hfun, hkey, hW]

/-! ## …at a member of the physical class -/

/-- **Shear covariance at a velocity moment, for a class member**, with every analytic hypothesis
discharged from `Limit.MemPhysHkEll` and periodicity.

Regime: every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem physMomentCoeff_shear_of_memPhysHkEll {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i)) (t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun z v => u (z + t • euclideanToX v) v) α k eta
      = physMomentCoeff u α k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  have hushear : MemPhysHkEll K L (fun z v => u (z + t • euclideanToX v) v) :=
    memPhysHkEll_shear hper hu t
  exact physMomentCoeff_shear t α hper hu.contDiff.continuous
    (integrable_physMoment_of_memPhysHkEll hα hslack hu)
    (integrable_physMoment_of_memPhysHkEll hα hslack hushear) k eta

end

end Limit

end LandauDamping
