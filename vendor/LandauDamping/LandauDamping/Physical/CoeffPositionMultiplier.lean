import LandauDamping.Physical.LatticeEnvelope
import LandauDamping.Physical.MomentShear

/-!
# The position multiplier on `physCoeff`, with fibrewise hypotheses

`Limit.physCoeff_iteratedPositionDeriv` is the landed position multiplier

    physCoeff (∂_{x_j}^n u) k ξ = (i k_j)^n · physCoeff u k ξ ,

and it goes through `Limit.physCoeff_coordDerivX`, whose `Limit.PositionMultiplierHyp` package asks
for a dominating function **uniform in the position variable**.  A physical competitor does not
supply that fibrewise, which is why blueprint amendment A5 weakened item 19.12 in the first place.

This module proves the same identity with hypotheses the class *does* supply.  The route is the
Fubini swap `Limit.physCoeff_eq_velocityAnalysis_boxCoeff`, which turns `physCoeff` into a single
velocity transform of `v ↦ boxCoeff (u(·,v)) k`: the position multiplier can then be applied
**fibrewise in the velocity**, where it is `Limit.boxCoeff_iterate_coordDerivX` and needs only
continuity, periodicity and differentiability — no dominating function at all.

## Regime

Every `d`, `j`, `m`, `k`, `ξ`; `u` fibrewise `C^{m+1}` and `2π`-periodic in position, with `u` and
its `m`-fold pure position derivative jointly integrable on `Q_d × ℝ^d`.  The moment form adds the
class's own moment budget.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Pulling a constant out of the velocity transform -/

/-- A scalar factors out of `Limit.velocityAnalysis`, unconditionally. -/
theorem velocityAnalysis_const_mul (c : ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis (fun v => c * g v) xi = c * velocityAnalysis g xi := by
  rw [velocityAnalysis_def, velocityAnalysis_def]
  have hpull : (∫ v : EuclideanSpace ℝ (Fin d),
        c * (g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))))
      = c * ∫ v : EuclideanSpace ℝ (Fin d),
          g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) :=
    MeasureTheory.integral_const_mul c
      (fun v : EuclideanSpace ℝ (Fin d) =>
        g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))))
  rw [← hpull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  ring

/-! ## The multiplier -/

/-- **The iterated position multiplier, with fibrewise hypotheses.**

    physCoeff (∂_{x_j}^m u) k ξ = (i k_j)^m · physCoeff u k ξ .

Same conclusion as `Limit.physCoeff_iteratedPositionDeriv`, but the hypotheses are the ones a
physical competitor meets: fibrewise smoothness and periodicity in position, and joint
integrability of `u` and of the derivative.  No dominating function uniform in position appears.

Regime: every `d`, `j`, `m`, `k`, `ξ`. -/
theorem physCoeff_iteratedPositionDeriv_of_fibre (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hd : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (iteratedPositionDeriv j m u) k xi
      = (Complex.I * ((k j : ℝ) : ℂ)) ^ m * physCoeff u k xi := by
  classical
  have hswapU := physCoeff_eq_velocityAnalysis_boxCoeff hu k xi
  have hswapD := physCoeff_eq_velocityAnalysis_boxCoeff hd k xi
  have hfibre : ∀ v : EuclideanSpace ℝ (Fin d),
      boxCoeff (fun x : X d => iteratedPositionDeriv j m u x v) k
        = (Complex.I * ((k j : ℝ) : ℂ)) ^ m * boxCoeff (fun x : X d => u x v) k := by
    intro v
    have hfun : (fun x : X d => iteratedPositionDeriv j m u x v)
        = (CoordSobolev.coordDerivX j)^[m] (fun x : X d => u x v) := rfl
    rw [hfun]
    exact boxCoeff_iterate_coordDerivX j m (hfib v) (hper v) k
  rw [hswapD, hswapU]
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) =>
        boxCoeff (fun x : X d => iteratedPositionDeriv j m u x v) k)
      = fun v : EuclideanSpace ℝ (Fin d) =>
        (Complex.I * ((k j : ℝ) : ℂ)) ^ m * boxCoeff (fun x : X d => u x v) k := funext hfibre
  rw [hfun, velocityAnalysis_const_mul]

/-! ## …at a velocity moment -/

/-- **The position multiplier at a velocity moment**, for a member of the physical class:

    physMomentCoeff (∂_{x_j} u) α k ξ = i k_j · physMomentCoeff u α k ξ .

The weight commutes with the position derivative (`Limit.iteratedPositionDeriv_const_mul`), so this
is the previous theorem at the moment `v^α u`, with the two integrability hypotheses supplied by
`LandauDamping/Physical/ClassPositionDeriv.lean`.

Regime: every `d`, `K`, `L`, `α`, `j`, `k`, `ξ` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem physMomentCoeff_coordDerivX_of_memPhysHkEll {K L : ℕ} (hK : 2 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun x v => CoordSobolev.coordDerivX j (fun y : X d => u y v) x) α k xi
      = Complex.I * ((k j : ℝ) : ℂ) * physMomentCoeff u α k xi := by
  classical
  set W : X d → EuclideanSpace ℝ (Fin d) → ℂ := fun x v =>
    CylinderFourier.velMonomial α v * u x v with hW
  -- the moment is fibrewise `C²` and periodic in position
  have hWjoint : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => W p.1 p.2) := by
    refine (contDiff_physMoment α hu.contDiff).of_le ?_
    exact_mod_cast hK
  have hWfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) fun x : X d => W x v := by
    intro v
    have hinc : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞)
        (fun x : X d => ((x, v) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    have h := hWjoint.comp hinc
    have hnum : (1 + 1 : ℕ) = (2 : ℕ) := by omega
    rw [hnum]
    exact h
  have hWper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => W x v := by
    intro v m x
    have h : u (x + twoPiShift m) v = u x v := hper v m x
    rw [hW]
    change CylinderFourier.velMonomial α v * u (x + twoPiShift m) v
      = CylinderFourier.velMonomial α v * u x v
    rw [h]
  have hWint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => W p.1 p.2)
      (physProdMeasure d) := integrable_physMoment_of_memPhysHkEll hα hslack hu
  have hWd : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j 1 W p.1 p.2) (physProdMeasure d) :=
    integrable_iteratedPositionDeriv_physMoment (m := 1) hu (by omega) hα hslack j
  have hmul := physCoeff_iteratedPositionDeriv_of_fibre j 1 hWfib hWper hWint hWd k xi
  -- the moment of the position derivative IS the position derivative of the moment
  have hufib : ∀ w : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) fun y : X d => u y w := by
    intro w
    have hjoint : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
      refine hu.contDiff.of_le ?_
      exact_mod_cast (by omega : (1 : ℕ) ≤ K)
    have hinc : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun y : X d => ((y, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hjoint.comp hinc
  have hcomm : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v
          * CoordSobolev.coordDerivX j (fun y : X d => u y v) x)
      = iteratedPositionDeriv j 1 W := by
    funext x v
    have h := iteratedPositionDeriv_const_mul j 1
      (c := fun w : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α w)
      (u := u) hufib x v
    rw [hW]
    exact h.symm
  have hlhs : physMomentCoeff
      (fun x v => CoordSobolev.coordDerivX j (fun y : X d => u y v) x) α k xi
      = physCoeff (iteratedPositionDeriv j 1 W) k xi := by
    rw [physMomentCoeff, ← hcomm]
  rw [hlhs, hmul, pow_one, physMomentCoeff, hW]

end

end Limit

end LandauDamping
