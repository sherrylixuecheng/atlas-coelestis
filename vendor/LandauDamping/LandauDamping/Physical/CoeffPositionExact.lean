import LandauDamping.Physical.CoeffPositionMultiplier

/-!
# The iterated position multiplier at **exactly** the differentiation order

`Limit.boxCoeff_iterate_coordDerivX` (`Physical/PositionSup.lean`) proves

    boxCoeff (∂_{xⱼ}^m w) k = (i kⱼ)^m · boxCoeff w k

from `w ∈ C^{m+1}`, and `Limit.physCoeff_iteratedPositionDeriv_of_fibre`
(`Physical/CoeffPositionMultiplier.lean`) inherits that `m + 1`.  One order of that is slack, and
**the slack is not affordable**: the Layer C size fields need the multiplier at
`m = physClassFloorK d = 5d + 6`, which is exactly the regularity `Limit.MemPhysHkEll K L` gives
at the floor `physClassFloorK d ≤ K`.  Asking for `C^{m+1}` there would force `K ≥ 5d + 7` — a
further strengthening of the uniqueness class on top of the one `MATH-R10-physical-class-order`
already records, and therefore a narrowing of the set of competitors the public theorem covers.

This module removes the slack.  The counting is: one integration by parts at the top needs the
inner iterate `∂_{xⱼ}^{m-1} w` to be `C¹` — continuous, everywhere differentiable, and with a
continuous coordinate derivative, which is exactly `Limit.boxCoeff_coordDerivX`'s four
hypotheses — and `∂_{xⱼ}^{m-1} w ∈ C¹` is `w ∈ C^m`.  The landed proof asks the inner iterate for
`C²` instead, which is where the extra order comes from.

Nothing else changes: the proof is the landed one with a sharper regularity budget, and the two
statements are otherwise identical.

## Main declarations

* `Limit.boxCoeff_iterate_coordDerivX_exactOrder` — the box multiplier from `C^m`.
* `Limit.physCoeff_iteratedPositionDeriv_exactOrder` — the mixed multiplier from fibrewise `C^m`,
  fibrewise periodicity, and the two joint integrabilities.

## Regime

Every `d`, `j`, `m`, `k`, `ξ`; `w` (resp. every position fibre of `u`) of class `C^m` and
`2π`-periodic, and `u` together with `∂_{xⱼ}^m u` integrable on `Q_d × ℝ^d`.

## Fidelity

Helpers; no source label, hence no `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **The position multiplier, iterated, at exactly the differentiation order.**

    boxCoeff (∂_{xⱼ}^m w) k = (i kⱼ)^m · boxCoeff w k ,

for `w` of class `C^m` (not `C^{m+1}`) and `2π`-periodic.  See the module docstring for why the
extra order is not affordable.

Regime: every `d`, `j`, `m`, `k`; `w` of class `C^m` and `2π`-periodic. -/
theorem boxCoeff_iterate_coordDerivX_exactOrder (j : Fin d) :
    ∀ (m : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) w → PeriodicX2pi w →
      ∀ k : LatticeVec d,
        boxCoeff ((CoordSobolev.coordDerivX j)^[m] w) k
          = (Complex.I * ((k j : ℝ) : ℂ)) ^ m * boxCoeff w k := by
  intro m
  induction m with
  | zero =>
    intro w _ _ k
    simp
  | succ m ih =>
    intro w hw hper k
    -- the inner `m`-fold iterate is `C¹`, which is exactly the four hypotheses of the one-step
    -- multiplier
    have hwm : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((CoordSobolev.coordDerivX j)^[m] w) := by
      refine contDiff_iterate_coordDerivX_natOrder j m 1 ?_
      have hmm : (m + 1 : ℕ) = (m + 1 : ℕ) := rfl
      exact hw
    have hpm : PeriodicX2pi ((CoordSobolev.coordDerivX j)^[m] w) := by
      refine periodicX2pi_iterate_coordDerivX j m 0 ?_ hper
      have hmm : (m + (0 + 1) : ℕ) = (m + 1 : ℕ) := by omega
      rw [hmm]
      exact hw
    have hcont : Continuous ((CoordSobolev.coordDerivX j)^[m] w) := hwm.continuous
    have hdiff : ∀ x : X d, DifferentiableAt ℝ ((CoordSobolev.coordDerivX j)^[m] w) x :=
      fun x => (hwm.differentiable (by exact_mod_cast Nat.one_ne_zero)) x
    have hdcont : Continuous
        (CoordSobolev.coordDerivX j ((CoordSobolev.coordDerivX j)^[m] w)) := by
      have h0 : ContDiff ℝ ((0 : ℕ) : WithTop ℕ∞)
          (CoordSobolev.coordDerivX j ((CoordSobolev.coordDerivX j)^[m] w)) :=
        contDiff_coordDerivX_natOrder j hwm
      exact h0.continuous
    have hstep := boxCoeff_coordDerivX j hcont hpm hdiff hdcont k
    have hIH := ih (w := w) (hw.of_le (by exact_mod_cast Nat.le_succ m)) hper k
    rw [Function.iterate_succ_apply', hstep, hIH, pow_succ]
    ring

/-- **The mixed position multiplier at exactly the differentiation order.**

    physCoeff (∂_{xⱼ}^m u) k ξ = (i kⱼ)^m · physCoeff u k ξ ,

with fibrewise `C^m` regularity where `Limit.physCoeff_iteratedPositionDeriv_of_fibre` asks for
`C^{m+1}`.  Everything else is that proof verbatim: the Fubini swap
`Limit.physCoeff_eq_velocityAnalysis_boxCoeff` on both sides, then the box multiplier on each
velocity fibre, then `Limit.velocityAnalysis_const_mul`.

Regime: every `d`, `j`, `m`, `k`, `ξ`; every fibre of `u` in `C^m` and `2π`-periodic, `u` and
`∂_{xⱼ}^m u` integrable on `Q_d × ℝ^d`. -/
theorem physCoeff_iteratedPositionDeriv_exactOrder (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) fun x : X d => u x v)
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
    exact boxCoeff_iterate_coordDerivX_exactOrder j m (hfib v) (hper v) k
  rw [hswapD, hswapU]
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) =>
        boxCoeff (fun x : X d => iteratedPositionDeriv j m u x v) k)
      = fun v : EuclideanSpace ℝ (Fin d) =>
        (Complex.I * ((k j : ℝ) : ℂ)) ^ m * boxCoeff (fun x : X d => u x v) k := funext hfibre
  rw [hfun, velocityAnalysis_const_mul]

end

end Limit

end LandauDamping
