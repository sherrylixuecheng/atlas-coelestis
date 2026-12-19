import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOrder
import LandauDamping.Limit.Profile.UnregOn

/-!
# R9 items (b1) and (b2) at the `ε` limit — the horizon-indexed solution concept is inhabited

`Limit/Profile/UnregOn.lean` introduces `Limit.UnregProfileSolutionOn`, the horizon- and
moment-range-restricted sibling of `Limit.UnregProfileSolution`, and
`Limit/CauchyRepair/UniqClass.lean`'s `hareg` is finite-order since 2026-09-06. This module cashes
both at the `ε` limit.

## What lands here

* `Limit.EpsilonLimitSetup.contDiff_limitCoeffRep` — `Limit.UnregClass.hareg`'s **finitized** shape
  at the limiting zeroth fibre, unconditionally, at the budgeted order. This is the last of the
  eight solution-side class fields; the other seven are
  `EpsilonLimitSetup.unregClass_solution_data` (`HkmClass/ClassOrder.lean`).
* `Limit.EpsilonLimitSetup.aestronglyMeasurable_limitMomentRep` — product-measure measurability of
  every retained limiting moment, from the fibrewise continuity the Gevrey bundle already carries.
* `Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` — **the `ε`-limit family inhabits
  `Limit.UnregProfileSolutionOn`** at the reduced parameter bundle
  `Limit.momentOrderParameters P n hn`, with all seven fields discharged.

That last statement is what item (b2) was for: before it, no unregularized solution concept in this
repository could be inhabited at the `ε` limit at all, because `UnregProfileSolution.hvel` and
`heqn` quantify over times and multi-indices the limit does not reach.

## The one hypothesis it carries, and it is not (b1) or (b2)

`hf0bd` and `hf0line` — a sup bound and a one-step naming identity for the equilibrium's
**higher** velocity moments. `Limit.EquilibriumClass` controls `f̂⁰` and its first derivative only,
so these are exactly `MATH-R9-equilibrium-higher-moments`, item (b4), inherited verbatim from
`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` and not introduced here.

## What is still missing for a `Limit.UnregClass` at the limit, exactly

Three groups, and none of them is (b1) or (b2):

1. **The parameter fields** `hq0`, `hN`, `hCW`, `hgam`, `hW`, `hWconj` — hypotheses on `q₀`, on the
   integer bookkeeping and on the potential, not statements about the solution. They are inputs.
2. **The equilibrium-side fields** `hf0meas`, `hf0fin`, `hf0bound` — the datum's measurability,
   finiteness and `X_mid` size at the intermediate order. Same family as (b4).
3. **A horizon-indexed class.** `Limit.UnregClass` asserts `hbconj`, `hareg`, `hS3`, `hS3mid`,
   `hL2`, `hfin` at **every real `t`**, while every one of them is available at the limit only on
   `Set.Icc 0 T` — the `ε` limit is a `Filter.limUnder` and takes a junk value off the horizon. So
   the horizon mismatch item (b2) removed from the *solution* concept is still present in the
   *class*, and closing it needs an `UnregClassOn` indexed by `UnregProfileSolutionOn`. That is a
   pure re-index with no mathematical content, and it is deliberately not done here because the
   uniqueness theorem it would feed is blocked by item (b3) regardless
   (`MATH-P15a-uniqueness-assembly` residuals (a) and (b), which are pair-level).

## Interval and regime

The closed horizon `t ∈ [0, T]` for the regularity and measurability statements, the **open**
`(0, T)` for the equation; the moment order is `n` with `n + 1 + q ≤ ⌊P.m⌋` and `d < 2q`, and
`n > d/2` for the reduced bundle to be well-formed.

## Source

Register entry `MATH-R9-limit-class-membership`, items (b1) and (b2);
`_formalization/r9_hareg_horizon.blueprint.md` Stages 1–3.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## `hareg` at the limit, finitized -/

/-- **`Limit.UnregClass.hareg`'s shape at the `ε`-limit zeroth fibre.**

`EpsilonLimitSetup.contDiff_limitMomentRep_zero` read through the identification
`limitMomentRep 0 t = limitCoeffRep t`, so that the statement is about the object every
`UnregClass` field is written in.

The order `m + 2` is exactly what the finitized `hareg` asks for at retained moment order `m`, and
it is not more than the limit has: the limiting fibre's `η`-derivatives *are* the limiting moments,
so `C^∞` is unavailable at any budget and `C^{m+2}` is the whole of what the budget
`m + 2 + q ≤ ⌊P.m⌋` buys. See `MATH-R9-limit-class-membership` items (a) and (b1).

Faithfulness: weaker: `UnregClass.hareg`'s shape at the **budgeted** moment order `m` with
`m + 2 + q ≤ ⌊P.m⌋` and on the horizon `t ∈ [0, T]`, rather than at the class's own order `⌊P.m⌋`
and at every real `t`. -/
theorem EpsilonLimitSetup.contDiff_limitCoeffRep {P : LDParameters d} (D : EpsilonLimitSetup P)
    {q m : ℕ} (hq : d < 2 * q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (hbudget : m + 2 + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
      (fun zeta : X d => D.limitCoeffRep t k (xToEuclidean zeta)) := by
  have hzero : D.limitMomentRep 0 t = D.limitCoeffRep t :=
    D.limitMomentRep_zero hq (by omega) ht
  have h := D.contDiff_limitMomentRep_zero hq ht hbudget k
  rwa [hzero] at h

/-! ## Measurability of the retained limiting moments -/

/-- **Every retained limiting moment is product-measurable.**

The Gevrey bundle `EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep` already carries fibrewise
*continuity*, and `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice` glues the
fibres because the lattice factor of `CoeffIndex d d` is countable and discrete
(`MATH-coeffmeasure-fibrewise`).

The budget is not decoration: off the retained range `limitMomentRep` is a `Filter.limUnder` whose
convergence was never proved, i.e. Mathlib's junk value, and a junk value is not a measurable
function of `(k, η)`.

Faithfulness: weaker: `UnregProfileSolution.hmeas`'s shape at the retained moments and on the
horizon, rather than at every multi-index and every real time. -/
theorem EpsilonLimitSetup.aestronglyMeasurable_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    AEStronglyMeasurable (mixedCoeffUncurry (D.limitMomentRep beta t)) (coeffMeasure d d) :=
  CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice
    (fun k => (D.continuous_limitMomentRep_freq hq ht hbeta k).aestronglyMeasurable)

/-! ## The horizon-indexed solution concept, inhabited at the limit -/

/-- **The `ε`-limit family is an `UnregProfileSolutionOn` at the reduced parameter bundle.**

All seven fields, discharged from what is already landed:

| field | source |
|---|---|
| `a` | `fun t β ↦ EpsilonLimitSetup.limitMomentRep β t` |
| `f0` | `EpsilonLimitSetup.f0`, i.e. the common equilibrium of every scale |
| `hf0vel` | `RegProfileSolution.hf0vel` at any scale (`EpsilonLimitSetup.S_f0_eq`) |
| `hf0hom` | `EpsilonLimitSetup.f0_eq_zero_of_ne` |
| `hvel` | `EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep` (`HkmClass/Naming.lean`) |
| `hmeas` | `EpsilonLimitSetup.aestronglyMeasurable_limitMomentRep` above |
| `heqn` | `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_heqn_shape` (item (c), landed) |

This is the statement item (b2) of `MATH-R9-limit-class-membership` exists to make possible: the
landed `Limit.UnregProfileSolution` cannot be inhabited here at any budget, because its `hvel`
quantifies over all real times and all multi-indices and its `heqn` over all `0 ≤ t`, while the
limit reaches `Set.Icc 0 T` / `Set.Ioo 0 T` and the retained range only.

Faithfulness: weaker: inhabitation of the horizon-indexed sibling
`Limit.UnregProfileSolutionOn` at the **reduced** bundle `momentOrderParameters P n hn` with
`n + 1 + q ≤ ⌊P.m⌋`, not of the landed `Limit.UnregProfileSolution` at `P`; and under the two
equilibrium hypotheses `hf0bd`, `hf0line` of `MATH-R9-equilibrium-higher-moments`, inherited from
`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`. -/
theorem EpsilonLimitEquationSetup.unregProfileSolutionOn_limit {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q n : ℕ} (hq : d < 2 * q)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hbudget : n + 1 + q ≤ Nat.floor P.m) {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ n + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < n + 1 → ∀ (i : Fin d) (mm : LatticeVec d)
      (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau) :
    ∃ U : UnregProfileSolutionOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
        D.toEpsilonLimitSetup.T,
      U.a = (fun t beta => D.toEpsilonLimitSetup.limitMomentRep beta t)
        ∧ U.f0 = D.toEpsilonLimitSetup.f0 := by
  classical
  refine ⟨{ a := fun t beta => D.toEpsilonLimitSetup.limitMomentRep beta t
            f0 := D.toEpsilonLimitSetup.f0
            hf0vel := ?_
            hf0hom := ?_
            hvel := ?_
            hmeas := ?_
            heqn := ?_ }, rfl, rfl⟩
  · exact (D.toEpsilonLimitSetup.S 0).hf0vel
  · exact fun alpha k hk eta => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hk eta
  · intro t ht
    rw [floor_momentOrderParameters_m]
    exact D.toEpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep hq ht (by omega)
  · intro t ht beta hbeta
    rw [floor_momentOrderParameters_m, mem_multiIndexLeDeg] at hbeta
    exact D.toEpsilonLimitSetup.aestronglyMeasurable_limitMomentRep hq ht (by omega)
  · intro t ht gamma hgamma k eta
    rw [floor_momentOrderParameters_m, mem_multiIndexLeDeg] at hgamma
    exact D.hasDerivAt_limitMomentRep_heqn_shape (N := n + 1) hq (by omega) hf0bd hf0line
      (fun s beta => D.toEpsilonLimitSetup.limitMomentRep beta s) rfl (by omega) ht k eta

end

end Limit

end LandauDamping
