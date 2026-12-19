import LandauDamping.Limit.EpsilonLimit.HkmClass.Naming

/-!
# The velocity-moment naming identity at the `ε` limit, at a **shifted** base index

`HkmClass/Naming.lean` proves `∂_η^β â_0 = i^{|β|} â_β` for the `ε`-limit family, i.e. the naming
identity read off the **zeroth** moment.  Two-index consumers need it read off `â_α` for `α ≠ 0`:

    ∂_η^β (v^α f)^ = i^{|β|} (v^{α+β} f)^ ,      |α| + |β| ≤ m .

This module supplies exactly that, and it is the fact
`_formalization/deferrals.yaml#MATH-R6-scatteringdata-unconstructed` names as *"a finite,
TRUNCATED moment-naming identity for `limitCoeffRep`'s retained hierarchy … not the untruncated
`IsVelocityMomentFamily`/`hvelAll`"*.  It is the two-index shape `Limit.ScatteringData.hvelAll`
now asks for, at the reduced parameter bundle `Limit.momentOrderParameters P m hm` (whose retained
range is literally `m`, `Limit.floor_momentOrderParameters_m`).

## Why this is not `Limit.isVelocityMomentFamilyOn_shift`

`HkmClass/Shift.lean`'s shift lemma routes through `Limit.iteratedCoordDerivX_moment`, whose
`hareg` hypothesis is `ContDiff ℝ ∞` of the zeroth fibre.  The `ε`-limit fibre is **never** `C^∞`:
its `η`-derivatives are the limiting moments, and the retained range is finite by design (see
`HkmClass/Fold.lean`'s opening paragraph).  So the shift is redone here through
`Limit.iteratedCoordDerivX_of_step`, applied to the *shifted family* `γ ↦ â_{α+γ}` — whose zeroth
member is `â_α` and whose one-step equations are `HkmClass/Naming.lean`'s
`coordDerivX_limitMomentRep` at the shifted base index.  No smoothness beyond first
differentiability at each order used, and no Clairaut.

## The budget

One budget serves everything, and it is `Naming.lean`'s own: `m + 1 + q ≤ ⌊P.m⌋` with `d < 2q`.
The shift spends nothing extra — the family `γ ↦ â_{α+γ}` is differentiable and steps wherever
`|α| + |γ| ≤ m`, which is what `|α| + |β| ≤ m` buys.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode, every velocity frequency.  Both side
conditions are conditions on the parameters, not on the solution.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox Set

noncomputable section

variable {d : ℕ}

/-- **The velocity-moment naming identity at the `ε` limit, at an arbitrary retained base
index.**

    ∂_η^β â_α(t, k, ·)  =  i^{|β|} · â_{α+β}(t, k, ·)  ,      |α| + |β| ≤ m ,

for the pointwise limiting family `Limit.EpsilonLimitSetup.limitMomentRep`, at every horizon time
and every lattice mode, whenever `d < 2q` and `m + 1 + q ≤ ⌊P.m⌋`.

`EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep` is the case `α = 0`; this is the form
the *two-index* consumers ask for — `Limit.ScatteringData.hvelAll` and, through it,
`Limit.trace_shift_le`, which reads the Sobolev sup-embedding at the current's base index `e_j`.

Faithfulness: exact (`run_acceleration.md` §1.1's naming predicate at a shifted base index, at the
`ε` limit, on the truncated range `|α| + |β| ≤ m`). -/
theorem EpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q m : ℕ} (hq : d < 2 * q) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (hbudget : m + 1 + q ≤ Nat.floor P.m)
    {alpha beta : Fin d → ℕ} (halphabeta : (∑ i, alpha i) + (∑ i, beta i) ≤ m)
    (k : LatticeVec d) :
    iteratedCoordDerivX beta (fun zeta : X d => D.limitMomentRep alpha t k (xToEuclidean zeta))
      = fun zeta : X d =>
          Complex.I ^ (∑ i, beta i) * D.limitMomentRep (alpha + beta) t k (xToEuclidean zeta) := by
  classical
  have hsum : ∀ gamma : Fin d → ℕ, (∑ i, ((alpha + gamma : Fin d → ℕ)) i)
      = (∑ i, alpha i) + ∑ i, gamma i := fun gamma => sum_add_multiIndex alpha gamma
  have hbud : ∀ gamma : Fin d → ℕ, (∑ i, gamma i) ≤ (∑ i, beta i) →
      (∑ i, ((alpha + gamma : Fin d → ℕ)) i) + 1 + q ≤ Nat.floor P.m := by
    intro gamma hgamma
    rw [hsum gamma]
    omega
  have hdiff : ∀ gamma : Fin d → ℕ, (∑ i, gamma i) ≤ (∑ i, beta i) →
      Differentiable ℝ
        (fun zeta : X d => D.limitMomentRep (alpha + gamma) t k (xToEuclidean zeta)) :=
    fun gamma hgamma => D.differentiable_limitMomentRep hq ht (hbud gamma hgamma) k
  have hstep : ∀ gamma : Fin d → ℕ, (∑ i, gamma i) < (∑ i, beta i) → ∀ i : Fin d,
      coordDerivX i
          (fun zeta : X d => D.limitMomentRep (alpha + gamma) t k (xToEuclidean zeta))
        = fun zeta : X d => Complex.I
            * D.limitMomentRep (alpha + (gamma + Pi.single i (1 : ℕ))) t k (xToEuclidean zeta) := by
    intro gamma hgamma i
    have hcoord := D.coordDerivX_limitMomentRep hq ht (hbud gamma hgamma.le) k i
    rw [hcoord, add_assoc]
  have hmain := iteratedCoordDerivX_of_step (m := ∑ i, beta i)
    (fun gamma => fun zeta : X d => D.limitMomentRep (alpha + gamma) t k (xToEuclidean zeta))
    hdiff hstep (γ := beta) le_rfl
  simpa using hmain

end

end Limit

end LandauDamping
