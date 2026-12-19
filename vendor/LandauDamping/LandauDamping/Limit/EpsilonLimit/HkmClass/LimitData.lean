import LandauDamping.Limit.EpsilonLimit.HkmClass.S3Limit
import LandauDamping.Limit.EpsilonLimit.ConjSym

/-!
# R9 Stage 3 — what the `ε`-limit family is now known to satisfy, in one statement

`MATH-R9-limit-class-membership` itemizes `Limit.HkmSolution` at the `ε` limit as five things:
(i) the velocity-moment naming identity, (ii) conjugate symmetry of the zeroth moment, (iii) the
two `S3` fibre bundles, (iv) the `L²`/finiteness/size data, and (v) the per-moment equation at
`α ≠ 0`.

This module states (i)–(iv) **together**, at the `ε`-limit family, so that the residual is exactly
readable off one signature.  Nothing here is new mathematics: every conjunct is a landed theorem
of `HkmClass/{Naming, MomentL2, S3Limit}.lean` or of `EpsilonLimit/ConjSym.lean`.  What the
assembly adds is the arithmetic bookkeeping — a *single* budget `m + 1 + q ≤ ⌊P.m⌋` with `d < 2q`
serving all four — and the disclosure of the gap that remains.

## The one gap, exactly, and the one that closed

1. **`hareg` is gone.**  It used to be a hypothesis here: `ContDiff ℝ ∞` of the limiting zeroth
   fibre, which the `ε` limit does not supply and never will, since that fibre's
   `η`-derivatives are the limiting moments and the retained range is finite by design.  Item (a)
   of `MATH-R9-limit-class-membership` removed it at the root, by finitizing
   `FieldTrace.S3RegX`'s regularity clause to the finitely many derivatives its `L^p` clauses
   actually use; `EpsilonLimitSetup.contDiff_limitMomentRep` then supplies that clause outright.
   The cost is one order of budget: the single arithmetic side condition is now
   `m + 2 + q ≤ ⌊P.m⌋` where it read `m + 1 + q ≤ ⌊P.m⌋`.
2. **The moment range is `m`, not `⌊P.m⌋`.**  The Sobolev sup trace that produces the limit costs
   `q > d/2` velocity moments, so the `ε` limit is controlled on a range shorter than the class's
   own by at least `q + 3`.  `Limit.UnregClass` pins its range at `⌊P.m⌋`, so these conjuncts are
   *not* literally its fields.  This is item (b) of `MATH-R9-limit-class-membership` and is open.

Both are recorded there, together with the separately scoped item (v), the per-moment equation at
`α ≠ 0`, which this module does not touch.

## Interval and regime

One horizon time `t ∈ [0, T]`, every lattice mode, every velocity frequency, every Sobolev weight
order `ρ ≥ 0`; the moment range is `|β| ≤ m` with `m + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **Items (i)–(iv) of `MATH-R9-limit-class-membership`, at the `ε`-limit family, in one
statement.**

In order: the velocity-moment naming identity; conjugate symmetry of the limiting zeroth moment;
the fibre `S3` bundle at every Sobolev weight `ρ ≥ 0`; fibrewise weighted `L²` integrability of
every retained limiting moment; finiteness of its weighted coefficient square; and the numerical
size bound, with an explicit constant.

Read the module docstring for the one disclosed gap — the moment range `m` in place of the
class's `⌊P.m⌋` — and `MATH-R9-limit-class-membership` for item (v), the per-moment equation,
which is out of scope here.  **`hareg` is no longer a hypothesis**: item (a) of that entry closed
on 2026-09-06.

Faithfulness: weaker: this is `Limit.UnregClass`'s regularity/size half read at the `ε`-limit
family on the **budgeted** moment range `|β| ≤ m` with `m + 2 + q ≤ ⌊P.m⌋`, rather than on the
class's own range `⌊P.m⌋`, and with the explicit constant
`√(gevreyCoeffBound …)` in place of the class parameter `M`; the class fields `hS3`/`hS3mid` are
the case `ρ = q₀` and `ρ = p_mid` of the third conjunct. -/
theorem EpsilonLimitSetup.limitMomentRep_class_data {P : LDParameters d} (D : EpsilonLimitSetup P)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (s : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.S eps).a s 0 (-k) (-eta) = (starRingEnd ℂ) ((D.S eps).a s 0 k eta))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q m : ℕ} (hq : d < 2 * q)
    (hbudget : m + 2 + q ≤ Nat.floor P.m)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d m) (fun beta => D.limitMomentRep beta t)
      ∧ (∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
          D.limitCoeffRep t (-k) (-eta) = (starRingEnd ℂ) (D.limitCoeffRep t k eta))
      ∧ (∀ k : LatticeVec d, S3RegX m (fun zeta : X d =>
          ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
            * D.limitCoeffRep t k (xToEuclidean zeta)))
      ∧ (∀ beta ∈ multiIndexLeDeg d m, ∀ k : LatticeVec d,
          Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight rho 0 0 k xi * ‖D.limitMomentRep beta t k xi‖) ^ 2)
            (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (∀ beta ∈ multiIndexLeDeg d m,
          weightedCoeffSq (sobolevWeight rho)
            (mixedCoeffUncurry (D.limitMomentRep beta t)) ≠ ⊤)
      ∧ (∑ beta ∈ multiIndexLeDeg d m,
            sobolevNormQ rho (mixedCoeffUncurry (D.limitMomentRep beta t))
          ≤ ((multiIndexLeDeg d m).card : ℝ)
              * Real.sqrt (gevreyCoeffBound d (gevreyMomentSupConst d P q t D.M)
                  (lam P t) P.s rho)) := by
  refine ⟨D.isVelocityMomentFamilyOn_limitMomentRep hq ht (by omega),
    fun k eta => D.limitCoeffRep_conj hconj t k eta,
    fun k => D.s3RegX_limitCoeffRep ht hq hbudget hrho k, ?_, ?_,
    D.sum_sobolevNormQ_limitMomentRep_le ht hq (by omega) hrho⟩
  · intro beta hbeta k
    rw [mem_multiIndexLeDeg] at hbeta
    exact D.integrable_limitMomentRep_fibre_sq ht hq (by omega) hrho k
  · intro beta hbeta
    rw [mem_multiIndexLeDeg] at hbeta
    exact D.weightedCoeffSq_limitMomentRep_ne_top ht hq (by omega) hrho

end

end Limit

end LandauDamping
