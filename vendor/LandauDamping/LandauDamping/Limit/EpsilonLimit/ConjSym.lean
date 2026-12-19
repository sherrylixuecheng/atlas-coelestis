import LandauDamping.Limit.EpsilonLimit.PointwiseRep
import LandauDamping.Limit.Existence.Barrier.ConjSymmetry

/-!
# R9 Stage 0 — conjugate symmetry of the ε-limit zeroth-moment representative

`Limit.conjSymmetric_of_duhamel` (`Limit/Existence/Barrier/Main.lean`) propagates conjugate
symmetry `c(−k,−η) = conj(c(k,η))` — equivalently `Limit.conjRefl c = c` — from the datum to each
*regularized* solution, and `Limit.exists_epsilonLimitSetup_of_classes`
(`Limit/EpsilonLimit/Instance.lean`) already returns it as a conjunct of its existential, at
**every real time**, for the constructed family.

What was missing is the same statement for the ε-**limit** representative
`Limit.EpsilonLimitSetup.limitCoeffRep`.  This module supplies it, by the obvious limit-transfer
argument: conjugate symmetry is a closed pointwise condition, `limitCoeffRep` is the pointwise
limit of the regularized zeroth moments (`regZeroMoment_tendsto_limitCoeffRep`), and conjugation
is continuous, so the two limits agree by uniqueness of limits in a Hausdorff space.

Outside the horizon `[0,T]` the representative is totalized by `0`, where the identity is trivial;
this is why the conclusion holds at **every** real `t` rather than only on `[0,T]`.

## Why this is wanted

`eq:P15a-exact-cancel`'s exact-cancellation mechanism (`Limit.bareFieldCoeff_conj`,
`Limit/CauchyRepair/Cancellation.lean`) consumes conjugate symmetry of the field-generating
coefficient as its hypothesis `hbconj`.  Every consumer at the regularized level discharges it
from `RegClassUniq.hbconj`; at the ε-limit there was no such fact, which is register entry
`MATH-R8-reconstruction-real-valued`.

## Interval and regime

Every real `t` (not merely the horizon), every `d`, every lattice mode `k` and every velocity
frequency `η`; no regularization parameter survives in the conclusion.  The hypothesis is read
only at **positive** scales, which is the only range at which `EpsilonLimitSetup` asserts anything
about its members.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Filter PeriodicBox Set

open scoped ComplexConjugate Topology

noncomputable section

variable {d : ℕ}

/-- **R9 Stage 0.**  Conjugate symmetry transfers from the regularized zeroth moments to the
ε-limit representative.

The hypothesis `hconj` is exactly the fifth conjunct returned by
`Limit.exists_epsilonLimitSetup_of_classes`, read through that theorem's final conjunct
`(Dset.S eps).a t alpha = (S eps).a t alpha`; see `limitCoeffRep_conjRefl` for the packaged form. -/
theorem EpsilonLimitSetup.limitCoeffRep_conj {P : LDParameters d} (D : EpsilonLimitSetup P)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.S eps).a t 0 (-k) (-eta) = conj ((D.S eps).a t 0 k eta))
    (t : ℝ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    D.limitCoeffRep t (-k) (-eta) = conj (D.limitCoeffRep t k eta) := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) D.T
  · -- Inside the horizon: both sides are limits of the same net along `𝓝[>] 0`.
    have hlhs : Tendsto (fun eps : ℝ => (D.S eps).a t 0 (-k) (-eta)) (𝓝[Set.Ioi 0] 0)
        (𝓝 (D.limitCoeffRep t (-k) (-eta))) :=
      D.regZeroMoment_tendsto_limitCoeffRep ht (-k) (-eta)
    have hconjTendsto : Tendsto (fun eps : ℝ => conj ((D.S eps).a t 0 k eta))
        (𝓝[Set.Ioi 0] 0) (𝓝 (conj (D.limitCoeffRep t k eta))) :=
      (Complex.continuous_conj.tendsto _).comp (D.regZeroMoment_tendsto_limitCoeffRep ht k eta)
    have hrhs : Tendsto (fun eps : ℝ => (D.S eps).a t 0 (-k) (-eta)) (𝓝[Set.Ioi 0] 0)
        (𝓝 (conj (D.limitCoeffRep t k eta))) := by
      refine hconjTendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (hconj eps heps t k eta).symm
    exact tendsto_nhds_unique hlhs hrhs
  · -- Outside the horizon the representative is totalized by `0`.
    simp [EpsilonLimitSetup.limitCoeffRep, ht]

/-- The `Limit.conjRefl` packaging of `limitCoeffRep_conj`: the ε-limit representative is a fixed
point of the conjugate reflection, which is the form `Limit.bareFieldCoeff_conj`'s callers and the
realness criterion of `Limit/Existence/Barrier/ConjSymmetry.lean` consume. -/
theorem EpsilonLimitSetup.limitCoeffRep_conjRefl {P : LDParameters d} (D : EpsilonLimitSetup P)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.S eps).a t 0 (-k) (-eta) = conj ((D.S eps).a t 0 k eta))
    (t : ℝ) : conjRefl (D.limitCoeffRep t) = D.limitCoeffRep t := by
  funext k eta
  rw [conjRefl_apply, D.limitCoeffRep_conj hconj t k eta]
  simp

end

end Limit

end LandauDamping
