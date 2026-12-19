import LandauDamping.Limit.RegularizerError.Combined
import LandauDamping.Limit.RegLicence.Shear

/-!
# The analytic class for regularized profiles

`RegClass` is the regularized counterpart of `Limit.UnregClass`.  It contains only size,
regularity, measurability, integrability, and finiteness data.  In particular, none of its fields
asserts an evolution equation or a time derivative, and none names one of the equation's nonlinear
terms.

Two abbreviated fields in the blueprint are fixed here at the shapes their downstream consumers
need:

* `hl1L2` is the old live per-time, per-moment finiteness of `l1L2Norm (S.a t α)`;
* `hf0` is deliberately stated on the primitive equilibrium moments `S.f0 α`, not on a derived
  velocity-gradient expression.  The latter is recovered downstream from `S.hf0vel`.

## Time range: the forward half-line, not the whole line

Every field that is not already restricted to the horizon `[0,T]` is stated on `Set.Ici (0 : ℝ)`.
This is a *hypothesis weakening* against the earlier all-real-time convention, adopted after a
census of the tree found **no** consumer of `hbconj`, `hvelTop`, `hareg`, `hS3`, `hS3mid`, `hL2`,
`hL2Top`, `hfin`, `hfinTop` or `hmeasfib` at a time that could be negative — every ultimate
call site carries `t ∈ Set.Icc 0 T`, an `Icc` subtype, or an `intro t ht` off an `Icc`-quantified
target.  It is exactly the range on which the regularized existence theory supplies these data
(`RegProfileSolution.heqn` itself holds only for `0 ≤ t`), so the class no longer asks for more than
the construction produces.  See `MATH-R8-epsilonlimitsetup-uniform-regclass`, correction (3′).

## The deleted `hint` field

`RegClass` used to carry a field

    hint : ∀ t ∈ Set.Ici (0:ℝ), ∀ α k η,
      Integrable (fun ξ => (thetaepsHeat ε (η - ξ) : ℂ) * S.a t α k ξ)

asking for existence of the regularizer's heat convolution *at every multi-index `α`*.  It is
deleted, not narrowed, because it was **redundant**: `Limit.RegClass.hint_zero_at` below derives
the `α = 0` case from two other fields of the same structure (`hfinTop` and `hmeasfib`), and a
census of the whole tree found the field spent at `α = 0` **and nowhere else** — eight sites, in
`Limit/RegCauchy/{Lin,Rem,RemAssembly}.lean`, every one of them `C.hint t ht 0`.  Outside the
Gevrey range `|α| ≤ ⌊m⌋ + 1` the construction asserts nothing about `S.a t α`, so the all-`α`
binder was the one obstruction to inhabiting the class at the constructed witness; nothing
downstream loses anything by its removal.  See `MATH-P15D-regclass-globaldata`.

The blueprint's single `hfin` name serves two genuinely different consumers, so it is a
conjunction: its first component is the intermediate Sobolev-order finiteness used by the
commutator estimate, and its second is the Gevrey-energy finiteness used by the regularizer-error
estimate.  Neither real-valued norm bound can replace these clauses because `ENNReal.toReal`
collapses at `⊤`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **`eq:P15a-uniqueness-class`, regularized (blueprint item 17).**

The class is an analytic licence bundle for a regularized profile on `[0,T]`.  The additional
`hener` field is the epsilon-uniform seam supplied by the P14 global estimate. -/
structure RegClass (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (q0 T M C_W gamma : ℝ) (N : ℕ) (S : RegProfileSolution P ε W) where
  /-- The regularization scale is positive. -/
  heps : 0 < ε
  /-- The integer velocity-moment range lies above the dimensional threshold. -/
  hq : d < 2 * Nat.floor P.m
  /-- `q0` is an admissible low Sobolev order. -/
  hq0 : q0Admissible P q0
  /-- Integer-order bookkeeping for the commutator estimate. -/
  hN : (N : ℝ) = q0 + 1
  /-- Positivity of the potential constant. -/
  hCW : 0 < C_W
  /-- The potential decay exponent is at least one. -/
  hgam : 1 ≤ gamma
  /-- Decay of the interaction multiplier. -/
  hW : ∀ k : LatticeVec d, k ≠ 0 →
    ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))
  /-- Conjugate symmetry of the interaction multiplier, inherited from `UnregClass.hWconj` and
  consumed by the exact real-pairing cancellation. -/
  hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k)
  /-- Conjugate symmetry of the solution's zero-th moment, inherited from
  `UnregClass.hbconj`. -/
  hbconj : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    S.a t 0 (-k) (-η) = (starRingEnd ℂ) (S.a t 0 k η)
  /-- The velocity-moment naming equations through the one-extra-moment range.  The profile
  structure itself retains only the source range `floor P.m`; the extra equation is needed to
  identify the derivative of a top retained fibre in the cross-scale heat error. -/
  hvelTop : ∀ t ∈ Set.Ici (0 : ℝ),
    IsVelocityMomentFamilyOn (multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2))) (S.a t)
  /-- Smoothness of every zero-th-moment fibre in the position-space chart. -/
  hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ m : LatticeVec d,
    ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 m (xToEuclidean ζ))
  /-- The fibre Sobolev bundle at the estimate order `q0`. -/
  hS3 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) *
        S.a t 0 k (xToEuclidean ζ))
  /-- The fibre Sobolev bundle at the intermediate order used by the commutator. -/
  hS3mid : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) *
        S.a t 0 k (xToEuclidean ζ))
  /-- Fibrewise weighted `L²` integrability at the intermediate Sobolev order. -/
  hL2 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖S.a t α k ξ‖) ^ 2)
  /-- One additional velocity moment of the same fibrewise `L²` control.  This is the exact
  extra input consumed by the full-range `J^flat_ε-J^flat_ε'` estimate: differentiating a retained
  top moment once reaches degree `floor P.m + 1`. -/
  hL2Top : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    ∀ α ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖S.a t α k ξ‖) ^ 2)
  /-- The two finiteness clauses consumed respectively by the commutator and regularizer-error
  estimates. -/
  hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf q0 d))
        (mixedCoeffUncurry (S.a t α)) ≠ ⊤
      ∧ weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry (S.a t α)) ≠ ⊤
  /-- Gevrey finiteness through the one-extra-moment range used by the full-range regularizer
  difference.  The commutator's intermediate-order finiteness remains at the retained range. -/
  hfinTop : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
    weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (S.a t α)) ≠ ⊤
  /-- Uniform intermediate-order size inherited from `UnregClass.hbound`.  The regularized
  commutator group needs this numerical bound; intermediate-order finiteness alone does not
  control its epsilon-uniform constant. -/
  hboundMid : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xmidNorm P q0 (fun α => mixedCoeffUncurry (S.a t α)) ≤ M
  /-- Fibrewise measurability of every profile moment. -/
  hmeasfib : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (α : Fin d → ℕ) (k : LatticeVec d),
    AEStronglyMeasurable (S.a t α k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Uniform control one Sobolev order above `q0` on the time horizon. -/
  hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (S.a t α)) ≤ M
  /-- Finiteness of the mixed `ℓ¹_k L²_η` norm of every retained profile moment. -/
  hl1L2 : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), l1L2Norm (S.a t α) ≠ ⊤
  /-- Primitive equilibrium-moment finiteness.  Gradient data are derived from this and
  `S.hf0vel`, rather than stored in the class. -/
  hf0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    l1L2Norm (S.f0 α) ≠ ⊤
      ∧ weightedCoeffSq (sobolevWeight (q0 + 1))
          (mixedCoeffUncurry (S.f0 α)) ≠ ⊤
  /-- Product-measure measurability of every equilibrium moment, inherited from
  `UnregClass.hf0meas` and consumed by the equilibrium-gradient estimate. -/
  hf0meas : ∀ α : Fin d → ℕ,
    AEStronglyMeasurable (mixedCoeffUncurry (S.f0 α)) (coeffMeasure d d)
  /-- Fibrewise equilibrium measurability, inherited from `UnregClass.hf0measFibre`. -/
  hf0measFibre : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
    AEStronglyMeasurable (S.f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Uniform intermediate-order size of the equilibrium moments, inherited from
  `UnregClass.hf0bound`; its `q0+1` descent controls the gradient term. -/
  hf0bound : xmidNorm P q0 (fun α => mixedCoeffUncurry (S.f0 α)) ≤ M
  /-- Uniform equilibrium size at the derivative-spending order.  This is retained explicitly:
  `hf0` gives finiteness only at `q0+1`, so the `p_mid` numerical bound cannot by itself be
  descended through the junk-tolerant real norm. -/
  hf0boundOne : xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (S.f0 α)) ≤ M
  /-- The epsilon-uniform Gevrey energy bound supplied by `eq:P15-uniform`. -/
  hener : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (S.a t α)) ≤ M
  /-- The energy budget needed by the heat-trace difference: the least integer above d/2,
  plus one derivative. The legacy field name is retained, but its range is independent of m.
  In the public regime m>d+4 this is a subsum of `hener`, not an extra input moment. -/
  henerTop : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∑ α ∈ multiIndexLeDeg d (d / 2 + 2),
      gevreyNormB P t (mixedCoeffUncurry (S.a t α)) ≤ M

/-- **Every positive heat scale is integrable against a licensed zeroth-moment fibre.**

This replaces the deleted `hint` field: it is the *only* instance of that field any consumer in
the tree ever spent, and it is a theorem rather than an assumption.  The two inputs are other
fields of the same structure — `RegClass.hfinTop` at `α = 0` supplies the Gevrey finiteness that
`Limit.mixedCoeffL2_of_gevrey_ne_top` turns into fibrewise `L²` control, and `RegClass.hmeasfib`
supplies fibre measurability — after which
`FieldTrace.integrable_thetaepsHeat_mul_fiber` is the heat convolution's integrability.

The heat scale `eps'` is *not* the class's own `ε`: the cross-scale remainder estimate spends this
at both scales of a pair, so only positivity of the scale is asked.

Interval and regime: the forward half-line `Set.Ici 0`; the zeroth velocity moment only; any
positive heat scale.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem RegClass.hint_zero_at {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma eps' : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W}
    (C : RegClass P ε W q0 T M C_W gamma N S) (heps' : 0 < eps')
    (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps' (η - ξ) : ℂ) * S.a t 0 k ξ) := by
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    rw [mem_multiIndexLeDeg]
    simp
  have hL2 := mixedCoeffL2_of_gevrey_ne_top P t (S.a t 0) (C.hfinTop t ht 0 hz)
  exact integrable_thetaepsHeat_mul_fiber heps' (S.a t 0) (C.hmeasfib t ht 0) hL2 k η

end

end Limit

end LandauDamping
