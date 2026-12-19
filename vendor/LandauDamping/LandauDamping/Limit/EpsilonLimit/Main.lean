import LandauDamping.Limit.EpsilonLimit.PointwiseEquation
import LandauDamping.Limit.EpsilonLimit.MomentClosure

/-!
# P15 Layer E — assembled finite-moment Gevrey limit

This module packages the complete-carrier limit, its retained representatives, the closed
velocity-moment relation, the identified bare field, the closed finite-moment equation, the
**pointwise zeroth-moment profile equation**, and the three inherited estimates.  The velocity
hierarchy is finite; the spatial/frequency regularity is the Gevrey regularity supplied by the
energy bound.

## The two equation fields, and why both are here

`closedEquation` (`IsClosedFiniteMomentEquationOn`) is the norm-closed equation notion of the
Layer-E closeout, at **every** retained multi-index.  It is untouched by this module's addition and
remains the equation notion at every `α ≠ 0`.

`zeroMomentPointwiseEqn` is `eq:unreg-profile` in its literal pointwise form — the exact body of
`UnregProfileSolution.heqn` — at the single retained index `α = 0`, evaluated at the canonical
continuous representative `EpsilonLimitSetup.limitCoeffRep` of `PointwiseRep.lean`.  It is the
deliverable of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`, and it supplements rather
than replaces `closedEquation`: the sup-embedding route that produces it is available at `α = 0`
only, where `RegClass.hq : d < 2⌊m⌋` is exactly tight.

Its interval is the **open** horizon `(0, T)`.  That is not a loss at any positive time — the
global assembly below puts every `t > 0` strictly inside the horizon `⌈t⌉ + 1` — and it is a genuine
restriction only at `t = 0`; see `PointwiseEquation.lean`'s docstring for the comparison against
`RegProfileSolution.heqn`, which reaches `t = 0` because the P20 Picard construction solves on a
two-sided window while the `ε`-limit's Cauchy estimate lives on `[0, T]`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open EnergyBootstrap
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The fixed-horizon output of the epsilon-limit construction.  The bound constants are kept
outside the object on which they are uniform. -/
structure FiniteMomentGevreyLimitOn (P : LDParameters d)
    (D : EpsilonLimitEquationSetup P) (BR BE BD : ℝ) : Prop where
  closedMoments : ∀ t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
    IsClosedVelocityMomentFamily P D.toEpsilonLimitSetup.q0
      (D.toEpsilonLimitSetup.limitCurve t)
  momentMeasurable : ∀ t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
    ∀ alpha : Fin d → ℕ,
      AEStronglyMeasurable
        (mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMoment t alpha))
        (coeffMeasure d d)
  momentFinite : ∀ t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
    ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight D.toEpsilonLimitSetup.q0)
        (mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMoment t alpha)) ≠ ⊤
  zeroMomentRepresentative : ∀ t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
    mixedCoeffUncurry (D.toEpsilonLimitSetup.limitZeroMoment t)
      =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMoment t 0)
  fieldIsBare : ∀ t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
    ∀ k : LatticeVec d, ∀ j : Fin d,
      D.toEpsilonLimitSetup.limitFieldCoeff t k j =
        bareFieldCoeff D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.limitZeroMoment t) t k j
  closedEquation : IsClosedFiniteMomentEquationOn D D.toEpsilonLimitSetup.limitCurve
  /-- **`eq:unreg-profile` at the zeroth velocity moment, pointwise in the frequency.**

  Verbatim the body of `UnregProfileSolution.heqn` at `α = 0`, with the solution family read as
  `fun s _ => limitCoeffRep s`.  Asserted at the interior times of the horizon; see the module
  docstring. -/
  zeroMomentPointwiseEqn : ∀ t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T,
    ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => D.toEpsilonLimitSetup.limitCoeffRep s k eta)
        (-(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
              (D.toEpsilonLimitSetup.limitCoeffRep t) t)
            (gradVCoeff D.toEpsilonLimitSetup.f0 0)) k eta
          - unregQuad D.toEpsilonLimitSetup.W t
              (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) 0 k eta) t
  rhoBound : Rho_eps P D.toEpsilonLimitSetup.limitDensityCoeff
      D.toEpsilonLimitSetup.T ≤ BR
  energyBound : Ener_eps P
      (fun s alpha => mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal s alpha))
      D.toEpsilonLimitSetup.T
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * BE
  dissBound : Diss_eps P
      (fun s alpha => mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal s alpha))
      D.toEpsilonLimitSetup.T ≤ BD

/-- Assemble the fixed-horizon finite-moment Gevrey limit from the already-proved Layer E
components and the measurability/finiteness licences exported by the regularized construction. -/
theorem EpsilonLimitEquationSetup.toFiniteMomentGevreyLimitOn {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (BR BE BD : ℝ)
    (hBR : 0 ≤ BR) (hBE : 0 ≤ BE) (hBD : 0 ≤ BD)
    (hrhoMeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
          (streamSymbolA P t k.1 ^ 2 *
            ‖(D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a t 0 k.1
              (t • latticeToEuclidean k.1)‖ ^ 2))
      (volume.restrict (Set.Ioc 0 D.toEpsilonLimitSetup.T)))
    (hrhoFin : ∀ n, rhoMass P
      (fun t k => (D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a t 0 k
        (t • latticeToEuclidean k)) D.toEpsilonLimitSetup.T ≠ ⊤)
    (hrhoBound : ∀ n, Rho_eps P
      (fun t k => (D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a t 0 k
        (t • latticeToEuclidean k)) D.toEpsilonLimitSetup.T ≤ BR)
    (henerBound : ∀ eps : ℝ, 0 < eps →
      ∀ t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
        enerFun P (fun s alpha =>
          mixedCoeffUncurry ((D.toEpsilonLimitSetup.S eps).a s alpha)) t ≤ BE)
    (hdissMeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P
        (fun s alpha => mixedCoeffUncurry
          ((D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a s alpha)) t)
      (volume.restrict (Set.Ioc 0 D.toEpsilonLimitSetup.T)))
    (hdissFinPoint : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 D.toEpsilonLimitSetup.T),
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (mixedCoeffUncurry
            ((D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a t alpha)) ≠ ⊤)
    (hdissFinMass : ∀ n, dissMass P
      (fun s alpha => mixedCoeffUncurry
        ((D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a s alpha))
      D.toEpsilonLimitSetup.T ≠ ⊤)
    (hdissBound : ∀ n, Diss_eps P
      (fun s alpha => mixedCoeffUncurry
        ((D.toEpsilonLimitSetup.S (positiveScaleSeq n)).a s alpha))
      D.toEpsilonLimitSetup.T ≤ BD) :
    FiniteMomentGevreyLimitOn P D BR BE BD where
  closedMoments := D.toEpsilonLimitSetup.limitCurve_isClosedVelocityMomentFamily
  momentMeasurable := D.toEpsilonLimitSetup.limitMoment_aestronglyMeasurable
  momentFinite := D.toEpsilonLimitSetup.limitMoment_weightedCoeffSq_ne_top
  zeroMomentRepresentative := D.toEpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment
  fieldIsBare := D.toEpsilonLimitSetup.limitFieldCoeff_eq_bare
  closedEquation := D.limit_closedFiniteMomentEquation
  zeroMomentPointwiseEqn := fun _t ht k eta => D.hasDerivAt_limitCoeffRep ht k eta
  rhoBound := D.toEpsilonLimitSetup.limit_Rho_eps_le BR hBR hrhoMeas hrhoFin hrhoBound
  energyBound := D.toEpsilonLimitSetup.limit_Ener_le_card_mul BE hBE
    (fun t ht => by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact henerBound eps heps t ht)
  dissBound := D.toEpsilonLimitSetup.limit_Diss_eps_le BD hBD hdissMeas
    hdissFinPoint hdissFinMass hdissBound

/-! ## Compatibility and the global curve -/

set_option synthInstance.maxHeartbeats 100000 in
-- The nested finite `PiLp` carrier makes Hausdorff-instance synthesis exceed the default budget.
/-- Fixed-horizon limits agree at a common time whenever their positive-scale carrier curves are
the same there.  This is uniqueness of a limit in the Hausdorff complete carrier, not a new
compactness argument. -/
theorem EpsilonLimitSetup.limitCurve_eq_of_regXlowPoint_eq {P : LDParameters d}
    (D D' : EpsilonLimitSetup P)
    (t : Set.Icc (0 : ℝ) D.T) (t' : Set.Icc (0 : ℝ) D'.T)
    (hreg : ∀ eps : ℝ, 0 < eps →
      regXlowPoint P D.S D.C t t.property eps =
        regXlowPoint P D'.S D'.C t' t'.property eps) :
    D.limitCurve t = D'.limitCurve t' := by
  apply tendsto_nhds_unique (D.tendstoUniformly_limitCurve.tendsto_at t)
  refine (D'.tendstoUniformly_limitCurve.tendsto_at t').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (hreg eps heps).symm

/-- A coherent collection of fixed-horizon epsilon-limit setups.  The `cover` field says the
`n`-th setup reaches time `n`; `compatible` records the overlap theorem in the form needed to
define one global curve. -/
structure GlobalEpsilonLimitSetup (P : LDParameters d) where
  horizon : ℕ → EpsilonLimitEquationSetup P
  cover : ∀ n : ℕ, (n : ℝ) ≤ (horizon n).toEpsilonLimitSetup.T
  compatible : ∀ m n : ℕ, ∀ t : ℝ,
    (hm : t ∈ Set.Icc (0 : ℝ) (horizon m).toEpsilonLimitSetup.T) →
    (hn : t ∈ Set.Icc (0 : ℝ) (horizon n).toEpsilonLimitSetup.T) →
    (horizon m).toEpsilonLimitSetup.limitCurve ⟨t, hm⟩ =
      (horizon n).toEpsilonLimitSetup.limitCurve ⟨t, hn⟩

/-- The canonical global nonnegative-time carrier curve, read from the first integer horizon
known to cover the requested time. -/
noncomputable def GlobalEpsilonLimitSetup.globalLimitCurve {P : LDParameters d}
    (G : GlobalEpsilonLimitSetup P) : Set.Ici (0 : ℝ) → XlowLp P := fun t =>
  let n := Nat.ceil (t : ℝ)
  let ht : (t : ℝ) ∈ Set.Icc (0 : ℝ)
      (G.horizon n).toEpsilonLimitSetup.T :=
    ⟨t.property, (Nat.le_ceil (t : ℝ)).trans (G.cover n)⟩
  (G.horizon n).toEpsilonLimitSetup.limitCurve ⟨t, ht⟩

/-- The global curve restricts to every fixed horizon in the coherent family. -/
theorem GlobalEpsilonLimitSetup.globalLimitCurve_eq {P : LDParameters d}
    (G : GlobalEpsilonLimitSetup P) (n : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (G.horizon n).toEpsilonLimitSetup.T) :
    G.globalLimitCurve ⟨t, ht.1⟩ =
      (G.horizon n).toEpsilonLimitSetup.limitCurve ⟨t, ht⟩ := by
  unfold GlobalEpsilonLimitSetup.globalLimitCurve
  apply G.compatible

/-- A global finite-moment Gevrey limit is a coherent horizon family whose every restriction has
the assembled fixed-horizon properties with the same three bound constants. -/
structure GlobalFiniteMomentGevreyLimit (P : LDParameters d) (BR BE BD : ℝ) where
  setup : GlobalEpsilonLimitSetup P
  localResult : ∀ n : ℕ,
    FiniteMomentGevreyLimitOn P (setup.horizon n) BR BE BD

/-! ## The pointwise zeroth-moment equation on the global horizon family -/

/-- Every time is **strictly** below the horizon `⌈t⌉ + 1`.

`cover` gives `n ≤ T_n`, and `t ≤ ⌈t⌉ < ⌈t⌉ + 1`; the strictness is what makes the open interval of
`zeroMomentPointwiseEqn` reach the time, and it is the reason the horizon index is `⌈t⌉ + 1` rather
than `⌈t⌉` (at an integer time the latter gives only `t ≤ T_n`).  No sign hypothesis is needed:
`Nat.le_ceil` holds at every real, `⌈t⌉` being `0` below the origin. -/
theorem GlobalEpsilonLimitSetup.lt_horizonCeil {P : LDParameters d}
    (G : GlobalEpsilonLimitSetup P) (t : ℝ) :
    t < (G.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T := by
  have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
  have h2 : ((Nat.ceil t + 1 : ℕ) : ℝ) ≤ (G.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
    G.cover (Nat.ceil t + 1)
  have h3 : ((Nat.ceil t + 1 : ℕ) : ℝ) = (Nat.ceil t : ℝ) + 1 := by push_cast; ring
  rw [h3] at h2
  linarith

/-- Every positive time is an interior point of the horizon `⌈t⌉ + 1`. -/
theorem GlobalEpsilonLimitSetup.mem_Ioo_horizonCeil {P : LDParameters d}
    (G : GlobalEpsilonLimitSetup P) {t : ℝ} (ht : 0 < t) :
    t ∈ Set.Ioo (0 : ℝ) (G.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
  ⟨ht, G.lt_horizonCeil t⟩

/-- **Stage E′, item 16.**  Every integer-horizon restriction of a global finite-moment Gevrey
limit satisfies the pointwise zeroth-moment profile equation, on the interior of its own horizon.

This is the record field read off `localResult`; it exists so that the global object states the
equation without a caller having to unfold `localResult`. -/
theorem GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep {P : LDParameters d}
    {BR BE BD : ℝ} (H : GlobalFiniteMomentGevreyLimit P BR BE BD) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (H.setup.horizon n).toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => (H.setup.horizon n).toEpsilonLimitSetup.limitCoeffRep s k eta)
      (-(shearDot t (bareFieldCoeff (H.setup.horizon n).toEpsilonLimitSetup.W
            ((H.setup.horizon n).toEpsilonLimitSetup.limitCoeffRep t) t)
          (gradVCoeff (H.setup.horizon n).toEpsilonLimitSetup.f0 0)) k eta
        - unregQuad (H.setup.horizon n).toEpsilonLimitSetup.W t
            (fun _ => (H.setup.horizon n).toEpsilonLimitSetup.limitCoeffRep t) 0 k eta) t :=
  (H.localResult n).zeroMomentPointwiseEqn t ht k eta

/-- **Stage E′, item 16 — the endpoint consequence.**  At **every** positive time there is a
horizon of the family whose canonical representative satisfies `eq:unreg-profile` at the zeroth
velocity moment, in the literal pointwise `HasDerivAt` sense, at that time.

The fixed-horizon statement excludes both endpoints of `[0, T]`; the global family removes the right
one entirely, since `t` is interior to the horizon `⌈t⌉ + 1`.  What it does **not** remove is
`t = 0`: no horizon has `0` in its interior, and the `ε`-limit carries no data at negative times.

The representative is the one belonging to the chosen horizon.  A *single* global pointwise
representative would additionally need cross-horizon agreement of the chosen representatives;
`GlobalEpsilonLimitSetup.compatible` is an equality in the `L²` carrier `XlowLp` and does not give
pointwise agreement of representatives, and the two horizons' scale families are typed at different
interaction kernels, so no such agreement is available from the landed bundle.  See
`MATH-P15E-global-pointwise-representative`. -/
theorem GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil {P : LDParameters d}
    {BR BE BD : ℝ} (H : GlobalFiniteMomentGevreyLimit P BR BE BD) {t : ℝ} (ht : 0 < t)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s => (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep s k eta)
      (-(shearDot t (bareFieldCoeff (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.W
            ((H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t) t)
          (gradVCoeff (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.f0 0)) k eta
        - unregQuad (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.W t
            (fun _ => (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t)
            0 k eta) t :=
  H.hasDerivAt_limitCoeffRep (Nat.ceil t + 1) (H.setup.mem_Ioo_horizonCeil ht) k eta

end

end Limit

end LandauDamping
