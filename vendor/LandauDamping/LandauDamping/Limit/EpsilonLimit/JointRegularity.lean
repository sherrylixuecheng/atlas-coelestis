import LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv

/-!
# R8 Stage 2 — joint regularity of the classical reconstruction

`_formalization/r8_classical_reconstruction.blueprint.md`, Stage 2.  Stage 1 built `F` and proved
it separately `C^∞` in `v` and separately continuous in `x`, at a frozen time, and deliberately
claimed nothing joint.  This module is the joint statement, at the landed `ε`-limit and with **no**
hypothesis beyond the setup:

* `EpsilonLimitSetup.continuousOn_classicalReconstruction` — `F` is continuous in `(t, x, v)`
  **simultaneously** on `[0,T] × T^d × ℝ^d`;
* `EpsilonLimitSetup.continuousOn_classicalReconstruction_time` — its `t`-section, the statement
  the deferral `MATH-R8-reconstruction-time-continuity` names;
* `EpsilonLimitSetup.hasFDerivAt_classicalReconstruction` and
  `EpsilonLimitSetup.contDiff_one_classicalReconstruction` — `F(t, ·, ·) ∈ C¹(T^d × ℝ^d)`, a
  genuine **joint** Fréchet derivative in the two space variables, not two separate directional
  statements;
* `EpsilonLimitSetup.continuousOn_classicalReconstructionFDeriv` — that derivative is continuous in
  `(t, x, v)` simultaneously.

## What made the time direction possible

`JointRegularity/Uniform.lean`.  Stage 1's decay instance produces the pair
`(gevreySupConst d P t M, lam P t)`, which moves with `t`, so no majorant survives a
`t`-quantifier.  `λ†` is antitone and `C_sup` is monotone in the rate, so
`(gevreySupConst d P 0 M, lam P T)` serves the whole horizon; with one majorant, both the lattice
series (uniform convergence) and the velocity integral (dominated convergence) go through in the
time variable exactly as they did in the space variables.  That is the whole of the transport, and
it needed no new estimate.

## What this file does not contain, and where it now lives

**Blueprint Checkpoint 2 asks for `F ∈ C¹_{t,x,v}`.  The `∂_t` slot is not in *this* file; it is in
`JointRegularity/TimeDeriv.lean` and `JointRegularity/TimeContinuity.lean`.**  When this module was
first written the `∂_t` direction was a genuine obstruction, recorded as
`MATH-R8-time-derivative-decay`, and the diagnosis was exact: what was missing was **one estimate**,
a pointwise Gevrey bound on the profile equation's right-hand side.

Write `â₀(t, k, η) = D.limitCoeffRep t k η`, so that
`F(t,x,v) = (2π)^{-d}∫(∑_k â₀(t,k,η)e_k(x))e^{i⟪η,v⟫}dη`.  Differentiating in `t` means
differentiating under **both** the lattice sum and the velocity integral, and each step needs a
majorant for `∂_t â₀` that is summable in `k` and integrable in `η`, locally uniformly in `t`.
What was landed about `∂_t â₀` was `EpsilonLimitSetup.hasDerivAt_limitCoeffRep` — the pointwise
equation `∂_t â₀ = unregProfileRhs W f⁰ t â₀ 0` at each fixed `(k, η)` — and *no size bound on its
right-hand side*; the landed bounds on the same terms (`Limit/CauchyRepair/Product.lean`'s
`sobolevWeight_mul_enorm_shearDot_le` and its siblings) are `L²`, Sobolev-weighted and in `ℝ≥0∞`,
none of them pointwise.  `JointRegularity/RhsDecay.lean` supplies exactly that missing bound, and
`RhsClass.lean` packages it as a `HasMixedGevreyDecay` membership, after which the two interchanges
are the same ones this file already runs in the space variables.

The uniform-convergence route that carried P15e's Stage D′ never substituted for it, and still does
not: `hasDerivAt_of_tendstoUniformlyOn` converts a *uniform limit of derivatives* into a derivative
of the limit, and producing those derivatives for the truncated reconstructions already requires
differentiating the `ε`-regularized inversion under its own integral — the same majorant, one scale
earlier.  The obstruction was never the shape of the convergence lemma.

The entry's *second* shortfall had the same root and is closed the same way: continuity of `∂_t F`
needs continuity of `t ↦ unregProfileRhs(t, k, η)`, whose terms evaluate `â₀` at the moving points
`(ℓ, tℓ)` and `(k − ℓ, η − tℓ)`, i.e. it needs the **joint** continuity of `(t, η) ↦ â₀(t, k, η)`,
which `Limit/EpsilonLimit/PointwiseEquation.lean` records as unavailable because "a modulus in `t`
uniform in `η` is again a bound on `∂_t â₀`".  It is: the new bound *is* that modulus, and
`JointRegularity/TimeContinuity.lean` runs the mean value inequality to get it.

Everything of Checkpoint 2 that does not pass through `∂_t` is established here, in the joint form
the blueprint demands; the `∂_t` half is one import away.

Interval and regime: the horizon `[0, T]` of the setup for every `t`-quantified statement, its
whole `T^d × ℝ^d` fibre for the space variables.  The Gevrey order is `P.s ∈ (1/3, 1)`, never the
analytic endpoint.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-! ## Joint continuity -/

/-- **Blueprint Stage 2, joint `C⁰`.**  The classical reconstruction is continuous in the time, the
position and the velocity simultaneously, on the horizon.  Unconditional: the Gevrey class is
discharged by `hasMixedGevreyDecay_limitCoeffRep_horizon` and the time continuity of the
coefficients by the landed `continuousOn_limitCoeffRep`. -/
theorem EpsilonLimitSetup.continuousOn_classicalReconstruction {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.classicalReconstruction p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  continuousOn_reconstruction_prod (lam_pos P D.T) (by have := P.hs_lo; linarith)
    (fun t ht => D.hasMixedGevreyDecay_limitCoeffRep_horizon ht)
    (fun k eta => D.continuousOn_limitCoeffRep k eta)

/-- **The deferral `MATH-R8-reconstruction-time-continuity`, closed.**  At each fixed position and
velocity, the classical reconstruction is continuous in time on the horizon.

The entry's point was that the landed coefficient-level `continuousOn_limitCoeffRep` does **not**
give this by restatement: the transport needs horizon-uniform decay constants (supplied by
`JointRegularity/Uniform.lean`) and a dominated-convergence step in `t` inside the velocity
integral (supplied by `continuousOn_profileReconstruction_prod`).  Both are now landed, and the
joint statement above is strictly stronger than this section of it. -/
theorem EpsilonLimitSetup.continuousOn_classicalReconstruction_time {P : LDParameters d}
    (D : EpsilonLimitSetup P) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => D.classicalReconstruction t x v) (Set.Icc (0 : ℝ) D.T) := by
  have hg : ContinuousOn (fun t : ℝ => ((t, (x, v)) : ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (Set.Icc (0 : ℝ) D.T) := (continuous_id.prodMk continuous_const).continuousOn
  have hmap : Set.MapsTo (fun t : ℝ => ((t, (x, v)) : ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (Set.Icc (0 : ℝ) D.T)
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
    fun t ht => ⟨ht, Set.mem_univ _⟩
  have hcomp := D.continuousOn_classicalReconstruction.comp hg hmap
  exact hcomp

/-! ## Joint `C¹` in the space variables -/

/-- **Blueprint Stage 2, the space-derivative half, at the `ε`-limit.**  At each horizon time the
classical reconstruction has a genuine joint Fréchet derivative in `(x, v)`.

Unconditional: the decay hypothesis is the per-time Stage-1 instance, which suffices because no
`t`-quantifier crosses the statement. -/
theorem EpsilonLimitSetup.hasFDerivAt_classicalReconstruction {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        D.classicalReconstruction t q.1 q.2)
      (profileReconstructionFDeriv (D.limitCoeffRep t) p) p :=
  (D.hasMixedGevreyDecay_limitCoeffRep ht).hasFDerivAt_profileReconstruction p

/-- **`F(t, ·, ·) ∈ C¹(T^d × ℝ^d)`, jointly in the two space variables**, at every horizon time.

This is the part of blueprint Checkpoint 2 that does not pass through `∂_t`.  It is *not* implied
by Stage 1's `contDiff_classicalReconstruction_velocity` together with
`continuous_classicalReconstruction_position`: separate regularity in each of two variables never
implies joint differentiability. -/
theorem EpsilonLimitSetup.contDiff_one_classicalReconstruction {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    ContDiff ℝ 1 (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalReconstruction t q.1 q.2) :=
  (D.hasMixedGevreyDecay_limitCoeffRep ht).contDiff_one_profileReconstruction

/-- **The space derivative is jointly continuous in `(t, x, v)`.**  With
`hasFDerivAt_classicalReconstruction` this says that `F` is `C¹` in the space variables *locally
uniformly in the time* — everything a joint `C¹_{t,x,v}` statement asks for except its `∂_t` slot,
which is the obstruction the module docstring records. -/
theorem EpsilonLimitSetup.continuousOn_classicalReconstructionFDeriv {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        profileReconstructionFDeriv (D.limitCoeffRep p.1) (p.2.1, p.2.2))
      (Set.Icc (0 : ℝ) D.T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  continuousOn_profileReconstructionFDeriv_prod (lam_pos P D.T)
    (by have := P.hs_lo; linarith)
    (fun t ht => D.hasMixedGevreyDecay_limitCoeffRep_horizon ht)
    (fun k eta => D.continuousOn_limitCoeffRep k eta)

end

end Limit

end LandauDamping
