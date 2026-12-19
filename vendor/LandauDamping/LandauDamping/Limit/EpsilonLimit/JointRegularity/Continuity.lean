import LandauDamping.Limit.EpsilonLimit.JointRegularity.Uniform

/-!
# R8 Stage 2b — the reconstruction is jointly continuous in `(t, x, v)`

Stage 1 proved `F` separately smooth in `v` and separately continuous in `x`, at each frozen time,
and explicitly did **not** claim anything in the time direction: transporting the landed
coefficient-level `EpsilonLimitSetup.continuousOn_limitCoeffRep` through the double inversion is
not a restatement of it (deferral `MATH-R8-reconstruction-time-continuity`).  This module does the
transport, and does it jointly rather than one variable at a time, because the argument costs the
same either way.

## The two steps

The obstruction the register entry names is the *constants*: at each time separately the Gevrey
pair `(gevreySupConst d P t M, lam P t)` moves with `t`, so a family of Stage-1 decay instances
supplies no single majorant.  `JointRegularity/Uniform.lean` removes it — `lam` is antitone and
`Csup` is monotone in the rate, so `(gevreySupConst d P 0 M, lam P T)` serves the whole horizon.
With one majorant in hand both steps are standard:

1. **The `k`-series, uniformly in `(t, z)`** (`continuousOn_latticeProfile_prod`).  The majorant
   `latticeTermBound` is free of `t`, `z` *and* `η`, so `tendstoUniformlyOn_tsum` applies on the
   whole of `S ×ˢ univ` and a uniform limit of continuous partial sums is continuous.  The termwise
   continuity is `ContinuousOn` in `t` (the landed coefficient continuity) times `Continuous` in
   `z` (`fourierMode_contDiff`).
2. **The `η`-integral, uniformly in `(t, z, v)`** (`continuousOn_profileReconstruction_prod`).
   `MeasureTheory.continuousOn_of_dominated` against the `(t, z, v)`-free majorant
   `latticeProfileConst · e^{-(λ/2)⟨η⟩^s}`, whose integrability is `GevreyTails`'.

Neither step needs a modulus of continuity in `t`, and in particular neither needs the *joint*
continuity of `(t, η) ↦ â₀(t, k, η)` that P15e's Stage D′ had to route around — the `η`-slot enters
only through the majorant, which is why dominated convergence suffices here where it did not there.

## What this closes, and what it does not

It closes `MATH-R8-reconstruction-time-continuity`: `continuousOn_classicalReconstruction_time` is
the `ContinuousOn` statement in `t` the entry's trigger names, and the joint statement
`continuousOn_classicalReconstruction` is strictly stronger than the three separate ones of
Checkpoint 1 together.

It is **`C⁰`, not `C¹`**.  Blueprint Checkpoint 2 asks for joint `C¹_{t,x,v}`, which needs `∂_t F`,
and `∂_t F` needs a decay bound on `∂_t â₀ = unregProfileRhs` that this tree does not carry — see
`JointRegularity.lean`'s "what Stage 2 cannot reach" section and the register entry
`MATH-R8-time-derivative-decay`.  Nothing below asserts a time derivative.

Interval and regime: `S` an arbitrary parameter set for the general statements; the horizon
`[0, T]` at the `ε`-limit, where the decay class is discharged.  Every position, every velocity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## A hypothesis-free majorant -/

/-- The lattice majorant is summable, from the two positivity facts alone.

`HasMixedGevreyDecay.summable_latticeTermBound` needs a member of the class to read `lam_pos` and
`s_pos` off; the joint statements below quantify over a parameter set that may be empty, so they
cannot produce one and take the two facts directly. -/
theorem summable_latticeTermBound_of_pos {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (C : ℝ) :
    Summable (latticeTermBound C lam s d) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  exact (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 hs).mul_left _

/-! ## Step 1 — the lattice series, jointly in time and position -/

/-- **The `k`-series converges uniformly in the time and the position simultaneously.**

The majorant `latticeTermBound C lam s d k` mentions neither the time, nor the position, nor the
velocity frequency: it is the joint Gevrey bound with the `η`-factor discarded against `1`.  So a
*single* application of `tendstoUniformlyOn_tsum` covers the whole parameter set, and the limit is
continuous because the partial sums are.

The time enters only through `hcont`, the landed coefficient-level continuity; the hypothesis
`hdec` must hold with one pair `(C, lam)` for every time of `S`, which is exactly what
`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon` supplies and what the per-time
Stage-1 class does not. -/
theorem continuousOn_latticeProfile_prod {A : ℝ → MixedCoeffField d d} {C lam s : ℝ} {S : Set ℝ}
    (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k eta) S)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × X d => latticeProfile (A p.1) p.2 eta)
      (S ×ˢ (Set.univ : Set (X d))) := by
  classical
  have hsum : Summable (latticeTermBound C lam s d) := summable_latticeTermBound_of_pos hlam hs C
  have hbnd : ∀ k : LatticeVec d, ∀ p ∈ S ×ˢ (Set.univ : Set (X d)),
      ‖A p.1 k eta * fourierMode k p.2‖ ≤ latticeTermBound C lam s d k := by
    intro k p hp
    exact (hdec p.1 hp.1).norm_latticeTerm_le p.2 eta k
  have huc := tendstoUniformlyOn_tsum (f := fun (k : LatticeVec d) (p : ℝ × X d) =>
      A p.1 k eta * fourierMode k p.2) hsum hbnd
  refine huc.continuousOn ((Filter.Eventually.of_forall fun L => ?_).frequently)
  refine continuousOn_finsetSum L (fun k _ => ?_)
  have h1 : ContinuousOn (fun p : ℝ × X d => A p.1 k eta) (S ×ˢ (Set.univ : Set (X d))) :=
    (hcont k eta).comp continuousOn_fst (fun p hp => hp.1)
  have h2 : Continuous (fun p : ℝ × X d => fourierMode k p.2) :=
    (fourierMode_contDiff k).continuous.comp continuous_snd
  exact h1.mul h2.continuousOn

/-! ## Step 2 — the velocity inversion, jointly in all three variables -/

/-- **Blueprint Stage 2, the continuity half.**  The reconstruction is continuous in the time, the
position and the velocity *simultaneously*.

Dominated convergence against the `(t, z, v)`-free majorant
`latticeProfileConst C lam s d · e^{-(λ/2)⟨η⟩^s}`, whose integrability is
`integrable_exp_neg_mul_jbr_rpow`, with the jointly continuous integrand supplied by step 1 and
the unimodular character `velocityMode`.

This is strictly stronger than Stage 1's `continuous_profileReconstruction_position` together with
the fixed-time velocity smoothness: separate continuity in each of three variables does not imply
joint continuity, and the blueprint forbids assuming that it does. -/
theorem continuousOn_profileReconstruction_prod {A : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k eta) S) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        profileReconstruction (A p.1) p.2.1 p.2.2)
      (S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  classical
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  set Sp : Set (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
    S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) with hSp
  have hbound : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    (integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 hs).const_mul _
  have hint : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (A p.1) p.2.1 eta * velocityMode eta p.2.2) Sp := by
    refine continuousOn_of_dominated (bound := fun eta : EuclideanSpace ℝ (Fin d) =>
        latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)))
      (fun p hp => ?_) (fun p hp => ?_) hbound ?_
    · exact (((hdec p.1 hp.1).continuous_latticeProfile_freq p.2.1).mul
        (continuous_velocityMode_freq p.2.2)).aestronglyMeasurable
    · filter_upwards with eta
      rw [norm_mul, norm_velocityMode, mul_one]
      exact (hdec p.1 hp.1).norm_latticeProfile_le p.2.1 eta
    · filter_upwards with eta
      let toTX : ℝ × X d × EuclideanSpace ℝ (Fin d) → ℝ × X d := fun p => (p.1, p.2.1)
      have hmap : Set.MapsTo toTX Sp
          (S ×ˢ (Set.univ : Set (X d))) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
      have htoTX : Continuous toTX :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have h1 : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfile (A p.1) p.2.1 eta) Sp := by
        change ContinuousOn ((fun p : ℝ × X d => latticeProfile (A p.1) p.2 eta) ∘ toTX) Sp
        exact (continuousOn_latticeProfile_prod hlam hs hdec hcont eta).comp htoTX.continuousOn hmap
      have h2 : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          velocityMode eta p.2.2) :=
        (continuous_velocityMode_pos eta).comp (continuous_snd.comp continuous_snd)
      exact h1.mul h2.continuousOn
  have hfun : (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      profileReconstruction (A p.1) p.2.1 p.2.2)
      = fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          (velocitySynthesisNormalization d : ℂ) *
            ∫ eta : EuclideanSpace ℝ (Fin d),
              latticeProfile (A p.1) p.2.1 eta * velocityMode eta p.2.2 := by
    funext p
    rw [profileReconstruction_def, velocitySynthesis_def]
  rw [hfun]
  exact continuousOn_const.mul hint

/-- **Blueprint Stage 2, the continuity half, at `F`.**  The reconstruction of a time-indexed
coefficient family is jointly continuous on `S × T^d × ℝ^d`. -/
theorem continuousOn_reconstruction_prod {A : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k eta) S) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        reconstruction A p.1 p.2.1 p.2.2)
      (S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  continuousOn_profileReconstruction_prod hlam hs hdec hcont

end

end Limit

end LandauDamping
