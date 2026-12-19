import LandauDamping.Book.PublicAssembly.SourceConstruction
import LandauDamping.Book.PublicAssembly.SourceInitialTrace
import LandauDamping.Physical.SourceMassMode
import LandauDamping.Physical.EquilibriumDilation

/-!
# Physical trace supplied by the concrete source construction

This module discharges the two convergence hypotheses of `SourceInitialTrace` from the actual
bounded source approximation retained by `SourceConstruction`.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  PeriodicSynthesis
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {P : LDParameters d} {C_W : ℝ}
variable {W : LatticeVec d → ℂ}
variable {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
variable {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
variable {KF epsStar : ℝ}
variable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

namespace SourceConstruction

/-- The concrete bounded source carrier converges in coefficient `L²` at the zeroth moment. -/
theorem tendsto_eLpNorm_boundedSourceApproxCarrier_zero
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) :
    Tendsto (fun eps : ℝ => eLpNorm
      (mixedCoeffUncurry (boundedSourceApproxCarrier eps u 0) -
        mixedCoeffUncurry (a 0)) 2 (coeffMeasure d d))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    simp [mem_multiIndexLeDeg]
  have hz' : (0 : Fin d → ℕ) ∈ IndepMV.multiIdx d (Nat.floor P.m) := by
    simpa only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg] using hz
  have hsigned : IndepMV.signedRetainedSource (Nat.floor P.m) a 0 = a 0 := by
    funext k eta
    rw [IndepMV.signedRetainedSource_apply a hz']
    simp
  let c : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ := fun eps alpha =>
    mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha -
      IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)
  have hm : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      AEStronglyMeasurable (c eps 0) (coeffMeasure d d) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (aestronglyMeasurable_boundedSourceApproxCarrier D hs heps hz).sub
      (D.aestronglyMeasurable_signedRetainedSource 0)
  have hf : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      weightedCoeffSq (sobolevWeight 0) (c eps 0) ≠ ⊤ := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight 0)
      (aestronglyMeasurable_boundedSourceApproxCarrier D hs heps hz)
      (D.aestronglyMeasurable_signedRetainedSource 0)
      (weightedCoeffSq_boundedSourceApproxCarrier_sobolev_ne_top D hs (le_refl 0) heps hz)
      (weightedCoeffSq_signedRetainedSource_sobolev_ne_top D (le_refl 0) hz)
  have hx : Tendsto (fun eps => xlowNorm P 0 (c eps))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [c] using tendsto_xlowNorm_boundedSourceApproxCarrier D hs (le_refl 0)
  have h := tendsto_eLpNorm_zero_of_xlowNorm P (le_refl (0 : ℝ)) c hm hf hx
  have hsub (eps : ℝ) : mixedCoeffUncurry (boundedSourceApproxCarrier eps u 0 - a 0) =
      mixedCoeffUncurry (boundedSourceApproxCarrier eps u 0) - mixedCoeffUncurry (a 0) := rfl
  simpa only [c, hsigned, hsub] using h

/-- The horizon family retained by a concrete construction has the literal source as the
perturbation summand of its global initial trace. -/
theorem globalClassicalSolution_zero_source
    (R : SourceConstruction P W f0 EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    R.H.globalClassicalSolution 0 x v =
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ *
          profileReconstruction (R.H.equilibrium 0) (0 : X d) v + u x v := by
  apply R.H.globalClassicalSolution_zero_of_source_eLpNorm_tendsto D
    (source_lam1_pos P) (s_pos P) _ x v
  apply (tendsto_eLpNorm_boundedSourceApproxCarrier_zero D hs).congr'
  filter_upwards [Ioc_mem_nhdsGT R.epsMax_pos] with eps heps
  rw [R.family 0 eps heps 0 0, (R.exports eps heps).hinit 0]

/-- At the dilated equilibrium used by the public theorem, both summands of the initial trace are
the literal physical functions supplied by the source statement. -/
theorem globalClassicalSolution_zero_velocityDilate_source
    {ECd : EquilibriumClass P W C_W
      (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    (R : SourceConstruction P W (velocityDilate f0) ECd KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    R.H.globalClassicalSolution 0 x v = f0 v + u x v := by
  rw [R.globalClassicalSolution_zero_source D hs x v, R.equilibrium,
    equilibriumSummand_velocityDilate]

/-- If the physical source has zero total mass, the concrete construction's global bare trace
vanishes at the zero lattice mode for every nonnegative time. -/
theorem bareTrace_globalCoeff_zero_of_sourceTotalMass
    (R : SourceConstruction P W f0 EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hq : d < 2 * Nat.floor P.m)
    (hzero : IndepMV.sourceTotalMass u = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    bareTrace (R.H.globalCoeff t) t (0 : LatticeVec d) = 0 := by
  apply R.H.bareTrace_globalCoeff_zero_of_initial_tendsto hq le_rfl _ ht
  have hmass := tendsto_sourceApproxCarrier_totalMass_mode D
    (source_lam1_pos P) (s_pos P) hq le_rfl
  have hbounded : Tendsto (fun eps : ℝ => boundedSourceApproxCarrier eps u 0 0 0)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hraw : Tendsto (fun eps : ℝ => boundedSourceApproxCarrier eps u 0 0 0)
        (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) * IndepMV.sourceTotalMass u)) := by
      apply hmass.congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
          nhdsWithin_le_nhds] with eps heps heps1
      rw [boundedSourceApproxCarrier, sourceApproximationScale_eq heps heps1.le]
    simpa [hzero] using hraw
  apply hbounded.congr'
  filter_upwards [Ioc_mem_nhdsGT R.epsMax_pos] with eps heps
  rw [R.family 0 eps heps 0 0, (R.exports eps heps).hinit 0]

end SourceConstruction

end

end LandauDamping.Limit
