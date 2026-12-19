import LandauDamping.Physical.SourceScatteringConclusion
import LandauDamping.Physical.SourcePhysicalCompetitor

/-! # Literal transport profile and signed scattering coefficients -/

namespace LandauDamping
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis
open scoped ENNReal
noncomputable section
variable {d : ℕ}

/-- The global scattering representatives have finite source-radius Gevrey norm. -/
theorem Limit.GlobalEquationFamily.finiteGevreyCoeff_scatCoeff
    {P : LDParameters d} (H : Limit.GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (t : ℝ) (alpha : Fin d → ℕ) :
    IndepMV.FiniteGevreyCoeff P.lam2 P.s (H.scatCoeff q t alpha) := by
  have hmeas := H.scatCoeff_aestronglyMeasurable hq t alpha
  refine ⟨hmeas, ?_⟩
  rw [← IndepMV.weightedCoeffSq_eq_sourceEnergy hmeas]
  apply Limit.weightedCoeffSq_lam2_ne_top_of_lamInf P
  apply ne_top_of_le_ne_top (H.scatCoeff_gevrey_weightedCoeffSq_ne_top hq t alpha)
  exact weightedCoeffSq_mono_weight
    (fun k eta => sobolevGevreyWeight_mono_lam (lamInf_le_lam P t)
      (P.sigma + 1) P.s k eta) _

/-- The physical velocity-moment sign preserves Gevrey finiteness. -/
theorem IndepMV.finiteGevreyCoeff_physicalMomentCoeff
    {lam s : ℝ} {A : (Fin d → ℕ) → MixedCoeffField d d} (alpha : Fin d → ℕ)
    (ha : FiniteGevreyCoeff lam s (A alpha)) :
    FiniteGevreyCoeff lam s (physicalMomentCoeff A alpha) := by
  refine ⟨?_, ?_⟩
  · exact ha.1.const_smul ((-1 : ℂ) ^ (∑ i, alpha i))
  · simpa only [physicalMomentCoeff, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] using ha.2

/-- Unlike the internal unnormalized reconstruction, the source transport profile has only
the degree sign in its moment coefficients. The norm conversion therefore has factor one. -/
theorem IndepMV.gevMixedNorm_physicalMomentCoeff_sub
    {lam s : ℝ} {A B : (Fin d → ℕ) → MixedCoeffField d d} (alpha : Fin d → ℕ)
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry (A alpha - B alpha))
      (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s)
      (mixedCoeffUncurry (A alpha - B alpha)) ≠ ⊤) :
    gevMixedNorm lam s (physicalMomentCoeff A alpha - physicalMomentCoeff B alpha) =
      Limit.gevL2Norm lam s (mixedCoeffUncurry (A alpha - B alpha)) := by
  let c : ℂ := (-1 : ℂ) ^ (∑ i, alpha i)
  have heq : mixedCoeffUncurry (physicalMomentCoeff A alpha - physicalMomentCoeff B alpha) =
      c • mixedCoeffUncurry (A alpha - B alpha) := by
    funext p
    change c * A alpha p.1 p.2 - c * B alpha p.1 p.2 =
      c * (A alpha p.1 p.2 - B alpha p.1 p.2)
    ring
  rw [gevMixedNorm_eq_gevL2Norm]
  · rw [heq, Limit.gevL2Norm_smul]
    simp [c]
  · rw [heq]
    exact hmeas.const_smul c
  · rw [heq, weightedCoeffSq_smul]
    exact ENNReal.mul_ne_top (by simp) hfin

/-- The literal source transport profile is synthesized from the zeroth global scattering
coefficient, with the independent source normalization. -/
theorem Limit.SourceConstruction.transportProfile_eq_scatteringProfile
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t) :
    IndepMV.transportProfile R.sourcePhysicalSolution f0 t =
      IndepMV.scatteringProfile (R.H.scatCoeff q t) := by
  funext x v
  have hi := (R.H.finiteGevreyCoeff_scatCoeff hq t 0).integrable P.hlam2 (s_pos P)
  rw [IndepMV.scatteringProfile,
    IndepMV.synth_eq_inv_fourierModeNormalization_mul_profileReconstruction hi,
    R.H.scatCoeff_zero hqm]
  unfold IndepMV.transportProfile
  rw [R.sourcePhysicalSolution_of_nonneg ht,
    Limit.GlobalEquationFamily.globalClassicalSolution,
    Limit.EpsilonLimitEquationSetup.classicalSolution,
    (R.H.equilibrium_eq (Nat.ceil t + 1)).trans R.equilibrium,
    Limit.profileReconstruction_velocityDilate]
  rw [R.H.globalCoeff_eq_limitCoeffRep hq hqm (Nat.ceil t + 1) ht
    (R.H.mem_Icc_horizonCeil ht)]
  have hx : (fun i => x i + t * v i) - t • euclideanToX v = x := by
    funext i
    simp [euclideanToX]
  rw [hx, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Limit.fourierModeNormalization_ne_zero_complex d), one_mul]
  ring

/-- Signed global scattering coefficients synthesize every retained moment of the literal
source transport profile. -/
theorem Limit.SourceConstruction.transportProfile_momentSynthesis
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    {q N : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m)
    (hN : N ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t) :
    IndepMV.IsMomentSynthesisOn N (IndepMV.physicalMomentCoeff (R.H.scatCoeff q t))
      (IndepMV.transportProfile R.sourcePhysicalSolution f0 t) := by
  rw [R.transportProfile_eq_scatteringProfile hq hqm ht]
  apply IndepMV.scatteringProfile_momentSynthesisOn
    (fun alpha _ => R.H.finiteGevreyCoeff_scatCoeff hq t alpha) P.hlam2 (s_pos P)
  intro alpha halpha x v
  have hv : ((IndepMV.velMonomial alpha v : ℝ) : ℂ) =
      CylinderFourier.velMonomial alpha v := by
    simp only [IndepMV.velMonomial, CylinderFourier.velMonomial]
    push_cast
    rfl
  rw [hv]
  exact R.profileReconstruction_moment_scatCoeff hq ht (by
    rw [mem_multiIndexLeDeg]
    exact (IndepMV.mem_multiIdx.mp halpha).trans hN) x v

end
end LandauDamping
