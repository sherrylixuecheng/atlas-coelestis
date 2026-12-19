import LandauDamping.Book.Independent.SourcePhysicalClass
import LandauDamping.Physical.SourcePhysicalCompetitor

/-! # All-time physical Sobolev membership of the source solution -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Geometry Limit MultiIndex PeriodicBox Set

noncomputable section

variable {d : ℕ}

/-- The stationary Schwartz equilibrium belongs to every finite physical Sobolev class, using its
canonical moment synthesis and the same finite Gevrey estimates as the full family. -/
theorem Limit.SourceConstruction.memPhysicalHkEll_stationarySchwartz
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    (K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hprofile : Limit.AnalyticProfileL2 M0 lam0
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + q ≤ Nat.floor P.m) :
    MemPhysicalHkEll K L (fun _ v => f0 v) := by
  classical
  let e : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    physicalMomentCoeff
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0)) alpha
  let rho := min P.lam1
    (lam P (R.H.horizon 0).toEpsilonLimitSetup.T /
      (2 + (R.H.horizon 0).toEpsilonLimitSetup.T) ^ P.s)
  have hrho : 0 < rho := lt_min
    (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0)))
    (div_pos (lam_pos P _) (Real.rpow_pos_of_pos
      (by have := (R.H.horizon 0).toEpsilonLimitSetup.hT0; linarith) _))
  have hefin : ∀ alpha ∈ multiIdx d L, FiniteGevreyCoeff (rho / 2) P.s (e alpha) := by
    intro alpha halpha
    have halphaL : (∑ i, alpha i) ≤ L := mem_multiIdx.mp halpha
    obtain ⟨G, heq, _⟩ :=
      Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
        R 0 hq hsstar hlam0 hprofile (halphaL.trans hLM)
          (by omega : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    have hsigned := Limit.HasMixedGevreyDecay.const_mul_of_norm_one heq
      ((-1 : ℂ) ^ (∑ i, alpha i)) (by simp)
    apply Limit.HasMixedGevreyDecay.finiteGevreyCoeff_half
    have heCoeff : e alpha = (fun k eta => ((-1 : ℂ) ^ (∑ i, alpha i)) *
        Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0) alpha k eta) := by
      funext k eta
      rfl
    rw [heCoeff]
    exact hsigned
  have heq0 : synth (e 0) = fun _ v => f0 v := by
    funext x v
    have h := isMixedSynthesis_physicalEquilibriumMoment f0 (0 : Fin d → ℕ) x v
    have hs := isMixedSynthesis_synth (e 0) x v
    rw [hs]
    symm
    simpa [e, velMonomial] using h
  have hesynth : IsMomentSynthesisOn L e (synth (e 0)) := by
    rw [heq0]
    intro alpha halpha
    exact isMixedSynthesis_physicalEquilibriumMoment f0 alpha
  have hmem := memPhysicalHkEll_synth_of_momentSynthesisOn e hesynth hefin
    (by positivity) (by have := P.hs_lo; linarith) (K := K)
  rwa [heq0] at hmem

/-- The faithful all-time representative belongs pointwise to the requested physical Sobolev
class.  Positive times use a horizon containing `t`; negative times use the stationary Schwartz
extension. -/
theorem Limit.SourceConstruction.memPhysicalHkEll_sourcePhysicalSolution
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    (K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hprofile : Limit.AnalyticProfileL2 M0 lam0
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) :
    ∀ t : ℝ, MemPhysicalHkEll K L (R.sourcePhysicalSolution t) := by
  intro t
  by_cases ht : 0 ≤ t
  · let n := Nat.ceil t + 1
    have htI := R.H.mem_Icc_horizonCeil ht
    have hc :=
      LandauDamping.IndepMV.Limit.SourceConstruction.continuousPhysicalHkEllOn_globalClassicalSolution_horizon
        R n K L hq hsstar hlam0 hprofile hLM hbudget
    have hm := hc.1 t htI
    have heq : R.sourcePhysicalSolution t = R.H.globalClassicalSolution t := by
      funext x v
      exact R.sourcePhysicalSolution_of_nonneg ht x v
    rwa [heq]
  · have ht' : t < 0 := lt_of_not_ge ht
    have hm :=
      LandauDamping.IndepMV.Limit.SourceConstruction.memPhysicalHkEll_stationarySchwartz
        R K L hq hsstar hlam0 hprofile hLM (by omega : L + q ≤ Nat.floor P.m)
    have heq : R.sourcePhysicalSolution t = fun _ v => f0 v := by
      funext x v
      exact R.sourcePhysicalSolution_of_neg ht' x v
    rwa [heq]

end

end LandauDamping.IndepMV
