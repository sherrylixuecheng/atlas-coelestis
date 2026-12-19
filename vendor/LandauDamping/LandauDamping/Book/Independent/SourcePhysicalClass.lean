import LandauDamping.Book.Independent.SourceFullCoeffContinuity
import LandauDamping.Book.Independent.SynthesisSobolevContinuity
import LandauDamping.Physical.SourcePhysicalMomentIdentity

/-! # Physical Sobolev continuity of the constructed coefficient family -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- On a construction horizon, the canonical moment coefficient family gives a continuous
physical Sobolev synthesis.  The separate reconstruction theorem supplies `hsynth`. -/
theorem Limit.SourceConstruction.continuousPhysicalHkEllOn_fullPhysicalMomentCoeff_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W (Limit.analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W f0 EC KF epsStar u)
    (n K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hprofile : Limit.AnalyticProfileL2 M0 lam0 (Limit.schwartzProfile f0))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m)
    (hsynth : ∀ t ∈ Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T,
      IsMomentSynthesisOn L (R.fullPhysicalMomentCoeff t)
        (synth (R.fullPhysicalMomentCoeff t 0))) :
    ContinuousPhysicalHkEllOn K L
      (fun t => synth (R.fullPhysicalMomentCoeff t 0))
      (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) := by
  classical
  let T := (R.H.horizon n).toEpsilonLimitSetup.T
  have hT : 0 ≤ T := (R.H.horizon n).toEpsilonLimitSetup.hT0
  let rho := min P.lam1 (lam P T / (2 + T) ^ P.s)
  have hrho : 0 < rho := lt_min
    (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0)))
    (div_pos (lam_pos P T) (Real.rpow_pos_of_pos (by linarith) _))
  let A : ℝ → (Fin d → ℕ) → MixedCoeffField d d := fun tau alpha =>
    R.fullPhysicalMomentCoeff (Set.projIcc (0 : ℝ) T hT tau) alpha
  have hAfin : ∀ tau, ∀ alpha ∈ multiIdx d L,
      FiniteGevreyCoeff (rho / 2) P.s (A tau alpha) := by
    intro tau alpha halpha
    have halphaL : (∑ i, alpha i) ≤ L := (mem_multiIdx.mp halpha)
    obtain ⟨C, hC⟩ :=
      Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
        R n hq hsstar hlam0 hprofile (halphaL.trans hLM)
          (by omega : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    exact LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.finiteGevreyCoeff_half
      (hC _ (Set.projIcc (0 : ℝ) T hT tau).property)
  have hAconv : ∀ t ∈ Icc (0 : ℝ) T, ∀ alpha ∈ multiIdx d L,
      Tendsto (fun tau => (ennMixedL2 (fun k eta =>
        ENNReal.ofReal (gevWeight (rho / 2) P.s k eta) *
          ‖(A tau alpha - A t alpha) k eta‖ₑ)).toReal)
        (nhdsWithin t (Icc (0 : ℝ) T)) (nhds 0) := by
    intro t ht alpha halpha
    have halphaL : (∑ i, alpha i) ≤ L := mem_multiIdx.mp halpha
    have hlim := Limit.SourceConstruction.tendsto_fullPhysicalMomentCoeff_sub_horizon
      R n hq hsstar hlam0 hprofile (halphaL.trans hLM)
        (by omega : (∑ i, alpha i) + 1 + q ≤ Nat.floor P.m) ht
    dsimp only [A, rho, T]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with tau htau
    have hptau : (Set.projIcc (0 : ℝ) T hT tau : ℝ) = tau :=
      congrArg Subtype.val (Set.projIcc_of_mem hT htau)
    have hpt : (Set.projIcc (0 : ℝ) T hT t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem hT ht)
    change (Set.projIcc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T hT tau : ℝ) = tau
      at hptau
    change (Set.projIcc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T hT t : ℝ) = t
      at hpt
    rw [hptau, hpt]
  have hAsynth : ∀ t ∈ Icc (0 : ℝ) T,
      IsMomentSynthesisOn L (A t) (synth (A t 0)) := by
    intro t ht
    have hp : (Set.projIcc (0 : ℝ) T hT t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem hT ht)
    have hAt : A t = R.fullPhysicalMomentCoeff t := by
      funext alpha k eta
      exact congrArg (fun r => R.fullPhysicalMomentCoeff r alpha k eta) hp
    rw [hAt]
    exact hsynth t ht
  have hcont := continuousPhysicalHkEllOn_synth (K := K) (Icc (0 : ℝ) T) A hAsynth hAfin
    (by positivity) (by have := P.hs_lo; linarith) hAconv
  have heq : ∀ t ∈ Icc (0 : ℝ) T,
      synth (A t 0) = synth (R.fullPhysicalMomentCoeff t 0) := by
    intro t ht
    have hp : (Set.projIcc (0 : ℝ) T hT t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem hT ht)
    congr 1
    funext k eta
    exact congrArg (fun r => R.fullPhysicalMomentCoeff r 0 k eta) hp
  refine ⟨fun t ht => by
    change MemPhysicalHkEll K L (synth (R.fullPhysicalMomentCoeff t 0))
    rw [← heq t ht]
    exact hcont.1 t ht, ?_⟩
  intro t ht
  apply (hcont.2 t ht).congr'
  filter_upwards [self_mem_nhdsWithin] with tau htau
  exact congrArg₂ (physicalHkEllDistance K L) (heq tau htau) (heq t ht)

/-- The canonical full coefficient family of the source construction is continuous in every
finite physical Sobolev class allowed by the retained moment budget. -/
theorem Limit.SourceConstruction.continuousPhysicalHkEllOn_fullPhysicalMomentCoeff
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    (n K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hprofile : Limit.AnalyticProfileL2 M0 lam0
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) :
    ContinuousPhysicalHkEllOn K L
      (fun t => synth (R.fullPhysicalMomentCoeff t 0))
      (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) := by
  apply LandauDamping.IndepMV.Limit.SourceConstruction.continuousPhysicalHkEllOn_fullPhysicalMomentCoeff_horizon
    R n K L hq hsstar hlam0 hprofile hLM hbudget
  intro t ht
  exact R.fullMomentSynthesisOn n L hq hsstar hlam0 hprofile hLM
    (by omega : L + q ≤ Nat.floor P.m) ht

/-- The constructed global solution itself is continuous in the physical Sobolev class on each
construction horizon. -/
theorem Limit.SourceConstruction.continuousPhysicalHkEllOn_globalClassicalSolution_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W
      (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W (Limit.velocityDilate f0) EC KF epsStar u)
    (n K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hprofile : Limit.AnalyticProfileL2 M0 lam0
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) :
    ContinuousPhysicalHkEllOn K L R.H.globalClassicalSolution
      (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) := by
  have hc :=
    LandauDamping.IndepMV.Limit.SourceConstruction.continuousPhysicalHkEllOn_fullPhysicalMomentCoeff
      R n K L hq hsstar hlam0 hprofile hLM hbudget
  have heq : ∀ t ∈ Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T,
      synth (R.fullPhysicalMomentCoeff t 0) = R.H.globalClassicalSolution t := by
    intro t ht
    funext x v
    exact R.synth_fullPhysicalMomentCoeff_zero_eq_globalClassicalSolution n hq hsstar
      hlam0 hprofile (by omega : q ≤ Nat.floor P.m) ht x v
  refine ⟨fun t ht => by rw [← heq t ht]; exact hc.1 t ht, ?_⟩
  intro t ht
  apply (hc.2 t ht).congr'
  filter_upwards [self_mem_nhdsWithin] with tau htau
  exact congrArg₂ (physicalHkEllDistance K L) (heq tau htau) (heq t ht)

end

end LandauDamping.IndepMV
