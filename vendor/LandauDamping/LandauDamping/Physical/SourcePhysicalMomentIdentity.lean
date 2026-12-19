import LandauDamping.Physical.SourcePhysicalMomentSynthesis
import LandauDamping.Book.Independent.SourceFullCoeffContinuity

/-! # The literal equilibrium leaf of full physical moment synthesis -/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Limit

noncomputable section

variable {d : ℕ}

/-- Gevrey decay supplies all licenses needed for additivity of reconstruction. -/
theorem Limit.profileReconstruction_add_of_decay
    {a b : MixedCoeffField d d} {C₁ C₂ lam₁ lam₂ s₁ s₂ : ℝ}
    (ha : HasMixedGevreyDecay a C₁ lam₁ s₁)
    (hb : HasMixedGevreyDecay b C₂ lam₂ s₂)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (fun k eta => a k eta + b k eta) x v =
      profileReconstruction a x v + profileReconstruction b x v := by
  apply profileReconstruction_add x v
  · exact ha.summable_latticeTerm x
  · exact hb.summable_latticeTerm x
  · refine ⟨((ha.continuous_latticeProfile_freq x).mul
      (continuous_velocityMode_freq v)).aestronglyMeasurable, ?_⟩
    refine (ha.integrable_latticeProfile x).hasFiniteIntegral.congr' ?_
    filter_upwards with eta
    rw [norm_mul, norm_velocityMode, mul_one]
  · refine ⟨((hb.continuous_latticeProfile_freq x).mul
      (continuous_velocityMode_freq v)).aestronglyMeasurable, ?_⟩
    refine (hb.integrable_latticeProfile x).hasFiniteIntegral.congr' ?_
    filter_upwards with eta
    rw [norm_mul, norm_velocityMode, mul_one]

/-- Free transport of a decaying coefficient is the corresponding position shear at the level
of the normalized project reconstruction. -/
theorem Limit.profileReconstruction_coeffShear_of_decay
    {a : MixedCoeffField d d} {C C' lam lam' s s' : ℝ} (t : ℝ)
    (ha : HasMixedGevreyDecay a C lam s)
    (hshift : HasMixedGevreyDecay
      (fun k eta => a k (eta + t • latticeToEuclidean k)) C' lam' s')
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (fun k eta => a k (eta + t • latticeToEuclidean k)) x v =
      profileReconstruction a (fun i => x i - t * v i) v := by
  have hsynth (b : MixedCoeffField d d) : IndepMV.IsMixedSynthesis b (IndepMV.synth b) := by
    intro z w
    rw [IndepMV.synth, ← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  have hleft :=
    (IndepMV.isMixedSynthesis_iff_profileReconstruction hshift _).mp
      (hsynth (fun k eta => a k (eta + t • latticeToEuclidean k))) x v
  have hright :=
    (IndepMV.isMixedSynthesis_iff_profileReconstruction ha _).mp (hsynth a)
      (fun i => x i - t * v i) v
  have hshear := IndepMV.synth_coeffShear a t x v
  rw [hleft, hright] at hshear
  exact mul_left_cancel₀ (inv_ne_zero (fourierModeNormalization_ne_zero_complex d)) hshear

/-- The global pointwise moment representative belongs to the same coefficient class as the
global `L²`-selected moment. -/
theorem Limit.GlobalEquationFamily.globalMomentRep_ae_eq_globalMoment
    {P : LDParameters d} (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hbudget : (∑ i, alpha i) + q ≤ Nat.floor P.m) :
    mixedCoeffUncurry (H.globalMomentRep alpha t) =ᵐ[coeffMeasure d d]
      mixedCoeffUncurry (H.globalMoment t alpha) := by
  let n := Nat.ceil t + 1
  have htn := H.mem_Icc_horizonCeil ht
  have h := (H.horizon n).toEpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment
    hq ⟨t, htn⟩ halpha hbudget
  rw [H.globalMomentRep_eq_horizon alpha ht n,
    H.globalMoment_eq_horizon ht n htn alpha,
    (H.horizon n).toEpsilonLimitSetup.limitMomentReal_of_mem htn alpha]
  exact h

/-- The signed canonical equilibrium coefficient synthesizes the literal velocity moment of the
undilated Schwartz equilibrium. -/
theorem IndepMV.isMixedSynthesis_physicalEquilibriumMoment
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (alpha : Fin d → ℕ) :
    IndepMV.IsMixedSynthesis
      (IndepMV.physicalMomentCoeff
        (analyticMomentFamilyOfSchwartz (velocityDilate f0)) alpha)
      (fun _ v => ((velMonomial alpha v : ℝ) : ℂ) * f0 v) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    velocityAnalysis (fun v => coordMonomial alpha v * f0 v)
  apply IndepMV.isMixedSynthesis_of_zeroMode _ g
  · intro k hk eta
    simp only [IndepMV.physicalMomentCoeff]
    rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_of_ne
      (schwartzProfile (velocityDilate f0)) alpha hk eta, mul_zero]
  · funext eta
    simp only [IndepMV.physicalMomentCoeff]
    rw [analyticMomentFamilyOfSchwartz_velocityDilate_eq_physMomentCoeff,
      physMomentCoeff_const_position_zero]
    dsimp [g]
    have hnu := fourierModeNormalization_ne_zero_complex d
    have hsgn : (-1 : ℂ) ^ (∑ i, alpha i) * (-1 : ℂ) ^ (∑ i, alpha i) = 1 := by
      rw [← mul_pow]
      simp
    calc
      _ =
          (((-1 : ℂ) ^ (∑ i, alpha i) * (-1 : ℂ) ^ (∑ i, alpha i)) *
            ((PeriodicSynthesis.fourierModeNormalization d : ℂ) *
              (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹)) *
            velocityAnalysis (fun v => coordMonomial alpha v * f0 v) eta := by ring
      _ = _ := by rw [hsgn, mul_inv_cancel₀ hnu, one_mul, one_mul]
  · intro v
    change ((velMonomial alpha v : ℝ) : ℂ) * f0 v = velocitySynthesis g v
    dsimp only [g]
    rw [coordMonomial_eq_velMonomial]
    have hfun : ((CylinderFourier.velMulCLM alpha f0 :
        SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
          EuclideanSpace ℝ (Fin d) → ℂ) =
        fun w => CylinderFourier.velMonomial alpha w * f0 w := by
      funext w
      rw [CylinderFourier.velMulCLM_apply]
    rw [← hfun]
    convert (velocitySynthesis_velocityAnalysis
      (CylinderFourier.velMulCLM alpha f0).continuous
      (CylinderFourier.velMulCLM alpha f0).integrable
      (integrable_velocitySynthesis_schwartz (CylinderFourier.velMulCLM alpha f0)) v).symm using 1
    rw [CylinderFourier.velMulCLM_apply]
    rw [IndepMV.velMonomial, CylinderFourier.velMonomial]
    push_cast
    rfl

/-- The sheared global representative retains the physical moment reconstruction identity. -/
theorem Limit.SourceConstruction.profileReconstruction_sheared_globalMoment
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (halphaM : (∑ i, alpha i) ≤ M0)
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hbudget : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction
        (fun k eta => (-1 : ℂ) ^ (∑ i, alpha i) *
          R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)) x v =
      velMonomial alpha v *
        profileReconstruction
          (fun k eta => R.H.globalMomentRep 0 t k
            (eta + t • latticeToEuclidean k)) x v := by
  have hqbudget : q ≤ Nat.floor P.m :=
    (Nat.le_add_left q (∑ i, alpha i)).trans hbudget
  obtain ⟨_, _, hshiftα⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components R n hq hsstar
      hlam0 hfin halphaM hbudget
  obtain ⟨_, _, hshift0⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components R n hq hsstar
      hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp) (by simpa using hqbudget)
  have hbaseα := R.H.globalMomentGevrey hq ht.1 hbudget
  have hbase0 := R.H.globalMomentGevrey hq ht.1 (beta := (0 : Fin d → ℕ))
    (by simpa using hqbudget)
  have hsbaseα :=
    LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.const_mul_of_norm_one hbaseα
      ((-1 : ℂ) ^ (∑ i, alpha i)) (by simp)
  have hsshiftα :=
    LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.const_mul_of_norm_one (hshiftα t ht)
      ((-1 : ℂ) ^ (∑ i, alpha i)) (by simp)
  have hshearα := profileReconstruction_coeffShear_of_decay t hsbaseα hsshiftα x v
  have hshear0 := profileReconstruction_coeffShear_of_decay t hbase0 (hshift0 t ht) x v
  let z : X d := fun i => x i - t * v i
  have haeα := R.H.globalMomentRep_ae_eq_globalMoment hq ht.1 halpha hbudget
  have hae0 := R.H.globalMomentRep_ae_eq_globalMoment hq ht.1
    (alpha := (0 : Fin d → ℕ)) (by simp [mem_multiIndexLeDeg]) (by simpa using hqbudget)
  have hrecα : profileReconstruction
      (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMomentRep beta t) alpha) z v =
      profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMoment t beta) alpha) z v := by
    apply profileReconstruction_congr_ae_coeff
    filter_upwards [haeα] with p hp
    change R.H.globalMomentRep alpha t p.1 p.2 =
      R.H.globalMoment t alpha p.1 p.2 at hp
    change (-1 : ℂ) ^ (∑ i, alpha i) * R.H.globalMomentRep alpha t p.1 p.2 =
      (-1 : ℂ) ^ (∑ i, alpha i) * R.H.globalMoment t alpha p.1 p.2
    exact congrArg ((-1 : ℂ) ^ (∑ i, alpha i) * ·) hp
  have hrec0 : profileReconstruction (R.H.globalMomentRep 0 t) z v =
      profileReconstruction (R.H.globalMoment t 0) z v :=
    profileReconstruction_congr_ae_coeff hae0 z v
  calc
    _ = profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMomentRep beta t) alpha) z v :=
      hshearα
    _ = profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMoment t beta) alpha) z v := hrecα
    _ = velMonomial alpha v *
        profileReconstruction (R.H.globalMoment t 0) z v :=
      (R.profileReconstruction_moment_global ht.1 halpha z v).symm
    _ = velMonomial alpha v *
        profileReconstruction (R.H.globalMomentRep 0 t) z v := by rw [hrec0]
    _ = _ := by rw [hshear0]

/-- The canonical full coefficient family reconstructs every retained physical velocity
moment of its zeroth reconstruction. -/
theorem Limit.SourceConstruction.profileReconstruction_fullPhysicalMoment
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W
      (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (halphaM : (∑ i, alpha i) ≤ M0)
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hbudget : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction (R.fullPhysicalMomentCoeff t 0) x v =
      profileReconstruction (R.fullPhysicalMomentCoeff t alpha) x v := by
  have hqbudget : q ≤ Nat.floor P.m :=
    (Nat.le_add_left q (∑ i, alpha i)).trans hbudget
  obtain ⟨_, heqα, hshiftα⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
      R n hq hsstar hlam0 hfin halphaM hbudget
  obtain ⟨_, heq0, hshift0⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
      R n hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
        (by simpa using hqbudget)
  let sgn : ℂ := (-1 : ℂ) ^ (∑ i, alpha i)
  have heqαsigned :=
    LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.const_mul_of_norm_one heqα sgn (by simp [sgn])
  have heqMoment : profileReconstruction (fun k eta =>
      sgn * analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta) x v =
      velMonomial alpha v *
        profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) x v := by
    have hsα := (IndepMV.isMixedSynthesis_iff_profileReconstruction heqαsigned _).mp
      (IndepMV.isMixedSynthesis_physicalEquilibriumMoment f0 alpha) x v
    have hs0raw : IndepMV.IsMixedSynthesis
        (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) (fun _ v => f0 v) := by
      have hcoeff0 : IndepMV.physicalMomentCoeff
          (analyticMomentFamilyOfSchwartz (velocityDilate f0)) (0 : Fin d → ℕ) =
          analyticMomentFamilyOfSchwartz (velocityDilate f0) 0 := by
        funext k eta
        simp [IndepMV.physicalMomentCoeff]
      rw [← hcoeff0]
      simpa [IndepMV.velMonomial] using
        (IndepMV.isMixedSynthesis_physicalEquilibriumMoment f0 (0 : Fin d → ℕ))
    have hs0 := (IndepMV.isMixedSynthesis_iff_profileReconstruction heq0 _).mp
      hs0raw x v
    have hnu : (PeriodicSynthesis.fourierModeNormalization d : ℂ) ≠ 0 :=
      fourierModeNormalization_ne_zero_complex d
    have hsα' := congrArg ((PeriodicSynthesis.fourierModeNormalization d : ℂ) * ·) hsα
    have hs0' := congrArg ((PeriodicSynthesis.fourierModeNormalization d : ℂ) * ·) hs0
    have hsα'' : (PeriodicSynthesis.fourierModeNormalization d : ℂ) *
        (((IndepMV.velMonomial alpha v : ℝ) : ℂ) * f0 v) =
        profileReconstruction (fun k eta => sgn *
          analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta) x v := by
      calc
        _ = (PeriodicSynthesis.fourierModeNormalization d : ℂ) *
            ((PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
              profileReconstruction (fun k eta => sgn *
                analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta) x v) := hsα'
        _ = _ := by field_simp
    have hs0'' : (PeriodicSynthesis.fourierModeNormalization d : ℂ) * f0 v =
        profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) x v := by
      calc
        _ = (PeriodicSynthesis.fourierModeNormalization d : ℂ) *
            ((PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
              profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) x v) := hs0'
        _ = _ := by field_simp
    dsimp only [sgn] at hsα'' ⊢
    rw [← hsα'', ← hs0'']
    simp only [IndepMV.velMonomial, CylinderFourier.velMonomial]
    push_cast
    ring
  have hpert := R.profileReconstruction_sheared_globalMoment n hq hsstar hlam0 hfin ht
    halphaM halpha hbudget x v
  have hfullα : profileReconstruction (R.fullPhysicalMomentCoeff t alpha) x v =
      profileReconstruction (fun k eta =>
        sgn * analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta) x v +
      profileReconstruction (fun k eta => sgn *
        R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)) x v := by
    have hc : R.fullPhysicalMomentCoeff t alpha = fun k eta => sgn *
        (analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta +
          R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)) := by
      funext k eta
      rw [SourceConstruction.fullPhysicalMomentCoeff_apply]
    rw [hc]
    change profileReconstruction (fun k eta => sgn *
      (analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha k eta +
        R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k))) x v = _
    rw [profileReconstruction_const_mul]
    rw [profileReconstruction_add_of_decay heqα (hshiftα t ht)]
    rw [profileReconstruction_const_mul, profileReconstruction_const_mul]
    ring
  have hfull0 : profileReconstruction (R.fullPhysicalMomentCoeff t 0) x v =
      profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) x v +
      profileReconstruction (fun k eta =>
        R.H.globalMomentRep 0 t k (eta + t • latticeToEuclidean k)) x v := by
    have hc : R.fullPhysicalMomentCoeff t 0 = fun k eta =>
        analyticMomentFamilyOfSchwartz (velocityDilate f0) 0 k eta +
          R.H.globalMomentRep 0 t k (eta + t • latticeToEuclidean k) := by
      funext k eta
      rw [SourceConstruction.fullPhysicalMomentCoeff_apply]
      simp
    rw [hc]
    exact profileReconstruction_add_of_decay heq0 (hshift0 t ht) x v
  rw [hfull0, hfullα, heqMoment]
  change profileReconstruction (fun k eta => sgn *
      R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)) x v =
    velMonomial alpha v * profileReconstruction (fun k eta =>
      R.H.globalMomentRep 0 t k (eta + t • latticeToEuclidean k)) x v at hpert
  rw [hpert]
  ring

/-- Reconstruction identities and Gevrey decay package directly into the independent finite
moment-synthesis predicate. -/
theorem IndepMV.isMomentSynthesisOn_of_profileReconstruction
    {N : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hdecay : ∀ alpha ∈ multiIndexLeDeg d N,
      ∃ C lam s, HasMixedGevreyDecay (a alpha) C lam s)
    (hu : ∀ x v, u x v = (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
      profileReconstruction (a 0) x v)
    (hmoment : ∀ alpha ∈ multiIndexLeDeg d N, ∀ x v,
      ((velMonomial alpha v : ℝ) : ℂ) * profileReconstruction (a 0) x v =
        profileReconstruction (a alpha) x v) :
    IndepMV.IsMomentSynthesisOn N a u := by
  intro alpha halpha
  have hα : alpha ∈ multiIndexLeDeg d N := by
    simpa only [mem_multiIndexLeDeg, IndepMV.mem_multiIdx] using halpha
  obtain ⟨C, lam, s, hαdecay⟩ := hdecay alpha hα
  apply (IndepMV.isMixedSynthesis_iff_profileReconstruction
    hαdecay _).2
  intro x v
  rw [hu x v]
  calc
    ((velMonomial alpha v : ℝ) : ℂ) *
        ((PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
          profileReconstruction (a 0) x v) =
      (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
        (((velMonomial alpha v : ℝ) : ℂ) *
          profileReconstruction (a 0) x v) := by ring
    _ = _ := congrArg ((PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ * ·)
      (hmoment alpha hα x v)

/-- On a retained moment range, the canonical full coefficient family synthesizes all velocity
moments of its zeroth synthesis. -/
theorem Limit.SourceConstruction.fullMomentSynthesisOn
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W
      (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (n N : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hNM : N ≤ M0) (hbudget : N + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) :
    IndepMV.IsMomentSynthesisOn N (R.fullPhysicalMomentCoeff t)
      (IndepMV.synth (R.fullPhysicalMomentCoeff t 0)) := by
  apply IndepMV.isMomentSynthesisOn_of_profileReconstruction
  · intro alpha halpha
    have halphaN : (∑ i, alpha i) ≤ N := by
      simpa only [mem_multiIndexLeDeg] using halpha
    obtain ⟨C, hC⟩ :=
      LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
        R n hq hsstar hlam0 hfin (alpha := alpha) (halphaN.trans hNM)
          (by omega : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    exact ⟨C, _, _, hC t ht⟩
  · intro x v
    obtain ⟨C, hC⟩ :=
      LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
        R n hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
          (by simpa using (Nat.le_add_left q N).trans hbudget)
    exact (IndepMV.isMixedSynthesis_iff_profileReconstruction (hC t ht) _).mp
      (IndepMV.isMixedSynthesis_synth _) x v
  · intro alpha halpha x v
    have halphaN : (∑ i, alpha i) ≤ N := by
      simpa only [mem_multiIndexLeDeg] using halpha
    have hmono : ((IndepMV.velMonomial alpha v : ℝ) : ℂ) = velMonomial alpha v := by
      simp only [IndepMV.velMonomial, CylinderFourier.velMonomial]
      push_cast
      rfl
    rw [hmono]
    exact R.profileReconstruction_fullPhysicalMoment n hq hsstar hlam0 hfin ht
      (halphaN.trans hNM) (by simp only [mem_multiIndexLeDeg]; omega)
      (by omega : (∑ i, alpha i) + q ≤ Nat.floor P.m) x v

/-- On a horizon, the zeroth canonical full synthesis is the constructed global solution. -/
theorem Limit.SourceConstruction.synth_fullPhysicalMomentCoeff_zero_eq_globalClassicalSolution
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W
      (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hbudget : q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    IndepMV.synth (R.fullPhysicalMomentCoeff t 0) x v =
      R.H.globalClassicalSolution t x v := by
  obtain ⟨C, hfull⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
      R n hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
        (by simpa using hbudget)
  have hsynth := (IndepMV.isMixedSynthesis_iff_profileReconstruction (hfull t ht) _).mp
    (IndepMV.isMixedSynthesis_synth (R.fullPhysicalMomentCoeff t 0)) x v
  rw [hsynth]
  rw [R.H.globalClassicalSolution_eq_horizon hq hbudget n ht.1 ht x v]
  rw [EpsilonLimitEquationSetup.classicalSolution, R.H.equilibrium_eq n, R.equilibrium]
  rw [← R.H.globalCoeff_eq_limitCoeffRep hq hbudget n ht.1 ht]
  congr 2
  obtain ⟨_, heq0, hshift0⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
      R n hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
        (by simpa using hbudget)
  have hbase0 := R.H.globalMomentGevrey hq ht.1
    (beta := (0 : Fin d → ℕ)) (by simpa using hbudget)
  have hshear := profileReconstruction_coeffShear_of_decay t hbase0 (hshift0 t ht) x v
  have hc : R.fullPhysicalMomentCoeff t 0 = fun k eta =>
      analyticMomentFamilyOfSchwartz (velocityDilate f0) 0 k eta +
        R.H.globalMomentRep 0 t k (eta + t • latticeToEuclidean k) := by
    funext k eta
    rw [SourceConstruction.fullPhysicalMomentCoeff_apply]
    simp
  rw [hc, profileReconstruction_add_of_decay heq0 (hshift0 t ht), hshear]
  rw [profileReconstruction_velocityDilate, profileReconstruction_velocityDilate]
  congr 2

end

end LandauDamping
