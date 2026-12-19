import LandauDamping.Book.Independent.SourcePhysicalClassAllTime
import LandauDamping.Physical.SourcePhysicalCompetitor

/-! # Density and mass data of the constructed physical competitor -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis
open scoped ComplexConjugate

noncomputable section
variable {d : ℕ}

/-- The displayed source density coefficient is the literal physical density Fourier coefficient. -/
theorem SourceConstruction.sourceDensityCoeff_eq_physCoeff
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (K L N : ℕ) {q M0 : ℕ} (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hq : d < 2 * q)
    (hsstar : P.sstar < 1) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m)
    (t : ℝ) (k : LatticeVec d) :
    (fourierModeNormalization d : ℂ) * physCoeff (R.sourcePhysicalSolution t) k 0 =
      R.sourceDensityCoeff t k := by
  have huI :=
    LandauDamping.IndepMV.Limit.SourceConstruction.memPhysicalHkEll_sourcePhysicalSolution
      R K L hq hsstar hlam0 hfin hLM hbudget t
  have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
    (IndepMV.memPhysicalHkEll_iff K L _).mp huI
  have hsynth := R.isMixedSynthesis_fullPhysicalMomentCoeff_zero hq hsstar hlam0 hfin
    (by exact (Nat.le_add_left q (L + 1)).trans hbudget) t
  have hqfloor : q ≤ Nat.floor P.m := (Nat.le_add_left q (L + 1)).trans hbudget
  have hb : ∃ C lam s, HasMixedGevreyDecay (R.fullPhysicalMomentCoeff t 0) C lam s := by
    by_cases ht : 0 ≤ t
    · obtain ⟨C, hC⟩ :=
        LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
          R (Nat.ceil t + 1) hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
            (by simpa using hqfloor)
      exact ⟨C, _, _, hC t (R.H.mem_Icc_horizonCeil ht)⟩
    · obtain ⟨C, heq, _⟩ :=
        LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
          R 0 hq hsstar hlam0 hfin (alpha := (0 : Fin d → ℕ)) (by simp)
            (by simpa using hqfloor)
      have hc : R.fullPhysicalMomentCoeff t 0 =
          analyticMomentFamilyOfSchwartz (velocityDilate f0) 0 := by
        funext l eta
        rw [SourceConstruction.fullPhysicalMomentCoeff_apply]
        simp [R.H.globalMomentRep_of_neg 0 ht]
      rw [hc]
      exact ⟨C, _, _, heq⟩
  obtain ⟨C, lam, s, hb⟩ := hb
  exact fourierModeNormalization_mul_physCoeff_eq_of_isMixedSynthesis
    N hN1 hNd hNK hL (R.periodicX2pi_sourcePhysicalSolution t) hu hb hsynth k 0

/-- The displayed source density coefficients synthesize the literal velocity density. -/
theorem SourceConstruction.isTorusSynthesis_sourceDensityCoeff
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (K L N : ℕ) {q M0 : ℕ} (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hq : d < 2 * q)
    (hsstar : P.sstar < 1) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) (t : ℝ) :
    IndepMV.IsTorusSynthesis (R.sourceDensityCoeff t)
      (fun x => ∫ v, R.sourcePhysicalSolution t x v) := by
  have huI :=
    LandauDamping.IndepMV.Limit.SourceConstruction.memPhysicalHkEll_sourcePhysicalSolution
      R K L hq hsstar hlam0 hfin hLM hbudget t
  have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
    (IndepMV.memPhysicalHkEll_iff K L _).mp huI
  have hs := isTorusSynthesis_density_of_memPhysHkEll N hN1 hNd hNK hL
    (R.periodicX2pi_sourcePhysicalSolution t) hu
  intro x
  rw [hs x]
  apply tsum_congr
  intro k
  change ((fourierModeNormalization d : ℂ) *
      physCoeff (R.sourcePhysicalSolution t) k 0) * IndepMV.posChar k x = _
  rw [R.sourceDensityCoeff_eq_physCoeff K L N hN1 hNd hNK hL hq hsstar
    hlam0 hfin hLM hbudget t k]

/-- The displayed density series is absolutely summable at every time. -/
theorem SourceConstruction.summable_norm_sourceDensityCoeff
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (K L N : ℕ) {q M0 : ℕ} (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hq : d < 2 * q)
    (hsstar : P.sstar < 1) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) (t : ℝ) :
    Summable fun k : LatticeVec d => ‖R.sourceDensityCoeff t k‖ := by
  have huI :=
    LandauDamping.IndepMV.Limit.SourceConstruction.memPhysicalHkEll_sourcePhysicalSolution
      R K L hq hsstar hlam0 hfin hLM hbudget t
  have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
    (IndepMV.memPhysicalHkEll_iff K L _).mp huI
  have hsum := summable_norm_boxCoeff_density_of_memPhysHkEll N hN1 hNd hNK hL
    (R.periodicX2pi_sourcePhysicalSolution t) hu
  have hsum' : Summable fun k => ‖physCoeff (R.sourcePhysicalSolution t) k 0‖ := by
    simpa only [boxCoeff_velocityIntegral] using hsum
  refine (hsum'.mul_left ‖(fourierModeNormalization d : ℂ)‖).congr fun k => ?_
  rw [← norm_mul, R.sourceDensityCoeff_eq_physCoeff K L N hN1 hNd hNK hL hq
    hsstar hlam0 hfin hLM hbudget t k]

/-- On a forward slab the all-time extension is continuous in the required physical class. -/
theorem SourceConstruction.continuousPhysicalHkEllOn_sourcePhysicalSolution
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (n K L : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m) :
    IndepMV.ContinuousPhysicalHkEllOn K L R.sourcePhysicalSolution
      (Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) := by
  have hglobal :=
    LandauDamping.IndepMV.Limit.SourceConstruction.continuousPhysicalHkEllOn_globalClassicalSolution_horizon
      R n K L hq hsstar hlam0 hfin hLM hbudget
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T,
      R.sourcePhysicalSolution t = R.H.globalClassicalSolution t := by
    intro t ht
    funext x v
    exact R.sourcePhysicalSolution_of_nonneg ht.1 x v
  refine ⟨fun t ht => by rw [heq t ht]; exact hglobal.1 t ht, ?_⟩
  intro t ht
  apply (hglobal.2 t ht).congr'
  filter_upwards [self_mem_nhdsWithin] with tau htau
  rw [heq tau htau, heq t ht]

/-- The public-sign source field coefficients are absolutely summable on forward times. -/
theorem SourceConstruction.summable_norm_sourceFieldCoeff
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    {q : ℕ} (hq : d < 2 * q) (hbudget : q ≤ Nat.floor P.m)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin d) :
    Summable fun k : LatticeVec d => ‖R.sourceFieldCoeff t k j‖ := by
  have hsum := R.H.globalFieldPolynomialSummable hq hbudget ht j 0
  rw [R.kernel] at hsum
  simpa only [R.sourceFieldCoeff_eq_bareFieldCoeff, pow_zero, mul_one] using hsum

/-- Zero source mass fixes the total mass of the constructed physical solution to the equilibrium
mass on every forward time. -/
theorem SourceConstruction.sourcePhysicalSolution_totalMass
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (K L N : ℕ) {q M0 : ℕ} (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hq : d < 2 * q) (hm : d < 2 * Nat.floor P.m)
    (hL : d < 2 * L) (hsstar : P.sstar < 1) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m)
    (hzero : IndepMV.sourceTotalMass u = 0) {t : ℝ} (ht : 0 ≤ t) :
    IndepMV.sourceTotalMass (R.sourcePhysicalSolution t) =
      ((((2 * Real.pi) ^ d : ℝ) : ℂ)) * ∫ v, f0 v := by
  have huI :=
    LandauDamping.IndepMV.Limit.SourceConstruction.memPhysicalHkEll_sourcePhysicalSolution
      R K L hq hsstar hlam0 hfin hLM hbudget t
  have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
    (IndepMV.memPhysicalHkEll_iff K L _).mp huI
  have hint : Integrable (Function.uncurry (R.sourcePhysicalSolution t)) (physProdMeasure d) := by
    apply (integrable_physMoment_of_memPhysHkEll (u := R.sourcePhysicalSolution t)
      (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL) hu).congr
    filter_upwards with p
    simp [physMoment, velMonomial]
    rfl
  rw [sourceTotalMass_eq_boxVolume_mul_densityCoeff hint]
  have htrace := R.bareTrace_globalCoeff_zero_of_sourceTotalMass D hm hzero ht
  rw [R.sourceDensityCoeff_eq_physCoeff K L N hN1 hNd hNK hL hq hsstar
    hlam0 hfin hLM hbudget t 0]
  change ((((2 * Real.pi) ^ d : ℝ) : ℂ)) * R.fullPhysicalMomentCoeff t 0 0 0 = _
  rw [congrFun (congrFun (R.fullPhysicalMomentCoeff_zero t) 0) 0]
  simp only [zero_add, bareTrace] at htrace ⊢
  rw [htrace, add_zero, analyticMomentFamilyOfSchwartz_zero_zero,
    fourier_velocityDilate]
  simp [Real.fourier_eq]

/-- The concrete source construction supplies the independently stated physical competitor on
every positive finite time slab. -/
theorem SourceConstruction.isPhysicalCompetitor_sourcePhysicalSolution
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (K L N : ℕ) {q M0 : ℕ} (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hq : d < 2 * q)
    (hm : d < 2 * Nat.floor P.m) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hLM : L ≤ M0) (hbudget : L + 1 + q ≤ Nat.floor P.m)
    (hf0 : ∀ v, conj (f0 v) = f0 v) (hzero : IndepMV.sourceTotalMass u = 0)
    {T : ℝ} (hT : 0 < T) :
    IndepMV.IsPhysicalCompetitor (-W) T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v)
      R.sourcePhysicalSolution R.sourceDensityCoeff R.sourceFieldCoeff := by
  let n := Nat.ceil T
  have hTle : T ≤ (R.H.horizon n).toEpsilonLimitSetup.T := by
    rw [R.horizonTime]
    dsimp only [n]
    exact (Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one)
  have hsubset : Set.Icc (0 : ℝ) T ⊆
      Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T :=
    fun _ ht => ⟨ht.1, ht.2.trans hTle⟩
  have hclassBig := R.continuousPhysicalHkEllOn_sourcePhysicalSolution
    n K L hq hsstar hlam0 hfin hLM hbudget
  have hclass : IndepMV.ContinuousPhysicalHkEllOn K L R.sourcePhysicalSolution
      (Set.Icc (0 : ℝ) T) := by
    refine ⟨fun t ht => hclassBig.1 t (hsubset ht), ?_⟩
    intro t ht
    exact (hclassBig.2 t (hsubset ht)).mono_left (nhdsWithin_mono t hsubset)
  refine ⟨?_, R.contDiffOn_one_sourcePhysicalSolution_Ico hq
    ((Nat.le_add_left q (L + 1)).trans hbudget) hT, ?_, hclass, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t v i x
    exact periodicUpdate_of_periodicX2pi (R.periodicX2pi_sourcePhysicalSolution t) i x v
  · exact R.star_sourcePhysicalSolution_eq_self hf0
  · exact continuousOn_density_of_continuousPhysicalHkEllOn N hN1 hNd hNK hL
      (fun t _ => R.periodicX2pi_sourcePhysicalSolution t) hclass
  · intro t ht x
    have huI := hclass.1 t ht
    have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
      (IndepMV.memPhysicalHkEll_iff K L _).mp huI
    exact integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL
      (R.periodicX2pi_sourcePhysicalSolution t) hu x
  · intro t ht
    have hmass := R.sourcePhysicalSolution_totalMass D K L N hN1 hNd hNK hq hm hL
      hsstar hlam0 hfin hLM hbudget hzero ht.1
    rw [← hmass]
    have huI := hclass.1 t ht
    have hu : MemPhysHkEll K L (R.sourcePhysicalSolution t) :=
      (IndepMV.memPhysicalHkEll_iff K L _).mp huI
    have hint : Integrable (Function.uncurry (R.sourcePhysicalSolution t))
        (physProdMeasure d) := by
      apply (integrable_physMoment_of_memPhysHkEll (u := R.sourcePhysicalSolution t)
        (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL) hu).congr
      filter_upwards with p
      simp [physMoment, velMonomial]
      rfl
    simpa [IndepMV.sourceTotalMass, physProdMeasure, Internal.TorusBox.boxMeasure,
      Internal.TorusBox.sourceBox] using (integral_integral_swap hint)
  · exact R.isTorusSynthesis_sourceDensityCoeff K L N hN1 hNd hNK hL hq hsstar
      hlam0 hfin hLM hbudget
  · intro t _
    exact R.summable_norm_sourceDensityCoeff K L N hN1 hNd hNK hL hq hsstar
      hlam0 hfin hLM hbudget t
  · intro t k j
    rfl
  · intro t ht j
    exact R.summable_norm_sourceFieldCoeff hq
      ((Nat.le_add_left q (L + 1)).trans hbudget) ht.1 j
  · intro t ht x v
    exact R.sourcePhysicalSolution_vlasov hm ht.1 x v

end
end LandauDamping.Limit
