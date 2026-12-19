import LandauDamping.Book.Independent.PhysicalCompetitor
import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Book.PublicAssembly.SourceConstructionTrace
import LandauDamping.Physical.SourcePhysicalMomentIdentity
import LandauDamping.Physical.PhysicalCoeffIdentification
import LandauDamping.Physical.PhysicalDensitySynthesis
import LandauDamping.Physical.SourceGlobalClassical
import LandauDamping.Physical.SourceReconstructionReal
import LandauDamping.Physical.CompetitorFieldSummable
import LandauDamping.Physical.PeriodicDetermination

/-! # The constructed solution as an independent physical competitor -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d : ℕ}

/-- A periodic function in the project's lattice-shift convention satisfies the coordinate
periodicity clause used by the independent statement. -/
theorem periodicUpdate_of_periodicX2pi
    {G : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ∀ v, PeriodicX2pi fun x => G x v) (i : Fin d) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    G (Function.update x i (x i + 2 * Real.pi)) v = G x v := by
  let n : LatticeVec d := Pi.single i 1
  have h := hG v n x
  have hx : x + twoPiShift n = Function.update x i (x i + 2 * Real.pi) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [n, twoPiShift]
    · simp [n, twoPiShift, hji]
  rwa [hx] at h

/-- The all-time representative used by the independent statement.  The construction supplies
the forward solution; before time zero it is extended by the stationary equilibrium. -/
def SourceConstruction.sourcePhysicalSolution {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u) (t : ℝ)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if 0 ≤ t then R.H.globalClassicalSolution t x v else f0 v

@[simp] theorem SourceConstruction.sourcePhysicalSolution_of_nonneg {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    {t : ℝ} (ht : 0 ≤ t) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    R.sourcePhysicalSolution t x v = R.H.globalClassicalSolution t x v := by
  simp [SourceConstruction.sourcePhysicalSolution, ht]

@[simp] theorem SourceConstruction.sourcePhysicalSolution_of_neg {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    {t : ℝ} (ht : t < 0) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    R.sourcePhysicalSolution t x v = f0 v := by
  simp [SourceConstruction.sourcePhysicalSolution, not_le_of_gt ht]

/-- The all-time source solution is periodic in every spatial coordinate. -/
theorem SourceConstruction.periodicX2pi_sourcePhysicalSolution {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun x => R.sourcePhysicalSolution t x v := by
  by_cases ht : 0 ≤ t
  · simp only [R.sourcePhysicalSolution_of_nonneg ht]
    unfold GlobalEquationFamily.globalClassicalSolution
    unfold EpsilonLimitEquationSetup.classicalSolution
    intro k x
    have hx : x + twoPiShift k - t • euclideanToX v =
        (x - t • euclideanToX v) + twoPiShift k := by
      funext i
      simp
      ring
    change (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
        (_ + profileReconstruction _ (x + twoPiShift k - t • euclideanToX v) v) =
      (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
        (_ + profileReconstruction _ (x - t • euclideanToX v) v)
    have hp := periodicX2pi_profileReconstruction
      ((R.H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t) v k
        (x - t • euclideanToX v)
    change profileReconstruction _ ((x - t • euclideanToX v) + twoPiShift k) v =
      profileReconstruction _ (x - t • euclideanToX v) v at hp
    rw [hx, hp]
  · have ht' : t < 0 := lt_of_not_ge ht
    simp only [R.sourcePhysicalSolution_of_neg ht']
    intro k x
    rfl

/-- The canonical zeroth full coefficient synthesizes the all-time physical extension. -/
theorem SourceConstruction.isMixedSynthesis_fullPhysicalMomentCoeff_zero
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hbudget : q ≤ Nat.floor P.m) (t : ℝ) :
    IndepMV.IsMixedSynthesis (R.fullPhysicalMomentCoeff t 0)
      (R.sourcePhysicalSolution t) := by
  by_cases ht : 0 ≤ t
  · intro x v
    rw [R.sourcePhysicalSolution_of_nonneg ht]
    rw [← R.synth_fullPhysicalMomentCoeff_zero_eq_globalClassicalSolution
      (Nat.ceil t + 1) hq hsstar hlam0 hfin hbudget (R.H.mem_Icc_horizonCeil ht) x v]
    exact IndepMV.isMixedSynthesis_synth _ x v
  · have ht' : t < 0 := lt_of_not_ge ht
    have hc : R.fullPhysicalMomentCoeff t 0 =
        IndepMV.physicalMomentCoeff
          (analyticMomentFamilyOfSchwartz (velocityDilate f0)) 0 := by
      funext k eta
      rw [SourceConstruction.fullPhysicalMomentCoeff_apply]
      simp [R.H.globalMomentRep_of_neg 0 ht, IndepMV.physicalMomentCoeff]
    rw [hc]
    intro x v
    rw [R.sourcePhysicalSolution_of_neg ht']
    simpa [IndepMV.velMonomial] using
      (IndepMV.isMixedSynthesis_physicalEquilibriumMoment f0 (0 : Fin d → ℕ)) x v

/-- The literal density coefficient of the all-time source solution. -/
def SourceConstruction.sourceDensityCoeff {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u) (t : ℝ)
    (k : LatticeVec d) : ℂ :=
  R.fullPhysicalMomentCoeff t 0 k 0

/-- The public-sign electric-field coefficient determined by the density coefficient. -/
def SourceConstruction.sourceFieldCoeff {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u) (t : ℝ)
    (k : LatticeVec d) (j : Fin d) : ℂ :=
  Complex.I * ((k j : ℝ) : ℂ) * (-W k) * R.sourceDensityCoeff t k

/-- At forward times the public field coefficient is exactly the coefficient used by the
construction's physical Vlasov equation. -/
theorem SourceConstruction.sourceFieldCoeff_eq_bareFieldCoeff {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    R.sourceFieldCoeff t k j = bareFieldCoeff W (R.H.globalCoeff t) t k j := by
  rw [SourceConstruction.sourceFieldCoeff, SourceConstruction.sourceDensityCoeff,
    congrFun (congrFun (R.fullPhysicalMomentCoeff_zero t) k) 0]
  by_cases hk : k = 0
  · subst k
    simp [bareFieldCoeff]
  · rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_of_ne
      (schwartzProfile (velocityDilate f0)) 0 hk 0]
    simp only [zero_add, bareFieldCoeff, bareTrace]
    push_cast
    ring

/-- On every forward half-open slab, the all-time extension has the construction's joint
classical regularity. -/
theorem SourceConstruction.contDiffOn_one_sourcePhysicalSolution_Ico {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 1
      (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        R.sourcePhysicalSolution p.1 p.2.1 p.2.2)
      (Set.Ico (0 : ℝ) T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  apply (R.H.contDiffOn_one_globalClassicalSolution_Ico hq hq0 hT).congr
  intro p hp
  exact R.sourcePhysicalSolution_of_nonneg hp.1.1 p.2.1 p.2.2

/-- The all-time source extension is real-valued when the literal equilibrium is real. -/
theorem SourceConstruction.star_sourcePhysicalSolution_eq_self {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (hf0 : ∀ v, conj (f0 v) = f0 v) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    conj (R.sourcePhysicalSolution t x v) = R.sourcePhysicalSolution t x v := by
  by_cases ht : 0 ≤ t
  · simp only [R.sourcePhysicalSolution_of_nonneg ht]
    apply R.H.star_globalClassicalSolution_eq_self
    rw [R.H.equilibrium_eq 0, R.equilibrium]
    exact IndepMV.analyticMomentFamily_velocityDilate_zero_conjRefl f0 hf0
  · have ht' : t < 0 := lt_of_not_ge ht
    simp only [R.sourcePhysicalSolution_of_neg ht']
    exact hf0 v

/-- The all-time extension has the literal source initial datum. -/
theorem SourceConstruction.sourcePhysicalSolution_zero_source {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    R.sourcePhysicalSolution 0 x v = f0 v + u x v := by
  rw [R.sourcePhysicalSolution_of_nonneg le_rfl]
  exact R.globalClassicalSolution_zero_velocityDilate_source D hs x v

/-- The all-time extension satisfies the independent public-sign Vlasov equation at every
positive time. -/
theorem SourceConstruction.sourcePhysicalSolution_vlasov {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (hq : d < 2 * Nat.floor P.m) {t : ℝ} (ht : 0 < t)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt
        (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          R.sourcePhysicalSolution p.1 p.2.1 p.2.2) L (t, x, v) ∧
      L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) +
        ∑ j : Fin d,
          (∑' k : LatticeVec d, R.sourceFieldCoeff t k j * IndepMV.posChar k x) *
            L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0 := by
  obtain ⟨L, hL, heq⟩ := R.vlasov hq ht x v
  have hevent :
      (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        R.H.globalClassicalSolution p.1 p.2.1 p.2.2) =ᶠ[nhds (t, x, v)]
      (fun p => R.sourcePhysicalSolution p.1 p.2.1 p.2.2) := by
    have hopen : IsOpen {p : ℝ × X d × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds ht] with p hp
    exact (R.sourcePhysicalSolution_of_nonneg hp.le p.2.1 p.2.2).symm
  refine ⟨L, hL.congr_of_eventuallyEq hevent.symm, ?_⟩
  have hfield (j : Fin d) :
      physicalField W (R.H.globalCoeff t) t x j =
        ∑' k : LatticeVec d, R.sourceFieldCoeff t k j * IndepMV.posChar k x := by
    rw [physicalField]
    apply tsum_congr
    intro k
    rw [R.sourceFieldCoeff_eq_bareFieldCoeff]
    rfl
  simpa only [hfield] using heq

end

end LandauDamping.Limit
