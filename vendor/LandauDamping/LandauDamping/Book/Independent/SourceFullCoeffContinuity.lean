import LandauDamping.Book.Independent.SourceRetainedShearContinuity
import LandauDamping.Physical.SourcePhysicalMomentSynthesis
import LandauDamping.Limit.EquilibriumBridge.SchwartzGevrey
import LandauDamping.Limit.EpsilonLimit.GlobalMoments
import LandauDamping.Physical.PsiContinuity

/-! # Finite-horizon continuity of the full physical moment coefficients -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- Decaying coefficient fields are closed under addition at a common radius and order. -/
theorem Limit.HasMixedGevreyDecay.add {a b : MixedCoeffField d d} {Ca Cb lam s : ℝ}
    (ha : Limit.HasMixedGevreyDecay a Ca lam s)
    (hb : Limit.HasMixedGevreyDecay b Cb lam s) :
    Limit.HasMixedGevreyDecay (a + b) (Ca + Cb) lam s where
  lam_pos := ha.lam_pos
  s_pos := ha.s_pos
  fiber_cont := fun k => (ha.fiber_cont k).add (hb.fiber_cont k)
  norm_le := by
    intro k eta
    exact (norm_add_le _ _).trans (by
      have h1 := ha.norm_le k eta
      have h2 := hb.norm_le k eta
      linarith)

/-- Multiplication by a unit complex scalar preserves a decay envelope. -/
theorem Limit.HasMixedGevreyDecay.const_mul_of_norm_one
    {a : MixedCoeffField d d} {C lam s : ℝ} (h : Limit.HasMixedGevreyDecay a C lam s)
    (z : ℂ) (hz : ‖z‖ = 1) :
    Limit.HasMixedGevreyDecay (fun k eta => z * a k eta) C lam s where
  lam_pos := h.lam_pos
  s_pos := h.s_pos
  fiber_cont := fun k => continuous_const.mul (h.fiber_cont k)
  norm_le := by intro k eta; simpa [norm_mul, hz] using h.norm_le k eta

/-- A decay class can be weakened simultaneously in radius and Gevrey order. -/
theorem Limit.HasMixedGevreyDecay.mono_radius_order
    {a : MixedCoeffField d d} {C lam s lam' s' : ℝ}
    (h : Limit.HasMixedGevreyDecay a C lam s)
    (hlam' : 0 < lam') (hlelam : lam' ≤ lam) (hs' : 0 < s') (hles : s' ≤ s) :
    Limit.HasMixedGevreyDecay a C lam' s' where
  lam_pos := hlam'
  s_pos := hs'
  fiber_cont := h.fiber_cont
  norm_le := by
    intro k eta
    have hb1 : 1 ≤ mixedBracket k eta := one_le_mixedBracket k eta
    have hp : mixedBracket k eta ^ s' ≤ mixedBracket k eta ^ s :=
      Real.rpow_le_rpow_of_exponent_le hb1 hles
    have hx0 : 0 ≤ mixedBracket k eta ^ s' := Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hm : lam' * mixedBracket k eta ^ s' ≤ lam * mixedBracket k eta ^ s := by
      calc
        lam' * mixedBracket k eta ^ s' ≤ lam * mixedBracket k eta ^ s' := by gcongr
        _ ≤ lam * mixedBracket k eta ^ s := by gcongr; exact h.lam_pos.le
    exact (h.norm_le k eta).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) h.const_nonneg)

/-- The two summands of the full physical moment coefficient admit a common Gevrey radius on a
construction horizon.  This is the componentwise form used by reconstruction linearity. -/
theorem Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W (Limit.analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W f0 EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : Limit.AnalyticProfileL2 M0 lam0 (Limit.schwartzProfile f0))
    {alpha : Fin d → ℕ} (halphaM : (∑ i, alpha i) ≤ M0)
    (hbudget : (∑ i, alpha i) + q ≤ Nat.floor P.m) :
    ∃ G : ℝ,
      Limit.HasMixedGevreyDecay (Limit.analyticMomentFamilyOfSchwartz f0 alpha) G
        (min P.lam1
          (lam P (R.H.horizon n).toEpsilonLimitSetup.T /
            (2 + (R.H.horizon n).toEpsilonLimitSetup.T) ^ P.s)) P.s ∧
      ∀ t ∈ Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T,
        Limit.HasMixedGevreyDecay
          (fun k eta => R.H.globalMomentRep alpha t k
            (eta + t • latticeToEuclidean k))
          (Limit.gevreyMomentSupConst d P q 0 (R.H.horizon n).toEpsilonLimitSetup.M)
          (min P.lam1
            (lam P (R.H.horizon n).toEpsilonLimitSetup.T /
              (2 + (R.H.horizon n).toEpsilonLimitSetup.T) ^ P.s)) P.s := by
  let D := (R.H.horizon n).toEpsilonLimitSetup
  obtain ⟨G, hG0, hG⟩ := Limit.exists_gevBound_analyticMomentFamilyOfSchwartz_one
    P hsstar f0 hlam0 hfin alpha halphaM
  have heq0 : Limit.HasMixedGevreyDecay
      (Limit.analyticMomentFamilyOfSchwartz f0 alpha) G P.lam1 P.sstar :=
    Limit.SourceConstruction.hasMixedGevreyDecay_of_gevBound
      (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0)))
      (lt_trans (by have := P.hs_lo; linarith) P.hs)
      (fun k => LandauDamping.Limit.continuous_analyticMomentFamilyOfSchwartz_freq f0 alpha k) hG
  let r := lam P D.T / (2 + D.T) ^ P.s
  have hr : 0 < r := div_pos (lam_pos P D.T)
    (Real.rpow_pos_of_pos (by have := D.hT0; linarith) _)
  have hcommon : 0 < min P.lam1 r := lt_min
    (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0))) hr
  have heq := LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.mono_radius_order heq0
    hcommon (min_le_left _ _) (by have := P.hs_lo; linarith) P.hs.le
  refine ⟨G, ?_, ?_⟩
  · simpa only [D, r] using heq
  · intro t ht
    have hlim0 :=
      LandauDamping.IndepMV.Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_shear_horizon
        D hq hbudget ht
    have hlim := LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.mono_radius_order hlim0
      hcommon (min_le_right _ _) (by have := P.hs_lo; linarith) le_rfl
    have hglobal : R.H.globalMomentRep alpha t = D.limitMomentRep alpha t :=
      R.H.globalMomentRep_eq_horizon alpha ht.1 n
    rw [hglobal]
    simpa only [D, r] using hlim

/-- On one construction horizon, the canonical full physical moment coefficient has a common
positive Gevrey envelope.  The equilibrium and limiting-profile radii are combined by taking
their minimum; the physical degree sign has norm one. -/
theorem Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W (Limit.analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W f0 EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : Limit.AnalyticProfileL2 M0 lam0 (Limit.schwartzProfile f0))
    {alpha : Fin d → ℕ} (halphaM : (∑ i, alpha i) ≤ M0)
    (hbudget : (∑ i, alpha i) + q ≤ Nat.floor P.m) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T,
      Limit.HasMixedGevreyDecay (R.fullPhysicalMomentCoeff t alpha) C
        (min P.lam1
          (lam P (R.H.horizon n).toEpsilonLimitSetup.T /
            (2 + (R.H.horizon n).toEpsilonLimitSetup.T) ^ P.s)) P.s := by
  let D := (R.H.horizon n).toEpsilonLimitSetup
  obtain ⟨G, hG0, hG⟩ := Limit.exists_gevBound_analyticMomentFamilyOfSchwartz_one
    P hsstar f0 hlam0 hfin alpha halphaM
  have heq0 : Limit.HasMixedGevreyDecay
      (Limit.analyticMomentFamilyOfSchwartz f0 alpha) G P.lam1 P.sstar :=
    Limit.SourceConstruction.hasMixedGevreyDecay_of_gevBound
      (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0)))
      (lt_trans (by have := P.hs_lo; linarith) P.hs)
      (fun k => LandauDamping.Limit.continuous_analyticMomentFamilyOfSchwartz_freq f0 alpha k) hG
  let r := lam P D.T / (2 + D.T) ^ P.s
  have hr : 0 < r := div_pos (lam_pos P D.T)
    (Real.rpow_pos_of_pos (by have := D.hT0; linarith) _)
  have hcommon : 0 < min P.lam1 r := lt_min
    (lt_trans (lam_pos P 0) (lam_lt_lam1 P (by norm_num : (0 : ℝ) ≤ 0))) hr
  have heq : Limit.HasMixedGevreyDecay
      (Limit.analyticMomentFamilyOfSchwartz f0 alpha) G (min P.lam1 r) P.s :=
    LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.mono_radius_order heq0
      hcommon (min_le_left _ _) (by have := P.hs_lo; linarith) P.hs.le
  refine ⟨G + Limit.gevreyMomentSupConst d P q 0 D.M, ?_⟩
  intro t ht
  have hlim0 :=
    LandauDamping.IndepMV.Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_shear_horizon
      D hq hbudget ht
  have hlim : Limit.HasMixedGevreyDecay
      (fun k eta => D.limitMomentRep alpha t k (eta + t • latticeToEuclidean k))
      (Limit.gevreyMomentSupConst d P q 0 D.M) (min P.lam1 r) P.s :=
    LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.mono_radius_order hlim0
      hcommon (min_le_right _ _) (by have := P.hs_lo; linarith) le_rfl
  have hsum := LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.add heq hlim
  have hglobal : R.H.globalMomentRep alpha t = D.limitMomentRep alpha t := by
    exact R.H.globalMomentRep_eq_horizon alpha ht.1 n
  dsimp only [D, r] at hsum ⊢
  have hsigned := LandauDamping.IndepMV.Limit.HasMixedGevreyDecay.const_mul_of_norm_one hsum
    ((-1 : ℂ) ^ (∑ i, alpha i)) (by simp)
  have hcoeff : R.fullPhysicalMomentCoeff t alpha = fun k eta =>
      ((-1 : ℂ) ^ (∑ i, alpha i)) *
        (Limit.analyticMomentFamilyOfSchwartz f0 alpha k eta +
          D.limitMomentRep alpha t k (eta + t • latticeToEuclidean k)) := by
    funext k eta
    rw [Limit.SourceConstruction.fullPhysicalMomentCoeff_apply, hglobal]
  rw [hcoeff]
  simpa only [Pi.add_apply] using hsigned

/-- The canonical full physical moment coefficient is pointwise continuous in time on each
construction horizon. -/
theorem Limit.SourceConstruction.continuousOn_fullPhysicalMomentCoeff_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W (Limit.analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W f0 EC KF epsStar u)
    (n : ℕ) {q : ℕ} (hq : d < 2 * q) {alpha : Fin d → ℕ}
    (hbudget : (∑ i, alpha i) + 1 + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => R.fullPhysicalMomentCoeff t alpha k eta)
      (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) := by
  let D := (R.H.horizon n).toEpsilonLimitSetup
  have hlim :=
    LandauDamping.IndepMV.Limit.EpsilonLimitSetup.continuousOn_limitMomentRep_shear
      D hq hbudget k eta
  have hbase : ContinuousOn (fun t : ℝ =>
      ((-1 : ℂ) ^ (∑ i, alpha i)) *
        (Limit.analyticMomentFamilyOfSchwartz f0 alpha k eta +
          D.limitMomentRep alpha t k (eta + t • latticeToEuclidean k)))
      (Icc (0 : ℝ) D.T) :=
    continuousOn_const.mul (continuousOn_const.add hlim)
  apply hbase.congr
  intro t ht
  change R.fullPhysicalMomentCoeff t alpha k eta = _
  rw [Limit.SourceConstruction.fullPhysicalMomentCoeff_apply,
    R.H.globalMomentRep_eq_horizon alpha ht.1 n]

/-- The canonical full physical moment coefficients converge in the weighted mixed `L²` norm
on each closed construction horizon. -/
theorem Limit.SourceConstruction.tendsto_fullPhysicalMomentCoeff_sub_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : Limit.EquilibriumClass P W C_W (Limit.analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : Limit.SourceConstruction P W f0 EC KF epsStar u)
    (n : ℕ) {q M0 : ℕ} (hq : d < 2 * q) (hsstar : P.sstar < 1)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : Limit.AnalyticProfileL2 M0 lam0 (Limit.schwartzProfile f0))
    {alpha : Fin d → ℕ} (halphaM : (∑ i, alpha i) ≤ M0)
    (hbudget : (∑ i, alpha i) + 1 + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) :
    Tendsto (fun tau => (ennMixedL2 (fun k eta =>
      ENNReal.ofReal (gevWeight
        (min P.lam1 (lam P (R.H.horizon n).toEpsilonLimitSetup.T /
          (2 + (R.H.horizon n).toEpsilonLimitSetup.T) ^ P.s) / 2) P.s k eta) *
        ‖(R.fullPhysicalMomentCoeff tau alpha -
          R.fullPhysicalMomentCoeff t alpha) k eta‖ₑ)).toReal)
      (nhdsWithin t (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T)) (nhds 0) := by
  let T := (R.H.horizon n).toEpsilonLimitSetup.T
  have hT : 0 ≤ T := (R.H.horizon n).toEpsilonLimitSetup.hT0
  let A : ℝ → MixedCoeffField d d := fun tau =>
    R.fullPhysicalMomentCoeff (Set.projIcc (0 : ℝ) T hT tau) alpha
  obtain ⟨C, hC⟩ :=
    LandauDamping.IndepMV.Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon
      R n hq hsstar hlam0 hfin halphaM
        (by omega : (∑ i, alpha i) + q ≤ Nat.floor P.m)
  have hAdec : ∀ tau, Limit.HasMixedGevreyDecay (A tau) C
      (min P.lam1 (lam P T / (2 + T) ^ P.s)) P.s := fun tau =>
    hC _ (Set.projIcc (0 : ℝ) T hT tau).property
  have hAcont : ∀ k eta, Continuous (fun tau => A tau k eta) := by
    intro k eta
    exact
      (LandauDamping.IndepMV.Limit.SourceConstruction.continuousOn_fullPhysicalMomentCoeff_horizon
        R n hq hbudget k eta).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      (fun tau => (Set.projIcc (0 : ℝ) T hT tau).property)
  have hlim := tendsto_ennMixedL2_gevWeight_sub_of_uniform_decay A t C
    (min P.lam1 (lam P T / (2 + T) ^ P.s)) P.s hAdec
    (fun k eta => (hAcont k eta).tendsto t)
  dsimp only [T] at hlim ⊢
  apply (hlim.mono_left (show
    nhdsWithin t (Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T) ≤ nhds t from
      inf_le_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with tau htau
  have hptau : (Set.projIcc (0 : ℝ) T hT tau : ℝ) = tau :=
    congrArg Subtype.val (Set.projIcc_of_mem hT htau)
  have hpt : (Set.projIcc (0 : ℝ) T hT t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem hT ht)
  simp only [A, hptau, hpt, Pi.sub_apply, T]

end
end LandauDamping.IndepMV
