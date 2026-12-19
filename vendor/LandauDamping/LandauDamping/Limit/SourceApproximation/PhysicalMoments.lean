import LandauDamping.Book.PublicAssembly.SourceConstruction
import LandauDamping.Physical.ReconstructionMoments
import LandauDamping.Limit.Existence.Gevrey.WeightedAbstract
import LandauDamping.Limit.SourceApproximation.SynthesisConvergence
import LandauDamping.Limit.SourceApproximation.InitialIdentification
import LandauDamping.Limit.EpsilonLimit.GlobalScatCoeff

/-!
# Physical moments of the regularized source construction

The compact-horizon exports of `SourceConstruction` already contain exactly the finite velocity
regularity needed by Fourier differentiation.  This module packages those exports and applies the
finite reconstruction identity at every retained multi-index.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped BigOperators ContDiff

noncomputable section

variable {d : ℕ} {P : LDParameters d} {C_W : ℝ}
variable {W : LatticeVec d → ℂ}
variable {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
variable {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
variable {KF epsStar : ℝ}
variable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Each retained regularized raw moment is jointly integrable when the stored Sobolev order is
above the dimension. -/
theorem EpsilonLimitSetup.integrable_regMoment (D : EpsilonLimitSetup P)
    (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) (eps : ℝ) (heps : 0 < eps) :
    Integrable (mixedCoeffUncurry ((D.S eps).a t alpha)) (coeffMeasure d d) := by
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  let U : CoeffL2 d d := regXlowPoint P D.S D.C t t.property eps idx
  have hU : (U : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
      mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha)) :=
    coeFn_regXlowPoint_apply D.S D.C t.property heps idx
  have hm : AEStronglyMeasurable
      (mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha)))
      (coeffMeasure d d) := (Lp.aestronglyMeasurable U).congr hU
  have hmem : MemLp
      (mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha))) 2
      (coeffMeasure d d) := (Lp.memLp U).congr_norm hm (hU.mono fun _ hp => congrArg norm hp)
  exact integrable_of_sobolevMulCoeff_memLp D.q0 (D.C 1 one_pos).hq0.1 _ hmem

/-- Each retained canonical raw limit moment is jointly integrable. -/
theorem EpsilonLimitSetup.integrable_limitMoment (D : EpsilonLimitSetup P)
    (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Integrable (mixedCoeffUncurry (D.limitMoment t alpha)) (coeffMeasure d d) := by
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  let V : CoeffL2 d d := (D.limitCurve t) idx
  have hV : (V : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
      mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t alpha)) :=
    Filter.Eventually.of_forall fun p => by
      rw [D.limitMoment_of_mem t halpha]
      exact (congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0 (D.limitCurve t) idx) p).symm
  have hm : AEStronglyMeasurable
      (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t alpha)))
      (coeffMeasure d d) := (Lp.aestronglyMeasurable V).congr hV
  have hmem : MemLp (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t alpha))) 2
      (coeffMeasure d d) := (Lp.memLp V).congr_norm hm (hV.mono fun _ hp => congrArg norm hp)
  exact integrable_of_sobolevMulCoeff_memLp D.q0 (D.C 1 one_pos).hq0.1 _ hmem

/-- Reconstruction of every retained regularized moment converges to reconstruction of its raw
canonical representative. -/
theorem EpsilonLimitSetup.regMoment_profileReconstruction_tendsto
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun n : ℕ =>
      profileReconstruction ((D.S (positiveScaleSeq n)).a t alpha) x v)
      Filter.atTop (nhds (profileReconstruction (D.limitMoment t alpha) x v)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply (D.regMoment_profileReconstruction_sub_tendsto_zero t halpha x v).congr'
  exact Filter.Eventually.of_forall fun n =>
    profileReconstruction_sub_of_integrable _ _
      (D.integrable_regMoment t halpha _ (positiveScaleSeq_pos n))
      (D.integrable_limitMoment t halpha) x v

namespace SourceConstruction

/-- A pointwise Gevrey envelope with continuous fibres supplies the decay predicate used by
physical reconstruction. -/
theorem hasMixedGevreyDecay_of_gevBound {a : MixedCoeffField d d} {lam s G : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hcont : ∀ k, Continuous (a k))
    (hgev : GevBound lam s G a) : HasMixedGevreyDecay a G lam s where
  lam_pos := hlam
  s_pos := hs
  fiber_cont := hcont
  norm_le := hgev.norm_le_exp_neg

/-- Every positive regularization scale has finite-order `S3RegX` fibres at each nonnegative
time, through every order retained by the construction. -/
theorem s3RegX_regularized
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {eps : ℝ} (heps : eps ∈ Set.Ioc (0 : ℝ) R.epsMax)
    {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    S3RegX q (fun z : X d => (R.S eps).a t 0 k (xToEuclidean z)) := by
  let E := R.exports eps heps
  obtain ⟨lwin, Gwin, hlwin, hgev⟩ := E.hgev t
  have htmem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hmom : ∀ beta : Fin d → ℕ,
      momentOf (fun _ : ℝ => (R.S eps).a t 0) 0 beta = (R.S eps).a t beta :=
    fun beta => momentOf_const_of_isVelocityMomentFamily (E.hvel t) 0 beta
  have habs := S3RegX_gevrey_of_gevBound_abstract
    (r := 0) (mu := 0) (lamBig := lwin) (p := P.s) (Ghat := Gwin)
    (C := fun _ : ℝ => (R.S eps).a t 0) (t := 0) (q := q)
    (by positivity) (s_pos P) (s_le_one P) (by positivity) ((lam_pos P 0).trans hlwin)
    k (E.hareg t k) (fun alpha halpha => by
      rw [hmom alpha]
      exact (hgev t htmem alpha (by
        rw [mem_multiIndexLeDeg] at halpha ⊢
        omega)).1)
  simpa [hmom] using habs

/-- The reconstructed regularized profile has the expected physical velocity moments at every
retained multi-index.  The sign is contained in `IndepMV.physicalMomentCoeff`. -/
theorem profileReconstruction_moment_regularized
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {eps : ℝ} (heps : eps ∈ Set.Ioc (0 : ℝ) R.epsMax)
    {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : q ≤ Nat.floor P.m)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d q)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction ((R.S eps).a t 0) x v =
      profileReconstruction (IndepMV.physicalMomentCoeff ((R.S eps).a t) alpha) x v := by
  let E := R.exports eps heps
  obtain ⟨lwin, Gwin, hlwin, hgev⟩ := E.hgev t
  have htmem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hαtop : alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg] at halpha ⊢
    omega
  have hcont : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k,
      Continuous ((R.S eps).a t beta k) := by
    intro beta hbeta k
    have hc := (contDiff_moment_fibre_of_le (N := Nat.floor P.m) (n := 0)
      (isVelocityMomentFamilyOn_of_full _ (E.hvel t))
      (fun m => (E.hareg t m).of_le (WithTop.coe_le_coe.mpr le_top)) hbeta (by
        rw [mem_multiIndexLeDeg] at hbeta
        omega) k).continuous.comp (euclideanToXL d).continuous
    have hround : ((fun ζ : X d => (R.S eps).a t beta k (xToEuclidean ζ)) ∘ euclideanToXL d) =
        (R.S eps).a t beta k := by
      funext eta
      change (R.S eps).a t beta k (xToEuclidean (euclideanToX eta)) =
        (R.S eps).a t beta k eta
      rw [xToEuclidean_euclideanToX]
    rwa [hround] at hc
  apply profileReconstruction_moment_of_S3RegX
    (isVelocityMomentFamilyOn_of_full _ (E.hvel t))
    (fun k => R.s3RegX_regularized heps ht hq k)
    (hasMixedGevreyDecay_of_gevBound ((lam_pos P 0).trans hlwin)
      (s_pos P) (hcont 0 (by rw [mem_multiIndexLeDeg]; simp))
      (hgev t htmem 0 (by rw [mem_multiIndexLeDeg]; simp)).1)
    halpha
    (hasMixedGevreyDecay_of_gevBound ((lam_pos P 0).trans hlwin)
      (s_pos P) (hcont alpha hαtop) (hgev t htmem alpha hαtop).1) x v

/-- The canonical raw coefficient representatives on every construction horizon retain the full
physical velocity-moment identity. -/
theorem profileReconstruction_moment_limit
    (R : SourceConstruction P W f0 EC KF epsStar u) (n : ℕ)
    (t : Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction
        ((R.H.horizon n).toEpsilonLimitSetup.limitMoment t 0) x v =
      profileReconstruction (IndepMV.physicalMomentCoeff
        (fun beta => (R.H.horizon n).toEpsilonLimitSetup.limitMoment t beta) alpha) x v := by
  let D := (R.H.horizon n).toEpsilonLimitSetup
  let sgn : ℂ := (-1 : ℂ) ^ (∑ i, alpha i)
  have hzero : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]
    simp
  have hleft := (D.regMoment_profileReconstruction_tendsto t hzero x v).const_mul
    (velMonomial alpha v)
  have hright0 := (D.regMoment_profileReconstruction_tendsto t halpha x v).const_mul sgn
  have hright : Filter.Tendsto (fun j : ℕ => profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => (D.S (positiveScaleSeq j)).a t beta) alpha)
        x v) Filter.atTop
      (nhds (profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => D.limitMoment t beta) alpha) x v)) := by
    have hlim : profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => D.limitMoment t beta) alpha) x v =
        sgn * profileReconstruction (D.limitMoment t alpha) x v := by
      exact profileReconstruction_const_mul sgn (D.limitMoment t alpha) x v
    rw [hlim]
    apply hright0.congr'
    exact Filter.Eventually.of_forall fun j =>
      (profileReconstruction_const_mul sgn
        ((D.S (positiveScaleSeq j)).a t alpha) x v).symm
  have heps : ∀ᶠ j : ℕ in Filter.atTop,
      positiveScaleSeq j ∈ Set.Ioc (0 : ℝ) R.epsMax :=
    positiveScaleSeq_tendsto.eventually (Ioc_mem_nhdsGT R.epsMax_pos)
  have heq : ∀ᶠ j : ℕ in Filter.atTop,
      velMonomial alpha v * profileReconstruction ((D.S (positiveScaleSeq j)).a t 0) x v =
        profileReconstruction
          (IndepMV.physicalMomentCoeff (fun beta => (D.S (positiveScaleSeq j)).a t beta) alpha)
          x v := by
    filter_upwards [heps] with j hj
    have hfin := R.profileReconstruction_moment_regularized hj t.property.1
      (q := Nat.floor P.m) le_rfl halpha x v
    have hfam : (fun beta => (D.S (positiveScaleSeq j)).a t beta) =
        (R.S (positiveScaleSeq j)).a t := by
      funext beta
      exact R.family n (positiveScaleSeq j) hj t beta
    rw [hfam, R.family n (positiveScaleSeq j) hj t 0]
    exact hfin
  exact tendsto_nhds_unique hleft
    (Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) hright)

/-- The construction's global `L²`-selected moment family has the physical reconstruction
identity at every nonnegative time and every retained index. -/
theorem profileReconstruction_moment_global
    (R : SourceConstruction P W f0 EC KF epsStar u) {t : ℝ} (ht : 0 ≤ t)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction (R.H.globalMoment t 0) x v =
      profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMoment t beta) alpha) x v := by
  let n := Nat.ceil t + 1
  have htn := R.H.mem_Icc_horizonCeil ht
  have hfam : (fun beta => R.H.globalMoment t beta) = fun beta =>
      (R.H.horizon n).toEpsilonLimitSetup.limitMoment ⟨t, htn⟩ beta := by
    funext beta
    rw [R.H.globalMoment_eq_horizon ht n htn beta,
      (R.H.horizon n).toEpsilonLimitSetup.limitMomentReal_of_mem htn beta]
  rw [congrFun hfam 0, hfam]
  exact R.profileReconstruction_moment_limit n ⟨t, htn⟩ halpha x v

/-- Any scattering representative chosen from the global moment equivalence class has the same
physical moment reconstruction. -/
theorem profileReconstruction_moment_scatCoeff
    (R : SourceConstruction P W f0 EC KF epsStar u) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction (R.H.scatCoeff q t 0) x v =
      profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.scatCoeff q t beta) alpha) x v := by
  have hae0 := R.H.scatCoeff_ae_eq_globalMoment hq ht 0
  have haea := R.H.scatCoeff_ae_eq_globalMoment hq ht alpha
  have hrec0 := profileReconstruction_congr_ae_coeff hae0 x v
  have hreca : profileReconstruction
      (IndepMV.physicalMomentCoeff (fun beta => R.H.scatCoeff q t beta) alpha) x v =
      profileReconstruction
        (IndepMV.physicalMomentCoeff (fun beta => R.H.globalMoment t beta) alpha) x v := by
    apply profileReconstruction_congr_ae_coeff
    filter_upwards [haea] with p hp
    change R.H.scatCoeff q t alpha p.1 p.2 = R.H.globalMoment t alpha p.1 p.2 at hp
    change (-1 : ℂ) ^ (∑ i, alpha i) * R.H.scatCoeff q t alpha p.1 p.2 =
      (-1 : ℂ) ^ (∑ i, alpha i) * R.H.globalMoment t alpha p.1 p.2
    rw [hp]
  rw [hrec0, hreca]
  exact R.profileReconstruction_moment_global ht halpha x v

end SourceConstruction

end

end LandauDamping.Limit
