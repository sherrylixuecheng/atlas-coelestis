import LandauDamping.Book.PublicAssembly.IndependentConstruction
import LandauDamping.Book.PublicAssembly.SourcePositiveConclusion
import LandauDamping.Physical.StationaryCompetitor
import LandauDamping.Book.Independent.SourceZero

/-!
# PL-16 · Nonlinear Landau damping at the printed moment floor

For a real small analytic Schwartz equilibrium and a small smooth real periodic zero-mass
Gevrey perturbation with finite moment synthesis, construct one global classical solution
on the torus. The interaction has zero Fourier mode, conjugate symmetry, and inverse-square
decay. The radii are positive and ordered and the Gevrey exponent lies strictly between
one third and one. The solution has the weighted Fourier field bound and the quantitative
scattering bound through moment order `m - 1`.

The moment floor and the orders of the physical class are those in Bedrossian's Theorem 2.2
(arXiv:2609.16801). The positive-size construction and estimates are adapted from the
vendored Apache-2.0 LandauDamping source. The higher spatial derivative order used to
identify the constructed density coefficients imposes no extra velocity-moment cost.
The zero-size branch is the exact stationary Schwartz equilibrium. Uniqueness is a separate
result. Catalogue id: PL-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open LandauDamping LandauDamping.Limit LandauDamping.IndepMV
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Filter
open scoped ComplexConjugate BigOperators Topology ContDiff

noncomputable section

/-- The constructed classical solution and quantitative damping and scattering estimates. -/
def LandauLowerMomentConclusion (d : ℕ) (W : (Fin d → ℤ) → ℂ) (s lam1 lam2 : ℝ)
    (m K L : ℕ) (C eps : ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ) (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ)
    (ginf : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ghat : ℝ → (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ginfhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ),
    (∀ T : ℝ, 0 < T → IndepMV.IsPhysicalCompetitor W T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F rhoHat Ehat) ∧
    (∀ x v, F 0 x v = f0 v + hin x v) ∧
    ContDiff ℝ ∞ (Function.uncurry ginf) ∧
    (∀ t : ℝ, 0 ≤ t → IsMomentSynthesisOn (m - 1) (ghat t)
      (transportProfile F f0 t)) ∧
    IsMomentSynthesisOn (m - 1) ginfhat ginf ∧
    (∀ t : ℝ, 0 ≤ t → ∀ alpha ∈ multiIdx d (m - 1),
      FiniteGevreyCoeff lam2 s (ghat t alpha)) ∧
    (∀ alpha ∈ multiIdx d (m - 1), FiniteGevreyCoeff lam2 s (ginfhat alpha)) ∧
    (∀ t : ℝ, 0 ≤ t → Summable (fun k : Fin d → ℤ =>
      ∑ j : Fin d, (gevWeight lam2 s k (t • freqVec k) * ‖Ehat t k j‖) ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t → fieldGevNormVec lam2 s t (Ehat t) ≤ C * eps) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∑ alpha ∈ multiIdx d (m - 1),
        gevMixedNorm lam2 s (fun k eta => ghat t alpha k eta - ginfhat alpha k eta)) ≤
      C * eps * Real.exp (-((lam1 - lam2) / 10) * timeBracket t ^ s)

variable {d : ℕ}

private theorem landau_competitor_lower_derivative_order
    {W : (Fin d → ℤ) → ℂ} {T : ℝ} {K Ksource L : ℕ} {n0 : ℂ}
    {F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rho : ℝ → (Fin d → ℤ) → ℂ} {E : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hK : K ≤ Ksource) (H : IndepMV.IsPhysicalCompetitor W T Ksource L n0 F rho E) :
    IndepMV.IsPhysicalCompetitor W T K L n0 F rho E := by
  obtain ⟨hperiodic, hsmooth, hreal, hclass, hrest⟩ := H
  refine ⟨hperiodic, hsmooth, hreal, ⟨?_, ?_⟩, hrest⟩
  · intro t ht
    obtain ⟨hs, hmoment⟩ := hclass.1 t ht
    exact ⟨hs.of_le (by exact_mod_cast Nat.cast_le.mpr hK),
      fun alpha ha j hj => hmoment alpha ha j (hj.trans hK)⟩
  · intro t ht
    apply squeeze_zero' (f := fun tau => physicalHkEllDistance K L (F tau) (F t))
    · exact Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    · apply Eventually.of_forall
      intro tau
      unfold physicalHkEllDistance
      apply Finset.sum_le_sum
      intro alpha _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.succ_le_succ hK)
      · exact fun _ _ _ => ENNReal.toReal_nonneg
    · exact hclass.2 t ht

private theorem landau_lower_moment_positive
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hs : P.s < 1) (hsstar : P.sstar < 1)
    {M0 : ℕ} {sourceLam0 deltaCap : ℝ} (hmFloor : Nat.floor P.m ≤ M0)
    (hsourceGap : P.lam1 < sourceLam0)
    (hprofile : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile (velocityDilate f0)))
    (hmomentCap : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ deltaCap)
    {K L : ℕ} (hL : d / 2 + 1 ≤ L)
    (hbudget : L + d / 2 + 2 ≤ Nat.floor P.m)
    (hf0real : ∀ v, conj (f0 v) = f0 v)
    (hCW : 0 < C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hzero : IndepMV.sourceTotalMass u = 0)
    (hKF : 0 ≤ KF) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (hradius : scatDecayRate P ≤ P.lamInf) :
    LandauLowerMomentConclusion d (-W) P.s P.lam1 P.lam2 (Nat.floor P.m) K L
      (sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap)
      eps0 f0 u := by
  classical
  have hq : d < 2 * (d / 2 + 1) := by omega
  have hqm : d / 2 + 1 ≤ Nat.floor P.m := by omega
  have hFloor : 3 * (d / 2) + 7 ≤ Nat.floor P.m := hm
  have hlam0 : 0 < sourceLam0 := (source_lam1_pos P).trans hsourceGap
  have hclassbudget : L + 1 + (d / 2 + 1) ≤ Nat.floor P.m := by omega
  have hLM : L ≤ M0 := by omega
  have hinit : ∀ x v, R.sourcePhysicalSolution 0 x v = f0 v + u x v := by
    intro x v
    rw [R.sourcePhysicalSolution_of_nonneg le_rfl]
    exact R.globalClassicalSolution_zero_velocityDilate_source D hs x v
  obtain ⟨finf, hmem, hfin, hdiff, hrate, hsmooth, hsynth⟩ :=
    R.weighted_scattering_rate_with_source_profile D hm hs heps0 hsize hsmall hW hCW hzero
      hradius hmFloor hsourceGap hprofile hmomentCap
  let bInf : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta => finf alpha (k, eta)
  have hidx : IndepMV.multiIdx d (Nat.floor P.m - 1) =
      multiIndexLeDeg d (Nat.floor P.m - 1) := by
    ext alpha
    simp only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg]
  have hfield (t : ℝ) : R.sourceFieldCoeff t =
      bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t := by
    funext k j
    rw [R.sourceFieldCoeff_eq_bareFieldCoeff, R.kernel]
  refine ⟨R.sourcePhysicalSolution, R.sourceDensityCoeff, R.sourceFieldCoeff,
    IndepMV.scatteringProfile bInf,
    (fun t => IndepMV.physicalMomentCoeff (R.H.scatCoeff (d / 2 + 1) t)),
    IndepMV.physicalMomentCoeff bInf, ?_, hinit, hsmooth, ?_, hsynth,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    let q := d / 2 + 1
    let Ksource := max K (2 * q + 1)
    have hKsource : 2 * q + 1 ≤ Ksource := le_max_right _ _
    have H := R.isPhysicalCompetitor_sourcePhysicalSolution D Ksource L q
      (by dsimp [q]; omega) hq hKsource (by omega) hq (by omega) hsstar
      hlam0 hprofile hLM hclassbudget hf0real hzero hT
    exact landau_competitor_lower_derivative_order (le_max_left _ _) H
  · intro t ht
    exact R.transportProfile_momentSynthesis hq hqm (Nat.sub_le _ _) ht
  · intro t ht alpha halpha
    exact IndepMV.finiteGevreyCoeff_physicalMomentCoeff alpha
      (R.H.finiteGevreyCoeff_scatCoeff hq t alpha)
  · intro alpha halpha
    apply IndepMV.finiteGevreyCoeff_physicalMomentCoeff alpha
    refine ⟨(hmem alpha).aestronglyMeasurable, ?_⟩
    rw [← IndepMV.weightedCoeffSq_eq_sourceEnergy
      (show AEStronglyMeasurable (mixedCoeffUncurry (bInf alpha)) (coeffMeasure d d)
        from (hmem alpha).aestronglyMeasurable)]
    exact hfin alpha (by rwa [← hidx])
  · intro t ht
    rw [hfield]
    have hh := R.weightedFieldSquare_summable_sourceBudget D hm hs heps0 hsize hsmall t ht
    have hfreq (k : LatticeVec d) : IndepMV.freqVec k = latticeToEuclidean k := rfl
    simpa only [IndepMV.gevWeight_eq_sobolevGevreyWeight, sobolevGevreyWeight,
      hfreq, Real.rpow_zero, one_mul] using hh
  · intro t ht
    rw [hfield]
    have hh := R.fieldGevNormVec_le_sourceBudget D hm hs hKF heps0 hsize hsmall t ht
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ heps0.le
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · intro t ht
    have hconvert : (∑ alpha ∈ IndepMV.multiIdx d (Nat.floor P.m - 1),
        IndepMV.gevMixedNorm P.lam2 P.s
          (fun k eta => IndepMV.physicalMomentCoeff
            (R.H.scatCoeff (d / 2 + 1) t) alpha k eta -
              IndepMV.physicalMomentCoeff bInf alpha k eta)) =
        ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
          gevL2Norm P.lam2 P.s
            (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t alpha) - finf alpha) := by
      rw [hidx]
      apply Finset.sum_congr rfl
      intro alpha halpha
      exact IndepMV.gevMixedNorm_physicalMomentCoeff_sub alpha
        ((R.H.scatCoeff_aestronglyMeasurable hq t alpha).sub (hmem alpha).aestronglyMeasurable)
        (hdiff t ht alpha halpha)
    rw [hconvert]
    have hbr : IndepMV.timeBracket t = jbr t := by
      simp [IndepMV.timeBracket, jbr, Real.norm_eq_abs, sq_abs]
    rw [hbr]
    apply (hrate t ht).trans
    rw [show (P.lam1 - P.lam2) / 10 = scatRate P from rfl]
    have hc : SourceConstruction.sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
        sourceConstructionCost d P ≤
        sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc
      _ = (SourceConstruction.sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
          sourceConstructionCost d P) * eps0 * Real.exp (-(scatRate P * jbr t ^ P.s)) := by ring
      _ ≤ sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
          eps0 * Real.exp (-(scatRate P * jbr t ^ P.s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc heps0.le)
        (Real.exp_pos _).le
      _ = _ := by rw [neg_mul]

private theorem landau_lower_moment_zero
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (hu : ∀ x v, u x v = 0) (hsstar : P.sstar < 1)
    {M0 q K L : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hq : d < 2 * q) (hLM : L ≤ M0) (hbudget : L + q ≤ Nat.floor P.m)
    (hf0real : ∀ v, conj (f0 v) = f0 v) (C : ℝ) :
    LandauLowerMomentConclusion d (-W) P.s P.lam1 P.lam2 (Nat.floor P.m) K L C 0 f0 u := by
  have hmem := IndepMV.Limit.SourceConstruction.memPhysicalHkEll_stationarySchwartz
    R K L hq hsstar hlam0 hfin hLM hbudget
  refine ⟨(fun _ _ v => f0 v), IndepMV.stationaryDensityCoeff f0,
    (fun _ _ _ => 0), (fun _ _ => 0), (fun _ _ _ _ => 0), (fun _ _ _ => 0),
    fun T _ => IndepMV.isPhysicalCompetitor_stationary f0 hf0real hmem (-W) T,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v
    rw [hu, add_zero]
  · exact contDiff_const
  · intro t ht alpha halpha x v
    simp [IndepMV.transportProfile]
  · intro alpha halpha x v
    simp
  · intro t ht alpha halpha
    exact ⟨aestronglyMeasurable_const, by simp⟩
  · intro alpha halpha
    exact ⟨aestronglyMeasurable_const, by simp⟩
  · intro t ht
    simp
  · intro t ht
    simp [IndepMV.fieldGevNormVec]
  · intro t ht
    simp [IndepMV.gevMixedNorm]

/-- The solution and estimates of the printed nonlinear damping theorem at the printed
moment and Sobolev orders. -/
theorem landau_lower_moment_exists
    (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hCW : 0 < C_W) (hsLower : 1 / 3 < s) (hsUpper : s < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hm : 3 * (d / 2) + 7 ≤ m) (hmM0 : m ≤ M0) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ B : ℝ, 0 ≤ B → B ≤ delta0 →
        ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
          ∀ K L : ℕ, d / 2 + 2 ≤ K → d / 2 + 1 ≤ L → L + d / 2 + 2 ≤ m →
          ∀ W : (Fin d → ℤ) → ℂ,
            W 0 = 0 → (∀ k, W (-k) = star (W k)) →
            (∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * IndepMV.freqNorm k ^ (-2 : ℝ)) →
            ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
              (f0hat : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
              (∀ v, star (f0 v) = f0 v) →
              IndepMV.IsVelMomentSynthesisOn M0 f0hat f0 →
              (∀ alpha ∈ IndepMV.multiIdx d M0, IndepMV.FiniteAnalyticCoeff lam0 (f0hat alpha)) →
              (∑ alpha ∈ IndepMV.multiIdx d M0, IndepMV.analyticVelNorm lam0 (f0hat alpha)) ≤ B →
              ∀ (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (hinhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (D : IndepMV.SourceDatum m lam1 s hin hinhat),
                IndepMV.sourceDatumSize D ≤ epsStar → IndepMV.HasZeroTotalMass hin →
                LandauLowerMomentConclusion d W s lam1 lam2 m K L C
                  (IndepMV.sourceDatumSize D) f0 hin := by
  have hmCompletion : completionMomentOrder d ≤ m := hm
  have hM0nat : d + 3 ≤ M0 := by omega
  have hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ) := by
    have hn : (d : ℝ) + 3 ≤ M0 := by exact_mod_cast hM0nat
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  let P := publicLDParameters d s lam1 lam2 m hd hsLower hsUpper hlam2 hlam21
    (oldMomentBound_of_completion hmCompletion)
  have hfloor : Nat.floor P.m = m := by
    simp only [P, publicLDParameters_m, Nat.floor_natCast]
  have hsstar : P.sstar < 1 := by
    change publicSstar s < 1
    unfold publicSstar
    linarith
  have hradius : scatDecayRate P ≤ P.lamInf :=
    publicLDParameters_scatDecayRate_le_lamInf
  refine ⟨bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W,
    bridgeDelta0_pos d (publicQ M0) (publicQ_spec hM0)
      (publicLamEq_pos (hlam2.trans hlam21) hlam10) C_W, ?_⟩
  intro B hB hBsmall
  obtain ⟨KF, threshold, hKF, hthreshold, hconstruct⟩ :=
    exists_sourceConstruction_independent hd hsLower hsUpper hlam2 hlam21 hlam10
      hM0 hmCompletion hmM0 hCW hB hBsmall
  let C := sourceConclusionConst d P KF C_W
    (bridgeC_f0 d (publicQ M0) (publicLamEq lam0 lam1) B)
    (publicLamEq lam0 lam1) threshold lam0 B
  have hcost := sourceConstructionCost_pos d P
  refine ⟨threshold / sourceConstructionCost d P, C, div_pos hthreshold hcost,
    sourceConclusionConst_pos P _ _ _ _ _ _ _, ?_⟩
  intro K L _ hL hbudget W _ hWconj hW f0 f0hat hf0real hsynth hfinite hsum
    u a D hsize hzero
  obtain ⟨hfin, hmom, ⟨R⟩⟩ :=
    hconstruct W hW hWconj f0 f0hat hf0real hsynth hfinite hsum u a D hsize
  have D' : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a := by
    simpa only [hfloor, P, publicLDParameters_lam1, publicLDParameters_s] using D
  have hsizeEq : IndepMV.sourceDatumSize D' = IndepMV.sourceDatumSize D := by
    simp only [IndepMV.sourceDatumSize, hfloor, P, publicLDParameters_lam1,
      publicLDParameters_s]
  have hnegW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(-W) k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)) := by
    intro k hk
    simpa only [Pi.neg_apply, norm_neg, IndepMV.freqNorm_eq_latticeNorm] using hW k hk
  have hsmall : sourceConstructionCost d P * IndepMV.sourceDatumSize D' ≤ threshold := by
    rw [hsizeEq, mul_comm]
    exact (le_div_iff₀ hcost).mp hsize
  by_cases hz : IndepMV.sourceDatumSize D' = 0
  · have hu := D'.eq_zero_of_sourceDatumSize_eq_zero hz
    have hc := landau_lower_moment_zero R (K := K) (L := L) (q := d / 2 + 1)
      hu hsstar ((hlam2.trans hlam21).trans hlam10) hfin (by omega) (by omega)
      (by rw [hfloor]; omega) hf0real C
    have hzD : IndepMV.sourceDatumSize D = 0 := hsizeEq.symm.trans hz
    simpa only [neg_neg, hfloor, P, publicLDParameters_s, publicLDParameters_lam1,
      publicLDParameters_lam2, hzD] using hc
  · have hpos : 0 < IndepMV.sourceDatumSize D' :=
      lt_of_le_of_ne (IndepMV.sourceDatumSize_nonneg D') (Ne.symm hz)
    have hc := landau_lower_moment_positive R D' (by rwa [hfloor]) hsUpper hsstar
      (by rwa [hfloor]) hlam10 hfin hmom (K := K) hL (by rwa [hfloor])
      hf0real hCW hnegW hzero hKF hpos le_rfl hsmall hradius
    change LandauLowerMomentConclusion d (-(-W)) P.s P.lam1 P.lam2 (Nat.floor P.m) K L
      C (IndepMV.sourceDatumSize D') f0 u at hc
    rw [hsizeEq] at hc
    simpa only [neg_neg, hfloor, P, publicLDParameters_s, publicLDParameters_lam1,
      publicLDParameters_lam2] using hc

end
end Coelestis.Plasma
