import LandauDamping.Book.PublicAssembly.SourceConstruction
import LandauDamping.Book.PublicAssembly.Global
import LandauDamping.Physical.EquilibriumDilation

/-! # Public finite-source construction wrapper -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox
open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-- The public parameters and the equilibrium built from the literal dilated Schwartz profile
admit one source construction for every sufficiently small finite source datum. The threshold is
chosen before the datum, and no internal datum-class or residual hypothesis is exposed.

label: `thm:MV`. Faithfulness: construction clause only; the independent finite synthesis and
complex Hermitian conventions remain explicit. The approved moment floor and `m ≤ M0` are used.
The other source clauses belong to the subsequent assembly packets. -/
theorem exists_sourceConstruction_public
    {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ))
    (hmCompletion : completionMomentOrder d ≤ m) (hmM0 : m ≤ M0)
    {C_W delta0 : ℝ} (hCW : 0 < C_W)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hmom : physicalMomentSum M0 lam0
      (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) =
      analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) :
    let P := publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion)
    let EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi
      hlam2pos hlam21 hlam10 hM0 (oldMomentBound_of_completion hmCompletion) W C_W delta0
      (velocityDilate f0) hfin hmom hdelta0
    ∃ KF epsStar, 0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
        (a : (Fin d → ℕ) → MixedCoeffField d d)
        (D : IndepMV.SourceDatum m lam1 s u a),
        IndepMV.sourceDatumSize D ≤ epsStar / sourceConstructionCost d P →
        Nonempty (SourceConstruction P W (velocityDilate f0) EC KF epsStar u) := by
  dsimp only
  have htrace : d / 2 + 2 ≤ m := by
    have hbudget := completionMomentBudget hmCompletion
    omega
  have hmfloor : Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
        (oldMomentBound_of_completion hmCompletion)).m ≤ M0 := by
    simpa only [publicLDParameters_m, Nat.floor_natCast] using hmM0
  have hsstar : (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion)).sstar < 1 := by
    rw [publicLDParameters_sstar]
    unfold publicSstar
    linarith
  simpa only [publicLDParameters_m, Nat.floor_natCast, publicLDParameters_lam1,
    publicLDParameters_s] using (exists_sourceConstruction
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion))
    (by simpa only [publicLDParameters_m, Nat.floor_natCast] using htrace)
    publicLDParameters_a_lt_s publicLDParameters_a_lt_threshold hs_hi
    hsstar publicLDParameters_s3Admissible hCW W hW hWconj
    (velocityDilate f0) hmfloor hlam10 hfin
    (publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21
      hlam10 hM0 (oldMomentBound_of_completion hmCompletion) W C_W delta0
      (velocityDilate f0) hfin hmom hdelta0)
    hf0conj)

/-- The source construction with its quantitative witnesses chosen from an analytic cap before
the potential and equilibrium. This is the binder order consumed by the independent statement. -/
theorem exists_sourceConstruction_public_uniform
    {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ))
    (hmCompletion : completionMomentOrder d ≤ m) (hmM0 : m ≤ M0)
    {C_W deltaCap : ℝ} (hCW : 0 < C_W) (hcap : 0 ≤ deltaCap)
    (hcapSmall : deltaCap ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W) :
    let P := publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion)
    ∃ KF epsStar, 0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (W : LatticeVec d → ℂ),
        (∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ))) →
        (∀ k : LatticeVec d, W (-k) = conj (W k)) →
        ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ),
          (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0))) →
          (hmom : physicalMomentSum M0 lam0
              (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ deltaCap) →
          (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) =
            analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) →
          let EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi
            hlam2pos hlam21 hlam10 hM0 (oldMomentBound_of_completion hmCompletion)
            W C_W deltaCap (velocityDilate f0) hfin hmom hcapSmall
          ∀ (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
            (a : (Fin d → ℕ) → MixedCoeffField d d)
            (D : IndepMV.SourceDatum m lam1 s u a),
            IndepMV.sourceDatumSize D ≤ epsStar / sourceConstructionCost d P →
            Nonempty (SourceConstruction P W (velocityDilate f0) EC KF epsStar u) := by
  dsimp only
  let P := publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
    (oldMomentBound_of_completion hmCompletion)
  let q := publicQ M0
  let leq := publicLamEq lam0 lam1
  let Cf := bridgeC_f0 d q leq deltaCap
  let G0 := bridgeG0 d q leq P.lam1 deltaCap
  let theta := bgThetaZeroAbsorbConst P lam0 * deltaCap
  have hq : d < 2 * q := by dsimp only [q]; exact publicQ_spec hM0
  have hleq : 0 < leq := publicLamEq_pos (hlam2pos.trans hlam21) hlam10
  have hCf : 0 ≤ Cf := bridgeC_f0_nonneg d q hq hcap
  have hG0 : 0 ≤ G0 := by
    dsimp only [G0]
    unfold bridgeG0
    have hgrad := bridgeCgrad_nonneg d q hq (lam0 := leq) hcap
    have hgap : 0 < leq - P.lam1 := by
      dsimp only [leq, P]
      rw [publicLDParameters_lam1]
      exact sub_pos.mpr (lt_publicLamEq hlam10)
    positivity
  have hstar : C_W * Cf < Real.exp 1 * leq ^ 2 / 4 := by
    exact bridge_hstar d q hq hleq hcap hcapSmall
  have hgamma : 0 < Volterra.Resolvent.gammaRes C_W Cf leq :=
    Volterra.Resolvent.gammaRes_pos hleq hstar
  have hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W Cf leq :=
    Volterra.Resolvent.kappa0_nonneg hCW.le hCf hleq
  have htheta : 0 ≤ theta := by
    exact mul_nonneg (bgThetaZeroAbsorbConst_nonneg P (by
      dsimp only [P]; rw [publicLDParameters_lam1]; exact hlam10.le)) hcap
  have htrace : d / 2 + 2 ≤ m := by have := completionMomentBudget hmCompletion; omega
  have htwom : d < 2 * m := by omega
  have has : P.a < P.s := publicLDParameters_a_lt_s
  have hathr : P.a < (3 * P.s - 1) / 2 := publicLDParameters_a_lt_threshold
  let epsStar := boundedBackgroundThreshold P C_W Cf leq 1 theta
    (by dsimp only [P]; simpa only [publicLDParameters_m, Nat.floor_natCast] using htwom)
    has hathr hgamma hCR hCW
  have heps : 0 < epsStar := boundedBackgroundThreshold_pos P C_W Cf leq 1 theta
    (by dsimp only [P]; simpa only [publicLDParameters_m, Nat.floor_natCast] using htwom)
    has hathr hgamma hCR hCW htheta
  let KF := boundedBackgroundPinnedFieldDefault P C_W Cf leq G0 1 theta
    (by dsimp only [P]; simpa only [publicLDParameters_m, Nat.floor_natCast] using htwom)
    has hathr hgamma hCR hCW hG0 htheta
  have hKF : 0 ≤ KF := by
    unfold KF boundedBackgroundPinnedFieldDefault boundedBackgroundPinnedField
    exact boundedBackgroundFieldConst_nonneg P _ _ P.hd _ has hathr hgamma hCW hCW.le
      hG0 (boundedBackgroundRhoCap_nonneg d P C_W Cf leq)
      (boundedBackgroundEnergyCap_nonneg d P C_W Cf leq 1 theta _ has hathr
        hgamma hCR hCW htheta)
  refine ⟨KF, epsStar, hKF, heps, ?_⟩
  intro W hW hWconj f0 hfin hmom hf0conj
  let EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi
    hlam2pos hlam21 hlam10 hM0 (oldMomentBound_of_completion hmCompletion)
    W C_W deltaCap (velocityDilate f0) hfin hmom hcapSmall
  have hmFloor : Nat.floor P.m ≤ M0 := by
    dsimp only [P]
    simpa only [publicLDParameters_m, Nat.floor_natCast] using hmM0
  have hsstar : P.sstar < 1 := by
    dsimp only [P]
    rw [publicLDParameters_sstar]
    unfold publicSstar
    linarith
  obtain ⟨KF', epsStar', hKFeq, hStarEq, hKF', hStar', hmain⟩ :=
    exists_sourceConstruction_pinned P
      (by dsimp only [P]; simpa only [publicLDParameters_m, Nat.floor_natCast] using htrace)
      publicLDParameters_a_lt_s publicLDParameters_a_lt_threshold hs_hi hsstar
      publicLDParameters_s3Admissible hCW W hW hWconj (velocityDilate f0) hmFloor hlam10
      hfin deltaCap hmom EC hf0conj
  have hKFeq' : KF' = KF := hKFeq
  have hStarEq' : epsStar' = epsStar := hStarEq
  rw [hKFeq', hStarEq'] at hmain
  simpa only [P, publicLDParameters_m, Nat.floor_natCast, publicLDParameters_lam1,
    publicLDParameters_s] using hmain

end

end LandauDamping.Limit
