import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.CompactTranslate

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace ForwardConeOSReconstructedWightman
variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanTranslateOp_add
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a b : Fin 4 → ℝ) :
    P.wightmanTranslateOp (a + b) =
      (P.wightmanTranslateOp a).comp (P.wightmanTranslateOp b) :=
  wightmanTranslate_add P.toWightmanPositiveData
    P.wightmanTranslationInvariant a b

theorem inner_wightmanTranslateOp
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a : Fin 4 → ℝ)
    (x y : P.WightmanHilbertSpace) :
    ⟪P.wightmanTranslateOp a x, P.wightmanTranslateOp a y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_wightmanTranslate P.toWightmanPositiveData
    P.wightmanTranslationInvariant a x y

end ForwardConeOSReconstructedWightman

namespace ForwardConeSpectralFamily

omit [Fintype ι] [DecidableEq ι] in
theorem wightmanTranslationInvariant (F : ForwardConeSpectralFamily ι) :
    WightmanTranslationInvariant F.toWightmanFamily :=
  wightmanTranslationInvariant_of_tubeTranslationInvariant
    F.toTubeExtension F.tubeTranslationInvariant

noncomputable def wightmanTranslateOp (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (hpos : Positivity S F.toWightmanFamily) (a : Fin 4 → ℝ) :
    WightmanHilbert (F.toWightmanPositiveData S hpos) →L[ℂ]
      WightmanHilbert (F.toWightmanPositiveData S hpos) :=
  wightmanTranslate (F.toWightmanPositiveData S hpos)
    F.wightmanTranslationInvariant a

end ForwardConeSpectralFamily

theorem phase2_wightman_symmetry_bridge_master
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    (wightmanTranslate WData htrans 0 =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData)) ∧
    (∀ a b : Fin 4 → ℝ,
      wightmanTranslate WData htrans (a + b) =
        (wightmanTranslate WData htrans a).comp
          (wightmanTranslate WData htrans b)) ∧
    (∀ a : Fin 4 → ℝ,
      wightmanTranslate WData htrans a (wightmanVacuum WData) =
        wightmanVacuum WData) ∧
    (∀ (a : Fin 4 → ℝ) (x y : WightmanHilbert WData),
      ⟪wightmanTranslate WData htrans a x,
        wightmanTranslate WData htrans a y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ a : Fin 4 → ℝ,
      wightmanTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) a
        (fourMomentumWightmanOneParticle q) =
      Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) •
        fourMomentumWightmanOneParticle q) ∧
    (∀ (b : Fin 3 → ℝ) (Φ : OSHilbert (fourMomentumOSData q)),
      fourMomentumOSWightmanLinearIsometryEquiv q
        (osSpatialTranslate (fourMomentumOSData q)
          (fourMomentumOSTranslationInvariant q) b Φ) =
      wightmanSpatialTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) b
        (fourMomentumOSWightmanLinearIsometryEquiv q Φ)) ∧
    (∀ (t : ℝ) (Φ : OSHilbert (fourMomentumOSData q)),
      fourMomentumOSWightmanLinearIsometryEquiv q
        ((fourMomentumOSHolomorphicSemigroup hq0).realTimeUnitary (-t) Φ) =
      wightmanTimeTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) t
        (fourMomentumOSWightmanLinearIsometryEquiv q Φ)) :=
  ⟨wightmanTranslate_zero WData htrans,
   wightmanTranslate_add WData htrans,
   wightmanTranslate_vacuum WData htrans,
   inner_wightmanTranslate WData htrans,
   wightmanTranslate_fourMomentumWightmanOneParticle q,
   fourMomentumOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
     q (fourMomentumOSTranslationInvariant q),
   fourMomentumOSWightmanLinearIsometryEquiv_intertwines_realTimeUnitary hq0⟩

@[simp]
lemma inner_wightmanVacuumPre_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    ⟪wightmanVacuumPre WData, wightmanBasisPre WData A⟫_ℂ =
      wightmanKernel S WData.W (wightmanVacuumConfig ι) A :=
  inner_wightmanBasisPre WData (wightmanVacuumConfig ι) A

@[simp]
lemma inner_wightmanBasisPre_wightmanVacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    ⟪wightmanBasisPre WData A, wightmanVacuumPre WData⟫_ℂ =
      wightmanKernel S WData.W A (wightmanVacuumConfig ι) :=
  inner_wightmanBasisPre WData A (wightmanVacuumConfig ι)

@[simp]
lemma inner_wightmanVacuumPre_self
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    ⟪wightmanVacuumPre WData, wightmanVacuumPre WData⟫_ℂ =
      wightmanKernel S WData.W (wightmanVacuumConfig ι)
        (wightmanVacuumConfig ι) :=
  inner_wightmanBasisPre WData (wightmanVacuumConfig ι)
    (wightmanVacuumConfig ι)

@[simp]
theorem inner_wightmanVacuum_wightmanBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    ⟪wightmanVacuum WData, wightmanBasis WData A⟫_ℂ =
      wightmanKernel S WData.W (wightmanVacuumConfig ι) A := by
  dsimp [wightmanVacuum, wightmanBasis]
  rw [inner_toWightmanHilbert, inner_wightmanVacuumPre_wightmanBasisPre]

@[simp]
theorem inner_wightmanBasis_wightmanVacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    ⟪wightmanBasis WData A, wightmanVacuum WData⟫_ℂ =
      wightmanKernel S WData.W A (wightmanVacuumConfig ι) := by
  dsimp [wightmanVacuum, wightmanBasis]
  rw [inner_toWightmanHilbert, inner_wightmanBasisPre_wightmanVacuumPre]

@[simp]
theorem inner_wightmanVacuum_self
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    ⟪wightmanVacuum WData, wightmanVacuum WData⟫_ℂ =
      wightmanKernel S WData.W (wightmanVacuumConfig ι)
        (wightmanVacuumConfig ι) := by
  dsimp [wightmanVacuum]
  rw [inner_toWightmanHilbert, inner_wightmanVacuumPre_self]

def WightmanVacuumNormalized {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (W : WightmanFamily ι) : Prop :=
  wightmanKernel S W (wightmanVacuumConfig ι) (wightmanVacuumConfig ι) = 1

theorem inner_wightmanVacuum_self_of_normalized
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hvac : WightmanVacuumNormalized S WData.W) :
    ⟪wightmanVacuum WData, wightmanVacuum WData⟫_ℂ = 1 := by
  rw [inner_wightmanVacuum_self, hvac]

theorem norm_wightmanVacuum_of_normalized
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hvac : WightmanVacuumNormalized S WData.W) :
    ‖wightmanVacuum WData‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanVacuum_self_of_normalized WData hvac]
  simp

lemma inner_wightmanPreHilbert_wightmanVacuumPre_left
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanVacuumPre WData, Φ⟫_ℂ =
      Φ.toFinsupp.sum (fun B cB =>
        cB * wightmanKernel S WData.W (wightmanVacuumConfig ι) B) := by
  change wightmanPreInner S WData.W
    (Finsupp.single (wightmanVacuumConfig ι) 1) Φ.toFinsupp = _
  unfold wightmanPreInner
  simp

lemma inner_wightmanPreHilbert_wightmanVacuumPre_right
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ : WightmanPreHilbertSpace WData) :
    ⟪Ψ, wightmanVacuumPre WData⟫_ℂ =
      Ψ.toFinsupp.sum (fun A cA =>
        star cA * wightmanKernel S WData.W A (wightmanVacuumConfig ι)) := by
  change wightmanPreInner S WData.W Ψ.toFinsupp
    (Finsupp.single (wightmanVacuumConfig ι) 1) = _
  unfold wightmanPreInner
  refine Finsupp.sum_congr (fun A _ => ?_)
  simp

lemma inner_wightmanVacuumPre_mul_inner_eq_finsupp_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪Ψ, wightmanVacuumPre WData⟫_ℂ * ⟪wightmanVacuumPre WData, Φ⟫_ℂ =
      Ψ.toFinsupp.sum (fun A cA =>
        Φ.toFinsupp.sum (fun B cB =>
          star cA * cB *
            (wightmanKernel S WData.W A (wightmanVacuumConfig ι) *
              wightmanKernel S WData.W (wightmanVacuumConfig ι) B))) := by
  rw [inner_wightmanPreHilbert_wightmanVacuumPre_right,
      inner_wightmanPreHilbert_wightmanVacuumPre_left, Finsupp.sum_mul]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun B _ => ?_)
  ring

def WightmanClusterAlong {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ) : Prop :=
  ∀ A B : WightmanConfig ι,
    Tendsto
      (fun t : ℝ =>
        wightmanKernel S WData.W A (wightmanConfigTranslate (t • a) B))
      atTop
      (𝓝 (wightmanKernel S WData.W A (wightmanVacuumConfig ι) *
        wightmanKernel S WData.W (wightmanVacuumConfig ι) B))

def WightmanSpatialClusterAlong {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S)
    (a : Fin 3 → ℝ) : Prop :=
  WightmanClusterAlong WData (euclidSpatialVec a)

def WightmanSpatialClusterDecomposition {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S) : Prop :=
  ∀ a : Fin 3 → ℝ, a ≠ 0 → WightmanSpatialClusterAlong WData a

def WightmanSpacelikeClusterDecomposition {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S) : Prop :=
  ∀ a : Fin 4 → ℝ, minkowskiInner a a < 0 → WightmanClusterAlong WData a

def WightmanTimeClusterDecomposition {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S) : Prop :=
  WightmanClusterAlong WData (euclidTimeVec 1)

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_euclidSpatialVec_self (a : Fin 3 → ℝ) :
    minkowskiInner (euclidSpatialVec a) (euclidSpatialVec a) =
      -(a 0 * a 0 + a 1 * a 1 + a 2 * a 2) := by
  rw [minkowskiInner_explicit]
  change (0 : ℝ) * 0 - a 0 * a 0 - a 1 * a 1 - a 2 * a 2 =
    -(a 0 * a 0 + a 1 * a 1 + a 2 * a 2)
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_euclidSpatialVec_self_lt_zero
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    minkowskiInner (euclidSpatialVec a) (euclidSpatialVec a) < 0 := by
  rw [minkowskiInner_euclidSpatialVec_self]
  have h_nonneg : 0 ≤ a 0 * a 0 + a 1 * a 1 + a 2 * a 2 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (mul_self_nonneg _)
  have h_ne : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 ≠ 0 := by
    intro h0
    apply ha
    ext i
    have h0' : a 0 * a 0 = 0 := by
      nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1),
        mul_self_nonneg (a 2)]
    have h1' : a 1 * a 1 = 0 := by
      nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1),
        mul_self_nonneg (a 2)]
    have h2' : a 2 * a 2 = 0 := by
      nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1),
        mul_self_nonneg (a 2)]
    fin_cases i
    · exact mul_self_eq_zero.mp h0'
    · exact mul_self_eq_zero.mp h1'
    · exact mul_self_eq_zero.mp h2'
  linarith [lt_of_le_of_ne h_nonneg h_ne.symm]

theorem wightmanSpatialClusterDecomposition_of_spacelike
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {WData : WightmanPositiveData R S}
    (h : WightmanSpacelikeClusterDecomposition WData) :
    WightmanSpatialClusterDecomposition WData :=
  fun a ha => h (euclidSpatialVec a)
    (minkowskiInner_euclidSpatialVec_self_lt_zero ha)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma smul_euclidSpatialVec (t : ℝ) (a : Fin 3 → ℝ) :
    t • euclidSpatialVec a = euclidSpatialVec (t • a) := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [euclidSpatialVec]
  · intro i
    simp [euclidSpatialVec]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma smul_euclidTimeVec_one (t : ℝ) :
    t • euclidTimeVec 1 = euclidTimeVec t := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [euclidTimeVec]
  · intro i
    simp [euclidTimeVec]

theorem tendsto_inner_wightmanTranslateLM_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {a : Fin 4 → ℝ}
    (hcluster : WightmanClusterAlong WData a)
    (Ψ Φ : WightmanPreHilbertSpace WData) :
    Tendsto
      (fun t : ℝ => ⟪Ψ, wightmanTranslateLM WData (t • a) Φ⟫_ℂ)
      atTop
      (𝓝 (⟪Ψ, wightmanVacuumPre WData⟫_ℂ *
        ⟪wightmanVacuumPre WData, Φ⟫_ℂ)) := by
  have h_eq : (fun t : ℝ => ⟪Ψ, wightmanTranslateLM WData (t • a) Φ⟫_ℂ) =
      fun t : ℝ =>
        Ψ.toFinsupp.sum (fun A cA =>
          Φ.toFinsupp.sum (fun B cB =>
            star cA * cB *
              wightmanKernel S WData.W A
                (wightmanConfigTranslate (t • a) B))) := by
    ext t
    unfold wightmanTranslateLM
    have hR := inner_wightmanLiftConfigMap WData id
      (wightmanConfigTranslate (t • a)) Ψ Φ
    rw [wightmanLiftConfigMap_id, LinearMap.id_apply] at hR
    exact hR
  rw [h_eq, inner_wightmanVacuumPre_mul_inner_eq_finsupp_sum]
  unfold Finsupp.sum
  refine tendsto_finsetSum _ (fun A _ => ?_)
  refine tendsto_finsetSum _ (fun B _ => ?_)
  exact Tendsto.const_mul
    (star (Ψ.toFinsupp A) * Φ.toFinsupp B) (hcluster A B)

theorem tendsto_inner_wightmanCompletion_of_norm_le_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (T : ℝ → WightmanHilbert WData →L[ℂ] WightmanHilbert WData)
    (hT_norm : ∀ (t : ℝ) (z : WightmanHilbert WData), ‖T t z‖ ≤ ‖z‖)
    (hT_dense : ∀ Ψ Φ : WightmanPreHilbertSpace WData,
      Tendsto
        (fun t : ℝ =>
          ⟪toWightmanHilbert WData Ψ, T t (toWightmanHilbert WData Φ)⟫_ℂ)
        atTop
        (𝓝 (⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
          ⟪wightmanVacuum WData, toWightmanHilbert WData Φ⟫_ℂ)))
    (x y : WightmanHilbert WData) :
    Tendsto (fun t : ℝ => ⟪x, T t y⟫_ℂ)
      atTop
      (𝓝 (⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, y⟫_ℂ)) := by
  have h_dense : DenseRange (toWightmanHilbert WData) :=
    UniformSpace.Completion.denseRange_coe
  have h_step1 : ∀ Ψ : WightmanPreHilbertSpace WData,
      Tendsto (fun t : ℝ => ⟪toWightmanHilbert WData Ψ, T t y⟫_ℂ)
        atTop
        (𝓝 (⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
          ⟪wightmanVacuum WData, y⟫_ℂ)) := by
    intro Ψ
    apply tendsto_of_forall_pos_exists_approx
    intro δ hδ
    let M : ℝ :=
      max (‖toWightmanHilbert WData Ψ‖)
        (‖toWightmanHilbert WData Ψ‖ *
          ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ :=
      Metric.mem_closure_iff.mp (h_dense y) (δ / M) (div_pos hδ hM_pos)
    rw [dist_eq_norm] at hΦ
    refine ⟨fun t =>
        ⟪toWightmanHilbert WData Ψ, T t (toWightmanHilbert WData Φ)⟫_ℂ,
      ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
        ⟪wightmanVacuum WData, toWightmanHilbert WData Φ⟫_ℂ,
      hT_dense Ψ Φ, fun t => ?_, ?_⟩
    · have h_sub :
          ⟪toWightmanHilbert WData Ψ, T t y⟫_ℂ -
            ⟪toWightmanHilbert WData Ψ, T t (toWightmanHilbert WData Φ)⟫_ℂ =
          ⟪toWightmanHilbert WData Ψ,
            T t (y - toWightmanHilbert WData Φ)⟫_ℂ := by
        rw [← inner_sub_right, map_sub]
      rw [h_sub]
      have h1 :
          ‖⟪toWightmanHilbert WData Ψ,
              T t (y - toWightmanHilbert WData Φ)⟫_ℂ‖ ≤
            ‖toWightmanHilbert WData Ψ‖ *
              ‖y - toWightmanHilbert WData Φ‖ := by
        refine le_trans (norm_inner_le_norm _ _) ?_
        exact mul_le_mul_of_nonneg_left
          (hT_norm t (y - toWightmanHilbert WData Φ)) (norm_nonneg _)
      have h2 : ‖toWightmanHilbert WData Ψ‖ ≤ M := by
        dsimp [M]
        linarith [le_max_left (‖toWightmanHilbert WData Ψ‖)
          (‖toWightmanHilbert WData Ψ‖ *
            ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖)]
      have h3 :
          ‖toWightmanHilbert WData Ψ‖ * ‖y - toWightmanHilbert WData Φ‖ ≤
            M * (δ / M) :=
        mul_le_mul h2 hΦ.le (norm_nonneg _) hM_pos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h3
      exact le_trans h1 h3
    · have h_sub :
          ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
            ⟪wightmanVacuum WData, toWightmanHilbert WData Φ⟫_ℂ -
          ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
            ⟪wightmanVacuum WData, y⟫_ℂ =
          ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
            ⟪wightmanVacuum WData, toWightmanHilbert WData Φ - y⟫_ℂ := by
        rw [← mul_sub, inner_sub_right]
      rw [h_sub, norm_mul]
      have ha := norm_inner_le_norm (𝕜 := ℂ)
        (toWightmanHilbert WData Ψ) (wightmanVacuum WData)
      have hb := norm_inner_le_norm (𝕜 := ℂ)
        (wightmanVacuum WData) (toWightmanHilbert WData Φ - y)
      rw [norm_sub_rev] at hb
      have h1 :
          ‖⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ‖ *
            ‖⟪wightmanVacuum WData, toWightmanHilbert WData Φ - y⟫_ℂ‖ ≤
          (‖toWightmanHilbert WData Ψ‖ *
            ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖) *
            ‖y - toWightmanHilbert WData Φ‖ := by
        calc ‖⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ‖ *
            ‖⟪wightmanVacuum WData, toWightmanHilbert WData Φ - y⟫_ℂ‖
          _ ≤ (‖toWightmanHilbert WData Ψ‖ * ‖wightmanVacuum WData‖) *
              (‖wightmanVacuum WData‖ * ‖y - toWightmanHilbert WData Φ‖) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = (‖toWightmanHilbert WData Ψ‖ *
              ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖) *
              ‖y - toWightmanHilbert WData Φ‖ := by
            ring
      have h2 :
          ‖toWightmanHilbert WData Ψ‖ *
            ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ ≤ M := by
        dsimp [M]
        linarith [le_max_right (‖toWightmanHilbert WData Ψ‖)
          (‖toWightmanHilbert WData Ψ‖ *
            ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖)]
      have h3 :
          (‖toWightmanHilbert WData Ψ‖ *
            ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖) *
            ‖y - toWightmanHilbert WData Φ‖ ≤ M * (δ / M) :=
        mul_le_mul h2 hΦ.le (norm_nonneg _) hM_pos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h3
      exact le_trans h1 h3
  apply tendsto_of_forall_pos_exists_approx
  intro δ hδ
  let M : ℝ :=
    max (‖y‖) (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨_, ⟨Ψ, rfl⟩, hΨ⟩ :=
    Metric.mem_closure_iff.mp (h_dense x) (δ / M) (div_pos hδ hM_pos)
  rw [dist_eq_norm] at hΨ
  refine ⟨fun t => ⟪toWightmanHilbert WData Ψ, T t y⟫_ℂ,
    ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
      ⟪wightmanVacuum WData, y⟫_ℂ,
    h_step1 Ψ, fun t => ?_, ?_⟩
  · have h_sub :
        ⟪x, T t y⟫_ℂ - ⟪toWightmanHilbert WData Ψ, T t y⟫_ℂ =
        ⟪x - toWightmanHilbert WData Ψ, T t y⟫_ℂ :=
      (inner_sub_left _ _ _).symm
    rw [h_sub]
    have h1 :
        ‖⟪x - toWightmanHilbert WData Ψ, T t y⟫_ℂ‖ ≤
          ‖x - toWightmanHilbert WData Ψ‖ * ‖y‖ := by
      refine le_trans (norm_inner_le_norm (𝕜 := ℂ) _ _) ?_
      exact mul_le_mul_of_nonneg_left (hT_norm t y) (norm_nonneg _)
    have h2 : ‖y‖ ≤ M := by
      dsimp [M]
      linarith [le_max_left (‖y‖)
        (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖)]
    have h3 : ‖x - toWightmanHilbert WData Ψ‖ * ‖y‖ ≤ (δ / M) * M :=
      mul_le_mul hΨ.le h2 (norm_nonneg _) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at h3
    exact le_trans h1 h3
  · have h_sub :
        ⟪toWightmanHilbert WData Ψ, wightmanVacuum WData⟫_ℂ *
          ⟪wightmanVacuum WData, y⟫_ℂ -
        ⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, y⟫_ℂ =
        ⟪toWightmanHilbert WData Ψ - x, wightmanVacuum WData⟫_ℂ *
          ⟪wightmanVacuum WData, y⟫_ℂ := by
      rw [← sub_mul, inner_sub_left]
    rw [h_sub, norm_mul]
    have ha := norm_inner_le_norm (𝕜 := ℂ)
      (toWightmanHilbert WData Ψ - x) (wightmanVacuum WData)
    rw [norm_sub_rev] at ha
    have hb := norm_inner_le_norm (𝕜 := ℂ) (wightmanVacuum WData) y
    have h1 :
        ‖⟪toWightmanHilbert WData Ψ - x, wightmanVacuum WData⟫_ℂ‖ *
          ‖⟪wightmanVacuum WData, y⟫_ℂ‖ ≤
        ‖x - toWightmanHilbert WData Ψ‖ *
          (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖) := by
      calc ‖⟪toWightmanHilbert WData Ψ - x, wightmanVacuum WData⟫_ℂ‖ *
          ‖⟪wightmanVacuum WData, y⟫_ℂ‖
        _ ≤ (‖x - toWightmanHilbert WData Ψ‖ * ‖wightmanVacuum WData‖) *
            (‖wightmanVacuum WData‖ * ‖y‖) :=
          mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = ‖x - toWightmanHilbert WData Ψ‖ *
            (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖) := by
          ring
    have h2 : ‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖ ≤ M := by
      dsimp [M]
      linarith [le_max_right (‖y‖)
        (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖)]
    have h3 :
        ‖x - toWightmanHilbert WData Ψ‖ *
          (‖wightmanVacuum WData‖ * ‖wightmanVacuum WData‖ * ‖y‖) ≤
        (δ / M) * M :=
      mul_le_mul hΨ.le h2 (by positivity) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at h3
    exact le_trans h1 h3

theorem tendsto_inner_wightmanTranslate_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 4 → ℝ} (hcluster : WightmanClusterAlong WData a)
    (x y : WightmanHilbert WData) :
    Tendsto
      (fun t : ℝ => ⟪x, wightmanTranslate WData htrans (t • a) y⟫_ℂ)
      atTop
      (𝓝 (⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, y⟫_ℂ)) := by
  refine tendsto_inner_wightmanCompletion_of_norm_le_one WData
    (fun t => wightmanTranslate WData htrans (t • a))
    (fun t z => (norm_wightmanTranslate WData htrans (t • a) z).le)
    (fun Ψ Φ => ?_) x y
  dsimp [wightmanVacuum]
  rw [inner_toWightmanHilbert, inner_toWightmanHilbert]
  have h_eq : (fun t : ℝ =>
      ⟪toWightmanHilbert WData Ψ,
        wightmanTranslate WData htrans (t • a)
          (toWightmanHilbert WData Φ)⟫_ℂ) =
      fun t : ℝ => ⟪Ψ, wightmanTranslateLM WData (t • a) Φ⟫_ℂ := by
    ext t
    rw [wightmanTranslate_toWightmanHilbert, inner_toWightmanHilbert]
  rw [h_eq]
  exact tendsto_inner_wightmanTranslateLM_atTop WData hcluster Ψ Φ

theorem tendsto_inner_wightmanSpatialTranslate_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 3 → ℝ} (hcluster : WightmanSpatialClusterAlong WData a)
    (x y : WightmanHilbert WData) :
    Tendsto
      (fun t : ℝ => ⟪x, wightmanSpatialTranslate WData htrans (t • a) y⟫_ℂ)
      atTop
      (𝓝 (⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, y⟫_ℂ)) := by
  have h := tendsto_inner_wightmanTranslate_atTop WData htrans hcluster x y
  have h_eq :
      (fun t : ℝ =>
        ⟪x, wightmanTranslate WData htrans (t • euclidSpatialVec a) y⟫_ℂ) =
      fun t : ℝ => ⟪x, wightmanSpatialTranslate WData htrans (t • a) y⟫_ℂ := by
    ext t
    rw [smul_euclidSpatialVec]
    rfl
  rwa [h_eq] at h

theorem tendsto_inner_wightmanTimeTranslate_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hcluster : WightmanTimeClusterDecomposition WData)
    (x y : WightmanHilbert WData) :
    Tendsto
      (fun t : ℝ => ⟪x, wightmanTimeTranslate WData htrans t y⟫_ℂ)
      atTop
      (𝓝 (⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, y⟫_ℂ)) := by
  have h := tendsto_inner_wightmanTranslate_atTop WData htrans hcluster x y
  have h_eq :
      (fun t : ℝ =>
        ⟪x, wightmanTranslate WData htrans (t • euclidTimeVec 1) y⟫_ℂ) =
      fun t : ℝ => ⟪x, wightmanTimeTranslate WData htrans t y⟫_ℂ := by
    ext t
    rw [smul_euclidTimeVec_one]
    rfl
  rwa [h_eq] at h

theorem tendsto_inner_wightmanTranslate_eq_zero_of_inner_wightmanVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 4 → ℝ} (hcluster : WightmanClusterAlong WData a)
    (x : WightmanHilbert WData) {y : WightmanHilbert WData}
    (horth : ⟪wightmanVacuum WData, y⟫_ℂ = 0) :
    Tendsto
      (fun t : ℝ => ⟪x, wightmanTranslate WData htrans (t • a) y⟫_ℂ)
      atTop (𝓝 0) := by
  have h := tendsto_inner_wightmanTranslate_atTop WData htrans hcluster x y
  rwa [horth, mul_zero] at h

theorem eq_smul_wightmanVacuum_of_wightmanTranslate_ray_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 4 → ℝ} (hcluster : WightmanClusterAlong WData a)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanTranslate WData htrans (t • a) Ψ = Ψ) :
    Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData := by
  have h_inner_eq : ∀ x : WightmanHilbert WData,
      ⟪x, Ψ⟫_ℂ = ⟪x, ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData⟫_ℂ := by
    intro x
    have h_tendsto :=
      tendsto_inner_wightmanTranslate_atTop WData htrans hcluster x Ψ
    have h_const_fn :
        (fun t : ℝ => ⟪x, wightmanTranslate WData htrans (t • a) Ψ⟫_ℂ) =
        fun _ : ℝ => ⟪x, Ψ⟫_ℂ := by
      ext t
      rw [hfixed t]
    rw [h_const_fn] at h_tendsto
    have h_lim :
        ⟪x, Ψ⟫_ℂ =
          ⟪x, wightmanVacuum WData⟫_ℂ * ⟪wightmanVacuum WData, Ψ⟫_ℂ :=
      tendsto_nhds_unique tendsto_const_nhds h_tendsto
    rw [h_lim, inner_smul_right, mul_comm]
  have h_diff :
      ⟪Ψ - ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData,
        Ψ - ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData⟫_ℂ = 0 := by
    rw [inner_sub_right,
        h_inner_eq (Ψ - ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData),
        sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h_diff)

theorem eq_zero_of_wightmanTranslate_ray_fixed_of_inner_wightmanVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 4 → ℝ} (hcluster : WightmanClusterAlong WData a)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanTranslate WData htrans (t • a) Ψ = Ψ)
    (horth : ⟪wightmanVacuum WData, Ψ⟫_ℂ = 0) :
    Ψ = 0 := by
  rw [eq_smul_wightmanVacuum_of_wightmanTranslate_ray_fixed
      WData htrans hcluster hfixed, horth, zero_smul]

theorem eq_smul_wightmanVacuum_of_wightmanSpatialTranslate_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 3 → ℝ} (hcluster : WightmanSpatialClusterAlong WData a)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanSpatialTranslate WData htrans (t • a) Ψ = Ψ) :
    Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData := by
  refine eq_smul_wightmanVacuum_of_wightmanTranslate_ray_fixed
    WData htrans hcluster (fun t => ?_)
  rw [smul_euclidSpatialVec]
  exact hfixed t

theorem eq_zero_of_wightmanSpatialTranslate_fixed_of_inner_wightmanVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 3 → ℝ} (hcluster : WightmanSpatialClusterAlong WData a)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanSpatialTranslate WData htrans (t • a) Ψ = Ψ)
    (horth : ⟪wightmanVacuum WData, Ψ⟫_ℂ = 0) :
    Ψ = 0 := by
  rw [eq_smul_wightmanVacuum_of_wightmanSpatialTranslate_fixed
      WData htrans hcluster hfixed, horth, zero_smul]

theorem eq_smul_wightmanVacuum_of_wightmanTimeTranslate_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hcluster : WightmanTimeClusterDecomposition WData)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanTimeTranslate WData htrans t Ψ = Ψ) :
    Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData := by
  refine eq_smul_wightmanVacuum_of_wightmanTranslate_ray_fixed
    WData htrans hcluster (fun t => ?_)
  rw [smul_euclidTimeVec_one]
  exact hfixed t

theorem eq_zero_of_wightmanTimeTranslate_fixed_of_inner_wightmanVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hcluster : WightmanTimeClusterDecomposition WData)
    {Ψ : WightmanHilbert WData}
    (hfixed : ∀ t : ℝ, wightmanTimeTranslate WData htrans t Ψ = Ψ)
    (horth : ⟪wightmanVacuum WData, Ψ⟫_ℂ = 0) :
    Ψ = 0 := by
  rw [eq_smul_wightmanVacuum_of_wightmanTimeTranslate_fixed
      WData htrans hcluster hfixed, horth, zero_smul]

def WightmanVacuumUnique {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) : Prop :=
  ∀ Ψ : WightmanHilbert WData,
    (∀ a : Fin 4 → ℝ, wightmanTranslate WData htrans a Ψ = Ψ) →
      Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData

def WightmanSpatialVacuumUnique {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) : Prop :=
  ∀ Ψ : WightmanHilbert WData,
    (∀ a : Fin 3 → ℝ, wightmanSpatialTranslate WData htrans a Ψ = Ψ) →
      Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData

def WightmanTimeVacuumUnique {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) : Prop :=
  ∀ Ψ : WightmanHilbert WData,
    (∀ t : ℝ, wightmanTimeTranslate WData htrans t Ψ = Ψ) →
      Ψ = ⟪wightmanVacuum WData, Ψ⟫_ℂ • wightmanVacuum WData

def OSVacuumUnique {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (hcontr : OSContractionCondition D) : Prop :=
  ∀ Ψ : OSHilbert D,
    (∀ (τ : ℝ) (hτ : 0 ≤ τ), osContractionSemigroup D hcontr τ hτ Ψ = Ψ) →
      Ψ = ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D

def OSSpatialVacuumUnique {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (htrans : OSTranslationInvariant D.𝒮) : Prop :=
  ∀ Ψ : OSHilbert D,
    (∀ a : Fin 3 → ℝ, osSpatialTranslate D htrans a Ψ = Ψ) →
      Ψ = ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D

theorem wightmanVacuumUnique_of_clusterAlong
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 4 → ℝ} (hcluster : WightmanClusterAlong WData a) :
    WightmanVacuumUnique WData htrans :=
  fun _ hfixed =>
    eq_smul_wightmanVacuum_of_wightmanTranslate_ray_fixed
      WData htrans hcluster (fun t => hfixed (t • a))

theorem wightmanSpatialVacuumUnique_of_spatialClusterAlong
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {a : Fin 3 → ℝ} (hcluster : WightmanSpatialClusterAlong WData a) :
    WightmanSpatialVacuumUnique WData htrans :=
  fun _ hfixed =>
    eq_smul_wightmanVacuum_of_wightmanSpatialTranslate_fixed
      WData htrans hcluster (fun t => hfixed (t • a))

theorem wightmanTimeVacuumUnique_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hcluster : WightmanTimeClusterDecomposition WData) :
    WightmanTimeVacuumUnique WData htrans :=
  fun _ hfixed =>
    eq_smul_wightmanVacuum_of_wightmanTimeTranslate_fixed
      WData htrans hcluster hfixed

theorem wightmanVacuumUnique_of_wightmanSpatialVacuumUnique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (huniq : WightmanSpatialVacuumUnique WData htrans) :
    WightmanVacuumUnique WData htrans :=
  fun Ψ hfixed => huniq Ψ (fun a => hfixed (euclidSpatialVec a))

theorem wightmanVacuumUnique_of_wightmanTimeVacuumUnique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (huniq : WightmanTimeVacuumUnique WData htrans) :
    WightmanVacuumUnique WData htrans :=
  fun Ψ hfixed => huniq Ψ (fun t => hfixed (euclidTimeVec t))

theorem osVacuumUnique_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (hcontr : OSContractionCondition D)
    (hcluster : OSTimeClusterDecomposition D) :
    OSVacuumUnique D hcontr :=
  fun _ hfixed =>
    eq_smul_osVacuum_of_osContractionSemigroup_fixed D hcontr hcluster hfixed

theorem osSpatialVacuumUnique_of_spatialClusterAlong
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (htrans : OSTranslationInvariant D.𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong D a) :
    OSSpatialVacuumUnique D htrans :=
  fun _ hfixed =>
    eq_smul_osVacuum_of_osSpatialTranslate_fixed
      D htrans hcluster (fun t => hfixed (t • a))

theorem wightmanVacuumNormalized_iff_osVacuumNormalized_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanVacuumNormalized S W ↔ OSVacuumNormalized D.𝒮 := by
  unfold WightmanVacuumNormalized OSVacuumNormalized
  rw [← osConfigToWightmanConfig_osVacuumConfig,
      wightmanKernel_osConfigToWightmanConfig_eq_osKernel S hspec h_schw,
      ← inner_osBasis D (osVacuumConfig ι) (osVacuumConfig ι)]
  change ⟪osVacuum D, osVacuum D⟫_ℂ = 1 ↔
    D.𝒮 0 Fin.elim0 (euclidOrderedBasePoint 0) = 1
  rw [inner_osVacuum_self]

theorem wightmanKernel_translate_right_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (a : Fin 4 → ℝ) (A B : WightmanConfig ι) :
    wightmanKernel S W A (wightmanConfigTranslate a B) =
      wightmanKernel S W A B := by
  rw [wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A
        (wightmanConfigTranslate a B),
      wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A B,
      integral_wightmanConfigTranslate]
  rfl

theorem osKernel_spatialShift_right_of_vladimirov
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {𝒮 : SchwingerFamily ι} {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x)
    (a : Fin 3 → ℝ) (A B : OSConfig ι) :
    osKernel S 𝒮 A (osConfigSpatialShift a B) = osKernel S 𝒮 A B := by
  rw [osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw A
        (osConfigSpatialShift a B),
      osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw A B]
  rfl

theorem osKernel_timeShift_right_of_vladimirov
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {𝒮 : SchwingerFamily ι} {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x)
    (τ : ℝ) (hτ : 0 ≤ τ) (A B : OSConfig ι) :
    osKernel S 𝒮 A (osConfigTimeShift τ hτ B) = osKernel S 𝒮 A B := by
  rw [osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw A
        (osConfigTimeShift τ hτ B),
      osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw A B]
  rfl

theorem wightmanClusterAlong_iff_osSpatialClusterAlong_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (a : Fin 4 → ℝ) (b : Fin 3 → ℝ) :
    WightmanClusterAlong (wightmanPositiveDataOfOSData D W hspec h_schw) a ↔
      OSSpatialClusterAlong D b := by
  refine ⟨fun hW A B => ?_, fun hOS A B => ?_⟩
  · have h_spec :=
      hW (osConfigToWightmanConfig A) (osConfigToWightmanConfig B)
    have h_lhs :
        (fun t : ℝ =>
          wightmanKernel S W (osConfigToWightmanConfig A)
            (wightmanConfigTranslate (t • a) (osConfigToWightmanConfig B))) =
        fun t : ℝ =>
          osKernel S D.𝒮 A (osConfigSpatialShift (t • b) B) := by
      ext t
      rw [wightmanKernel_translate_right_of_zeroMomentumSpectrumCondition
            S hspec,
          wightmanKernel_osConfigToWightmanConfig_eq_osKernel S hspec h_schw,
          osKernel_spatialShift_right_of_vladimirov S hspec h_schw]
    have h_rhs :
        wightmanKernel S W (osConfigToWightmanConfig A)
          (wightmanVacuumConfig ι) *
        wightmanKernel S W (wightmanVacuumConfig ι)
          (osConfigToWightmanConfig B) =
        osKernel S D.𝒮 A (osVacuumConfig ι) *
          osKernel S D.𝒮 (osVacuumConfig ι) B := by
      rw [← osConfigToWightmanConfig_osVacuumConfig,
          wightmanKernel_osConfigToWightmanConfig_eq_osKernel S hspec h_schw,
          wightmanKernel_osConfigToWightmanConfig_eq_osKernel S hspec h_schw]
    rwa [wightmanPositiveDataOfOSData_W, h_lhs, h_rhs] at h_spec
  · have h_base :=
      hOS (osIndexedBaseConfig A.1 A.2.1) (osIndexedBaseConfig B.1 B.2.1)
    have h_const_os :
        (fun t : ℝ =>
          osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1)
            (osConfigSpatialShift (t • b) (osIndexedBaseConfig B.1 B.2.1))) =
        fun _ : ℝ =>
          osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1)
            (osIndexedBaseConfig B.1 B.2.1) := by
      ext t
      exact osKernel_spatialShift_right_of_vladimirov S hspec h_schw (t • b)
        (osIndexedBaseConfig A.1 A.2.1) (osIndexedBaseConfig B.1 B.2.1)
    rw [h_const_os] at h_base
    have h_os_fac :
        osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1)
          (osIndexedBaseConfig B.1 B.2.1) =
        osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1) (osVacuumConfig ι) *
          osKernel S D.𝒮 (osVacuumConfig ι)
            (osIndexedBaseConfig B.1 B.2.1) :=
      tendsto_nhds_unique tendsto_const_nhds h_base
    have h_w_fac :
        (fun t : ℝ =>
          wightmanKernel S (wightmanPositiveDataOfOSData D W hspec h_schw).W A
            (wightmanConfigTranslate (t • a) B)) =
        fun _ : ℝ =>
          wightmanKernel S (wightmanPositiveDataOfOSData D W hspec h_schw).W A
            (wightmanVacuumConfig ι) *
          wightmanKernel S (wightmanPositiveDataOfOSData D W hspec h_schw).W
            (wightmanVacuumConfig ι) B := by
      ext t
      rw [wightmanPositiveDataOfOSData_W,
          wightmanKernel_translate_right_of_zeroMomentumSpectrumCondition
            S hspec,
          wightmanKernel_eq_osKernel_mul_integral S hspec h_schw A B,
          wightmanKernel_eq_osKernel_mul_integral S hspec h_schw A
            (wightmanVacuumConfig ι),
          wightmanKernel_eq_osKernel_mul_integral S hspec h_schw
            (wightmanVacuumConfig ι) B,
          integral_wightmanVacuumConfig, star_one, one_mul, mul_one, h_os_fac]
      change star (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
          (∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z) *
          (osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1) (osVacuumConfig ι) *
            osKernel S D.𝒮 (osVacuumConfig ι)
              (osIndexedBaseConfig B.1 B.2.1)) =
        star (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
          osKernel S D.𝒮 (osIndexedBaseConfig A.1 A.2.1) (osVacuumConfig ι) *
          ((∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z) *
            osKernel S D.𝒮 (osVacuumConfig ι)
              (osIndexedBaseConfig B.1 B.2.1))
      ring
    rw [h_w_fac]
    exact tendsto_const_nhds

theorem wightmanClusterAlong_iff_osTimeCluster_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (a : Fin 4 → ℝ) :
    WightmanClusterAlong (wightmanPositiveDataOfOSData D W hspec h_schw) a ↔
      OSTimeClusterDecomposition D := by
  rw [wightmanClusterAlong_iff_osSpatialClusterAlong_of_vladimirov
    D W hspec h_schw a 0]
  refine ⟨fun hOS A B => ?_, fun hT A B => ?_⟩
  · have h_spec := hOS A B
    have h_eq :
        (fun τ : ℝ =>
          osKernel S D.𝒮 A
            (osConfigTimeShift (max τ 0) (le_max_right τ 0) B)) =
        fun t : ℝ => osKernel S D.𝒮 A (osConfigSpatialShift (t • 0) B) := by
      ext τ
      rw [osKernel_timeShift_right_of_vladimirov S hspec h_schw,
          osKernel_spatialShift_right_of_vladimirov S hspec h_schw]
    rwa [h_eq]
  · have h_spec := hT A B
    have h_eq :
        (fun t : ℝ => osKernel S D.𝒮 A (osConfigSpatialShift (t • 0) B)) =
        fun τ : ℝ =>
          osKernel S D.𝒮 A
            (osConfigTimeShift (max τ 0) (le_max_right τ 0) B) := by
      ext t
      rw [osKernel_spatialShift_right_of_vladimirov S hspec h_schw,
          osKernel_timeShift_right_of_vladimirov S hspec h_schw]
    rwa [h_eq]

theorem wightmanTimeCluster_iff_osTimeCluster_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanTimeClusterDecomposition
        (wightmanPositiveDataOfOSData D W hspec h_schw) ↔
      OSTimeClusterDecomposition D :=
  wightmanClusterAlong_iff_osTimeCluster_of_vladimirov
    D W hspec h_schw (euclidTimeVec 1)

theorem wightmanVacuumUnique_iff_osVacuumUnique_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (hcontr : OSContractionCondition D)
    (htrans : WightmanTranslationInvariant W) :
    WightmanVacuumUnique
        (wightmanPositiveDataOfOSData D W hspec h_schw) htrans ↔
      OSVacuumUnique D hcontr := by
  let WData := wightmanPositiveDataOfOSData D W hspec h_schw
  let e := vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw
  refine ⟨fun hW Ψ hfixed => ?_, fun hOS Ψ hfixed => ?_⟩
  · have h_wfixed : ∀ a : Fin 4 → ℝ,
        wightmanTranslate WData htrans a (e Ψ) = e Ψ := by
      intro a
      rw [wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
          WData hspec htrans a, ContinuousLinearMap.id_apply]
    have h_eq := hW (e Ψ) h_wfixed
    have h_symm := congrArg e.symm h_eq
    rw [e.symm_apply_apply, map_smul,
        vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum,
        ← vladimirovOSWightmanLinearIsometryEquiv_osVacuum D W hspec h_schw,
        e.inner_map_map] at h_symm
    exact h_symm
  · have h_osfixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ),
        osContractionSemigroup D hcontr τ hτ (e.symm Ψ) = e.symm Ψ := by
      intro τ hτ
      rw [osContractionSemigroup_eq_id_of_vladimirov D hspec h_schw hcontr τ hτ,
          ContinuousLinearMap.id_apply]
    have h_eq := hOS (e.symm Ψ) h_osfixed
    have h_map := congrArg e h_eq
    rw [e.apply_symm_apply, map_smul,
        vladimirovOSWightmanLinearIsometryEquiv_osVacuum,
        ← vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum
          D W hspec h_schw,
        e.symm.inner_map_map] at h_map
    exact h_map

theorem wightmanSpatialVacuumUnique_iff_osSpatialVacuumUnique_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (hOS : OSTranslationInvariant D.𝒮)
    (hW : WightmanTranslationInvariant W) :
    WightmanSpatialVacuumUnique
        (wightmanPositiveDataOfOSData D W hspec h_schw) hW ↔
      OSSpatialVacuumUnique D hOS := by
  let WData := wightmanPositiveDataOfOSData D W hspec h_schw
  let e := vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw
  refine ⟨fun hW_uniq Ψ hfixed => ?_, fun hOS_uniq Ψ hfixed => ?_⟩
  · have h_wfixed : ∀ a : Fin 3 → ℝ,
        wightmanSpatialTranslate WData hW a (e Ψ) = e Ψ := by
      intro a
      rw [← vladimirovOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
            D W hspec h_schw hOS hW a Ψ, hfixed a]
    have h_eq := hW_uniq (e Ψ) h_wfixed
    have h_symm := congrArg e.symm h_eq
    rw [e.symm_apply_apply, map_smul,
        vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum,
        ← vladimirovOSWightmanLinearIsometryEquiv_osVacuum D W hspec h_schw,
        e.inner_map_map] at h_symm
    exact h_symm
  · have h_osfixed : ∀ a : Fin 3 → ℝ,
        osSpatialTranslate D hOS a (e.symm Ψ) = e.symm Ψ := by
      intro a
      apply e.injective
      rw [vladimirovOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
            D W hspec h_schw hOS hW a (e.symm Ψ),
          e.apply_symm_apply, hfixed a]
    have h_eq := hOS_uniq (e.symm Ψ) h_osfixed
    have h_map := congrArg e h_eq
    rw [e.apply_symm_apply, map_smul,
        vladimirovOSWightmanLinearIsometryEquiv_osVacuum,
        ← vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum
          D W hspec h_schw,
        e.symm.inner_map_map] at h_map
    exact h_map

theorem vacWightman_vacuumNormalized
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    WightmanVacuumNormalized S (vacWightmanData R S).W := by
  dsimp [vacWightmanData]
  rw [wightmanVacuumNormalized_iff_osVacuumNormalized_of_vladimirov
    (vacOSData R S) vacW vacZeroMomentumSpectrumCondition
    (fun n α x _ => by rw [vladimirovSchwinger_vacW]; rfl)]
  exact vacS_vacuumNormalized

@[simp]
theorem inner_wightmanVacuum_vacWightmanData_self
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    ⟪wightmanVacuum (vacWightmanData R S),
      wightmanVacuum (vacWightmanData R S)⟫_ℂ = 1 :=
  inner_wightmanVacuum_self_of_normalized (vacWightmanData R S)
    (vacWightman_vacuumNormalized R S)

@[simp]
theorem norm_wightmanVacuum_vacWightmanData
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    ‖wightmanVacuum (vacWightmanData R S)‖ = 1 :=
  norm_wightmanVacuum_of_normalized (vacWightmanData R S)
    (vacWightman_vacuumNormalized R S)

theorem vacWightmanHilbert_eq_smul_wightmanVacuum
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (Φ : WightmanHilbert (vacWightmanData R S)) :
    Φ = ⟪wightmanVacuum (vacWightmanData R S), Φ⟫_ℂ •
      wightmanVacuum (vacWightmanData R S) := by
  let e := vacOSWightmanLinearIsometryEquiv R S
  have h_os := vacHilbert_eq_smul_osVacuum R S (e.symm Φ)
  have h_map := congrArg e h_os
  rw [e.apply_symm_apply, map_smul,
      ← e.inner_map_map (osVacuum (vacOSData R S)) (e.symm Φ),
      e.apply_symm_apply, vacOSWightmanLinearIsometryEquiv_osVacuum R S] at h_map
  exact h_map

theorem vacWightmanClusterAlong
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (a : Fin 4 → ℝ) :
    WightmanClusterAlong (vacWightmanData R S) a := by
  dsimp [vacWightmanData]
  rw [wightmanClusterAlong_iff_osTimeCluster_of_vladimirov
    (vacOSData R S) vacW vacZeroMomentumSpectrumCondition
    (fun n α x _ => by rw [vladimirovSchwinger_vacW]; rfl) a]
  exact vacOSTimeCluster R S

theorem vacWightmanVacuumUnique
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (htrans : WightmanTranslationInvariant (vacWightmanData R S).W) :
    WightmanVacuumUnique (vacWightmanData R S) htrans :=
  fun Φ _ => vacWightmanHilbert_eq_smul_wightmanVacuum R S Φ

theorem fourMomentumWightman_vacuumNormalized (q : Fin 4 → ℝ) :
    WightmanVacuumNormalized trivialStarStructure
      (fourMomentumWightmanData q).W := by
  unfold WightmanVacuumNormalized
  rw [← inner_wightmanVacuum_self (fourMomentumWightmanData q),
      inner_wightmanVacuum_fourMomentumWightmanData_self]

theorem fourMomentumWightmanOneParticle_ne_zero (q : Fin 4 → ℝ) :
    fourMomentumWightmanOneParticle q ≠ 0 := by
  intro h
  have hn := norm_fourMomentumWightmanOneParticle q
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem wightmanTranslate_fourMomentumWightmanData_fixed_iff
    (q a : Fin 4 → ℝ) (Φ : WightmanHilbert (fourMomentumWightmanData q)) :
    wightmanTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) a Φ = Φ ↔
      (Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) - 1) *
        ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ = 0 := by
  have h_diff :
      wightmanTranslate (fourMomentumWightmanData q)
          (fourMomentumW_wightmanTranslationInvariant q) a Φ - Φ =
        ((Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) - 1) *
          ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ) •
          fourMomentumWightmanOneParticle q := by
    rw [wightmanTranslate_fourMomentumWightmanData_apply q a Φ]
    conv_lhs =>
      arg 2
      rw [fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q Φ]
    rw [smul_smul, add_sub_add_left_eq_sub, ← sub_smul, sub_mul, one_mul]
  rw [← sub_eq_zero, h_diff,
      smul_eq_zero_iff_left (fourMomentumWightmanOneParticle_ne_zero q)]

omit [Fintype ι] [DecidableEq ι] in
def minkowskiDualVec (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, -q 1, -q 2, -q 3]

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_minkowskiDualVec (q : Fin 4 → ℝ) :
    minkowskiInner q (minkowskiDualVec q) =
      q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 := by
  rw [minkowskiInner_explicit]
  change q 0 * q 0 - q 1 * (-q 1) - q 2 * (-q 2) - q 3 * (-q 3) =
    q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_minkowskiDualVec_ne_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    minkowskiInner q (minkowskiDualVec q) ≠ 0 := by
  rw [minkowskiInner_minkowskiDualVec]
  intro h0
  apply hq
  ext μ
  have h0' : q 0 * q 0 = 0 := by
    nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1),
      mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
  have h1' : q 1 * q 1 = 0 := by
    nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1),
      mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
  have h2' : q 2 * q 2 = 0 := by
    nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1),
      mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
  have h3' : q 3 * q 3 = 0 := by
    nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1),
      mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
  fin_cases μ
  · exact mul_self_eq_zero.mp h0'
  · exact mul_self_eq_zero.mp h1'
  · exact mul_self_eq_zero.mp h2'
  · exact mul_self_eq_zero.mp h3'

omit [Fintype ι] [DecidableEq ι] in
lemma exists_minkowskiInner_eq_pi_of_ne_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ∃ a : Fin 4 → ℝ, minkowskiInner q a = Real.pi := by
  refine ⟨(Real.pi / minkowskiInner q (minkowskiDualVec q)) •
    minkowskiDualVec q, ?_⟩
  rw [minkowskiInner_smul_right,
      div_mul_cancel₀ _ (minkowskiInner_minkowskiDualVec_ne_zero hq)]

omit [Fintype ι] [DecidableEq ι] in
lemma exp_I_mul_pi_sub_one_ne_zero :
    Complex.exp (Complex.I * (Real.pi : ℂ)) - 1 ≠ 0 := by
  rw [mul_comm, Complex.exp_pi_mul_I]
  norm_num

theorem wightmanVacuumUnique_fourMomentumWightmanData_of_ne_zero
    {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    WightmanVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) := by
  intro Φ hfixed
  obtain ⟨a, ha⟩ := exists_minkowskiInner_eq_pi_of_ne_zero hq
  have ha_fixed :=
    (wightmanTranslate_fourMomentumWightmanData_fixed_iff q a Φ).mp (hfixed a)
  rw [ha] at ha_fixed
  have h_orth : ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ = 0 :=
    (mul_eq_zero.mp ha_fixed).resolve_left exp_I_mul_pi_sub_one_ne_zero
  conv_lhs =>
    rw [fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [h_orth, zero_smul, add_zero]

theorem not_wightmanVacuumUnique_fourMomentumWightmanData_zero :
    ¬ WightmanVacuumUnique (fourMomentumWightmanData 0)
      (fourMomentumW_wightmanTranslationInvariant 0) := by
  intro huniq
  have hfixed : ∀ a : Fin 4 → ℝ,
      wightmanTranslate (fourMomentumWightmanData 0)
        (fourMomentumW_wightmanTranslationInvariant 0) a
        (fourMomentumWightmanOneParticle 0) =
      fourMomentumWightmanOneParticle 0 := by
    intro a
    rw [wightmanTranslate_fourMomentumWightmanOneParticle]
    have h0 : minkowskiInner (0 : Fin 4 → ℝ) a = 0 := by
      simp [minkowskiInner_explicit]
    rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have h_eq := huniq (fourMomentumWightmanOneParticle 0) hfixed
  rw [inner_wightmanVacuum_fourMomentumWightmanOneParticle, zero_smul] at h_eq
  exact fourMomentumWightmanOneParticle_ne_zero 0 h_eq

theorem wightmanVacuumUnique_fourMomentumWightmanData_iff (q : Fin 4 → ℝ) :
    WightmanVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q ≠ 0 := by
  refine ⟨fun huniq hq0 => ?_, wightmanVacuumUnique_fourMomentumWightmanData_of_ne_zero⟩
  subst hq0
  exact not_wightmanVacuumUnique_fourMomentumWightmanData_zero huniq

theorem wightmanTimeVacuumUnique_fourMomentumWightmanData_iff (q : Fin 4 → ℝ) :
    WightmanTimeVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q 0 ≠ 0 := by
  refine ⟨fun huniq hq0 => ?_, fun hq0 Φ hfixed => ?_⟩
  · have hfixed : ∀ t : ℝ,
        wightmanTimeTranslate (fourMomentumWightmanData q)
          (fourMomentumW_wightmanTranslationInvariant q) t
          (fourMomentumWightmanOneParticle q) =
        fourMomentumWightmanOneParticle q := by
      intro t
      unfold wightmanTimeTranslate
      rw [wightmanTranslate_fourMomentumWightmanOneParticle]
      have h0 : minkowskiInner q (euclidTimeVec t) = 0 := by
        simp [minkowskiInner_explicit, euclidTimeVec, hq0]
      rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    have h_eq := huniq (fourMomentumWightmanOneParticle q) hfixed
    rw [inner_wightmanVacuum_fourMomentumWightmanOneParticle, zero_smul] at h_eq
    exact fourMomentumWightmanOneParticle_ne_zero q h_eq
  · have ht := hfixed (Real.pi / q 0)
    unfold wightmanTimeTranslate at ht
    have h_iff :=
      (wightmanTranslate_fourMomentumWightmanData_fixed_iff
        q (euclidTimeVec (Real.pi / q 0)) Φ).mp ht
    have h_inner :
        minkowskiInner q (euclidTimeVec (Real.pi / q 0)) = Real.pi := by
      rw [minkowskiInner_explicit]
      dsimp [euclidTimeVec]
      have h_mul : q 0 * (Real.pi / q 0) = Real.pi :=
        mul_div_cancel₀ Real.pi hq0
      linarith
    rw [h_inner] at h_iff
    have h_orth : ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ = 0 :=
      (mul_eq_zero.mp h_iff).resolve_left exp_I_mul_pi_sub_one_ne_zero
    conv_lhs =>
      rw [fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q Φ]
    rw [h_orth, zero_smul, add_zero]

theorem wightmanTimeVacuumUnique_fourMomentumWightmanData_iff_osTimeCluster
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    WightmanTimeVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔
      OSTimeClusterDecomposition (fourMomentumOSData q) := by
  rw [wightmanTimeVacuumUnique_fourMomentumWightmanData_iff,
      osTimeClusterDecomposition_fourMomentumOSData_iff]
  exact ⟨fun hne => lt_of_le_of_ne hq0 hne.symm, ne_of_gt⟩

theorem wightmanVacuumUnique_fourMomentum_iff_osTimeCluster_of_mem_closure_forward_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    WightmanVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔
      OSTimeClusterDecomposition (fourMomentumOSData q) := by
  rw [wightmanVacuumUnique_fourMomentumWightmanData_iff,
      osTimeClusterDecomposition_fourMomentumOSData_iff]
  refine ⟨zero_apply_pos_of_mem_closure_forward_light_cone hq, ?_⟩
  intro hpos h0
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

noncomputable def z2FreeWightmanOneParticle :
    WightmanHilbert z2FreeWightmanData :=
  z2FreeOSWightmanLinearIsometryEquiv z2FreeOneParticle

@[simp]
theorem z2FreeOSWightmanLinearIsometryEquiv_osVacuum :
    z2FreeOSWightmanLinearIsometryEquiv (osVacuum z2FreeOSData) =
      wightmanVacuum z2FreeWightmanData :=
  vladimirovOSWightmanLinearIsometryEquiv_osVacuum z2FreeOSData z2FreeW
    (momentZeroMomentumSpectrumCondition z2FreeCoeff)
    (fun n α x _ => by
      change z2FreeS n α x = vladimirovSchwinger (momentW z2FreeCoeff) n α x
      rw [vladimirovSchwinger_momentW]
      rfl)

@[simp]
theorem inner_wightmanVacuum_z2FreeWightmanOneParticle :
    ⟪wightmanVacuum z2FreeWightmanData, z2FreeWightmanOneParticle⟫_ℂ = 0 := by
  dsimp [z2FreeWightmanOneParticle]
  rw [← z2FreeOSWightmanLinearIsometryEquiv_osVacuum,
      z2FreeOSWightmanLinearIsometryEquiv.inner_map_map,
      inner_osVacuum_z2FreeOneParticle]

@[simp]
theorem norm_z2FreeWightmanOneParticle :
    ‖z2FreeWightmanOneParticle‖ = 1 := by
  dsimp [z2FreeWightmanOneParticle]
  rw [z2FreeOSWightmanLinearIsometryEquiv.norm_map, norm_z2FreeOneParticle]

theorem z2FreeWightmanOneParticle_ne_zero :
    z2FreeWightmanOneParticle ≠ 0 := by
  intro h
  have hn := norm_z2FreeWightmanOneParticle
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem not_wightmanVacuumUnique_z2FreeWightmanData
    (htrans : WightmanTranslationInvariant z2FreeWightmanData.W) :
    ¬ WightmanVacuumUnique z2FreeWightmanData htrans := by
  intro huniq
  have hfixed : ∀ a : Fin 4 → ℝ,
      wightmanTranslate z2FreeWightmanData htrans a
        z2FreeWightmanOneParticle = z2FreeWightmanOneParticle := by
    intro a
    rw [wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
        z2FreeWightmanData
        (momentZeroMomentumSpectrumCondition z2FreeCoeff) htrans a,
        ContinuousLinearMap.id_apply]
  have h_eq := huniq z2FreeWightmanOneParticle hfixed
  rw [inner_wightmanVacuum_z2FreeWightmanOneParticle, zero_smul] at h_eq
  exact z2FreeWightmanOneParticle_ne_zero h_eq

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanClusterAlong_iff_osTimeCluster
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x)
    (a : Fin 4 → ℝ) :
    WightmanClusterAlong P.toWightmanPositiveData a ↔
      OSTimeClusterDecomposition P.osData :=
  wightmanClusterAlong_iff_osTimeCluster_of_vladimirov
    P.osData P.W P.spectrum h_schw a

theorem wightmanVacuumUnique_iff_osVacuumUnique
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x) :
    WightmanVacuumUnique P.toWightmanPositiveData
        P.wightmanTranslationInvariant ↔
      OSVacuumUnique P.osData P.contraction :=
  wightmanVacuumUnique_iff_osVacuumUnique_of_vladimirov
    P.osData P.W P.spectrum h_schw P.contraction
    P.wightmanTranslationInvariant

end OSReconstructedWightman

theorem phase3_wightman_cluster_vacuum_bridge_master
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (q : Fin 4 → ℝ) :
    (∀ Φ : WightmanHilbert (vacWightmanData R S),
      Φ = ⟪wightmanVacuum (vacWightmanData R S), Φ⟫_ℂ •
        wightmanVacuum (vacWightmanData R S)) ∧
    (∀ a : Fin 4 → ℝ, WightmanClusterAlong (vacWightmanData R S) a) ∧
    (WightmanVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q ≠ 0) ∧
    (WightmanTimeVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q 0 ≠ 0) ∧
    (¬ WightmanVacuumUnique z2FreeWightmanData
      (wightmanTranslationInvariant_of_poincare
        trivialRep (momentPoincareCovariant z2FreeCoeff))) :=
  ⟨vacWightmanHilbert_eq_smul_wightmanVacuum R S,
   vacWightmanClusterAlong R S,
   wightmanVacuumUnique_fourMomentumWightmanData_iff q,
   wightmanTimeVacuumUnique_fourMomentumWightmanData_iff q,
   not_wightmanVacuumUnique_z2FreeWightmanData
     (wightmanTranslationInvariant_of_poincare
       trivialRep (momentPoincareCovariant z2FreeCoeff))⟩

noncomputable def vladimirovSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    WightmanHilbert WData :=
  (∫ x : Fin n → Fin 4 → ℝ, f x) •
    wightmanBasis WData (wightmanBaseConfig n α)

@[simp]
lemma vladimirovSchwartzVec_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (n : ℕ) (α : Fin n → ι) :
    vladimirovSchwartzVec WData n α 0 = 0 := by
  unfold vladimirovSchwartzVec
  change (∫ x : Fin n → Fin 4 → ℝ, (0 : ℂ)) •
      wightmanBasis WData (wightmanBaseConfig n α) = 0
  rw [MeasureTheory.integral_zero, zero_smul]

lemma vladimirovSchwartzVec_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vladimirovSchwartzVec WData n α (f + g) =
      vladimirovSchwartzVec WData n α f +
        vladimirovSchwartzVec WData n α g := by
  unfold vladimirovSchwartzVec
  change (∫ x : Fin n → Fin 4 → ℝ, f x + g x) •
      wightmanBasis WData (wightmanBaseConfig n α) = _
  rw [MeasureTheory.integral_add f.integrable g.integrable, add_smul]

lemma vladimirovSchwartzVec_smul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (n : ℕ) (α : Fin n → ι) (c : ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vladimirovSchwartzVec WData n α (c • f) =
      c • vladimirovSchwartzVec WData n α f := by
  unfold vladimirovSchwartzVec
  change (∫ x : Fin n → Fin 4 → ℝ, c * f x) •
      wightmanBasis WData (wightmanBaseConfig n α) = _
  rw [MeasureTheory.integral_const_mul, mul_smul]

@[simp]
lemma vladimirovSchwartzVec_schwartzDiagTranslateN
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (n : ℕ) (α : Fin n → ι)
    (a : Fin 4 → ℝ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vladimirovSchwartzVec WData n α (schwartzDiagTranslateN n a f) =
      vladimirovSchwartzVec WData n α f := by
  unfold vladimirovSchwartzVec
  rw [integral_schwartzDiagTranslateN]

theorem wightmanTranslate_vladimirovSchwartzVec_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (htrans : WightmanTranslationInvariant WData.W)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    wightmanTranslate WData htrans a (vladimirovSchwartzVec WData n α f) =
      vladimirovSchwartzVec WData n α (schwartzDiagTranslateN n a f) := by
  rw [vladimirovSchwartzVec_schwartzDiagTranslateN,
      wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
        WData hspec htrans a,
      ContinuousLinearMap.id_apply]

theorem vladimirovSchwartzVec_eq_wightmanBasis_of_osData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : WightmanConfig ι) :
    vladimirovSchwartzVec (wightmanPositiveDataOfOSData D W hspec h_schw)
        A.1 A.2.1 A.2.2.val =
      wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw) A :=
  (wightmanBasis_eq_integral_smul_wightmanBaseConfig D W hspec h_schw A).symm

theorem inner_vladimirovSchwartzVec_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ⟪vladimirovSchwartzVec WData j α f,
      vladimirovSchwartzVec WData k α' g⟫_ℂ =
    star (∫ y : Fin j → Fin 4 → ℝ, f y) *
      (∫ z : Fin k → Fin 4 → ℝ, g z) *
      vladimirovKernel S WData.W j k α α' := by
  unfold vladimirovSchwartzVec
  rw [inner_smul_left, inner_smul_right, inner_wightmanBasis,
      wightmanKernel_eq_vladimirovKernel_mul_integral S hspec
        (wightmanBaseConfig j α) (wightmanBaseConfig k α'),
      integral_wightmanBaseConfig, integral_wightmanBaseConfig,
      star_one, one_mul, one_mul, ← Complex.star_def, mul_assoc]
  rfl

theorem inner_vladimirovSchwartzVec_eq_wightman_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (h : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hh : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      h x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i))) :
    ⟪vladimirovSchwartzVec WData j α f,
      vladimirovSchwartzVec WData k α' g⟫_ℂ =
    ∑ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) *
        WData.W (j + k) (Fin.append (β ∘ Fin.rev) α') h := by
  rw [inner_vladimirovSchwartzVec_of_zeroMomentumSpectrumCondition
      WData hspec j k α α' f g]
  unfold vladimirovKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have hh_eq :
      (fun x : Fin (j + k) → Fin 4 → ℝ => h x) =
      fun x =>
        ((fun y => (starRingEnd ℂ) (f y))
          (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        ((fun z => g z) (fun i => x (Fin.natAdd j i))) := by
    ext x
    exact hh x
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec (j + k)
      (Fin.append (β ∘ Fin.rev) α') h,
      hh_eq,
      integral_split_rev_mul j k
        (fun y => (starRingEnd ℂ) (f y)) (fun z => g z),
      integral_conj, ← Complex.star_def]
  change (star (∫ y : Fin j → Fin 4 → ℝ, f y) *
      ∫ z : Fin k → Fin 4 → ℝ, g z) *
      ((∏ i : Fin j, S.C (α i) (β i)) *
        vladimirov_H WData.W (j + k) (osConcatIdx j k β α') 0) =
    (∏ i : Fin j, S.C (α i) (β i)) *
      (vladimirov_H WData.W (j + k) (osConcatIdx j k β α') 0 *
        (star (∫ y : Fin j → Fin 4 → ℝ, f y) *
          ∫ z : Fin k → Fin 4 → ℝ, g z))
  ring

noncomputable def vladimirovBorchersSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (N : ℕ)
    (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    WightmanHilbert WData :=
  ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
    vladimirovSchwartzVec WData j α (F j α)

theorem inner_vladimirovBorchersSchwartzVec_eq_wightmanSesquilinear
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (N : ℕ)
    (F F' : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F' k α' (fun i => x (Fin.natAdd j i))) :
    ⟪vladimirovBorchersSchwartzVec WData N F,
      vladimirovBorchersSchwartzVec WData N F'⟫_ℂ =
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          WData.W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α') := by
  unfold vladimirovBorchersSchwartzVec
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_inner]
  have h_comm :
      (∑ α : Fin j → ι,
        ⟪vladimirovSchwartzVec WData j α (F j α),
          ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
            vladimirovSchwartzVec WData k α' (F' k α')⟫_ℂ) =
      ∑ k ∈ Finset.range (N + 1), ∑ α : Fin j → ι, ∑ α' : Fin k → ι,
        ⟪vladimirovSchwartzVec WData j α (F j α),
          vladimirovSchwartzVec WData k α' (F' k α')⟫_ℂ := by
    have h_inner : ∀ α : Fin j → ι,
        ⟪vladimirovSchwartzVec WData j α (F j α),
          ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
            vladimirovSchwartzVec WData k α' (F' k α')⟫_ℂ =
        ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
          ⟪vladimirovSchwartzVec WData j α (F j α),
            vladimirovSchwartzVec WData k α' (F' k α')⟫_ℂ := by
      intro α
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun k _ => inner_sum _ _ _)
    simp_rw [h_inner]
    exact Finset.sum_comm
  rw [h_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun α _ => ?_)
  refine Finset.sum_congr rfl (fun α' _ => ?_)
  exact inner_vladimirovSchwartzVec_eq_wightman_of_zeroMomentumSpectrumCondition
    WData hspec j k α α' (F j α) (F' k α') (G j k α α') (hG j k α α')

noncomputable def fourMomentumEvenSchwartzTerm (q : Fin 4 → ℝ) (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : ℂ :=
  if n % 2 = 0 then minkowskiFourier f (alternatingMomentum n q) else 0

noncomputable def fourMomentumOddSchwartzTerm (q : Fin 4 → ℝ) (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : ℂ :=
  if n % 2 = 1 then minkowskiFourier f (-alternatingMomentum n q) else 0

@[simp]
lemma fourMomentumEvenSchwartzTerm_compact (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    fourMomentumEvenSchwartzTerm q A.1 A.2.2.val =
      fourMomentumEvenWightmanTerm q A := rfl

@[simp]
lemma fourMomentumOddSchwartzTerm_compact (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    fourMomentumOddSchwartzTerm q A.1 A.2.2.val =
      fourMomentumOddWightmanTerm q A := rfl

lemma minkowskiFourier_add_n (n : ℕ)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (f + g) p =
      minkowskiFourier f p + minkowskiFourier g p := by
  rw [← minkowskiFourierEvalTD_apply, ← minkowskiFourierEvalTD_apply,
      ← minkowskiFourierEvalTD_apply, map_add]

lemma minkowskiFourier_smul_n (n : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (c • f) p = c * minkowskiFourier f p := by
  rw [← minkowskiFourierEvalTD_apply, ← minkowskiFourierEvalTD_apply,
      map_smul, smul_eq_mul]

@[simp]
lemma minkowskiFourier_zero_n (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (0 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) p = 0 := by
  rw [← minkowskiFourierEvalTD_apply, map_zero]

lemma fourMomentumEvenSchwartzTerm_add (q : Fin 4 → ℝ) (n : ℕ)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumEvenSchwartzTerm q n (f + g) =
      fourMomentumEvenSchwartzTerm q n f +
        fourMomentumEvenSchwartzTerm q n g := by
  unfold fourMomentumEvenSchwartzTerm
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, minkowskiFourier_add_n]
  · simp [hn]

lemma fourMomentumOddSchwartzTerm_add (q : Fin 4 → ℝ) (n : ℕ)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumOddSchwartzTerm q n (f + g) =
      fourMomentumOddSchwartzTerm q n f +
        fourMomentumOddSchwartzTerm q n g := by
  unfold fourMomentumOddSchwartzTerm
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, minkowskiFourier_add_n]
  · simp [hn]

lemma fourMomentumEvenSchwartzTerm_smul (q : Fin 4 → ℝ) (n : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumEvenSchwartzTerm q n (c • f) =
      c * fourMomentumEvenSchwartzTerm q n f := by
  unfold fourMomentumEvenSchwartzTerm
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_smul_n]
  · simp [hn]

lemma fourMomentumOddSchwartzTerm_smul (q : Fin 4 → ℝ) (n : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumOddSchwartzTerm q n (c • f) =
      c * fourMomentumOddSchwartzTerm q n f := by
  unfold fourMomentumOddSchwartzTerm
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_smul_n]
  · simp [hn]

@[simp]
lemma fourMomentumEvenSchwartzTerm_translate (q a : Fin 4 → ℝ) (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumEvenSchwartzTerm q n (schwartzDiagTranslateN n a f) =
      fourMomentumEvenSchwartzTerm q n f := by
  unfold fourMomentumEvenSchwartzTerm
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_schwartzDiagTranslateN,
        sum_alternatingMomentum_of_even n hn q]
    have h0 : minkowskiInner 0 a = 0 := by
      simp [minkowskiInner_explicit]
    rw [h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  · rw [ite_eq_right hn, ite_eq_right hn]

@[simp]
lemma fourMomentumOddSchwartzTerm_translate (q a : Fin 4 → ℝ) (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumOddSchwartzTerm q n (schwartzDiagTranslateN n a f) =
      Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) *
        fourMomentumOddSchwartzTerm q n f := by
  unfold fourMomentumOddSchwartzTerm
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_schwartzDiagTranslateN,
        sum_neg_alternatingMomentum_of_odd n hn q]
    congr 2
    have h_neg : minkowskiInner (-q) a = -minkowskiInner q a := by
      simp [minkowskiInner_explicit]
      ring
    rw [h_neg, Complex.ofReal_neg, mul_neg, neg_neg]
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

noncomputable def fourMomentumSchwartzVec (q : Fin 4 → ℝ) (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    WightmanHilbert (fourMomentumWightmanData q) :=
  fourMomentumEvenSchwartzTerm q n f •
    wightmanVacuum (fourMomentumWightmanData q) +
  fourMomentumOddSchwartzTerm q n f •
    fourMomentumWightmanOneParticle q

@[simp]
theorem fourMomentumSchwartzVec_compact (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    fourMomentumSchwartzVec q A.1 A.2.2.val =
      wightmanBasis (fourMomentumWightmanData q) A :=
  (wightmanBasis_fourMomentumWightmanData_eq q A).symm

theorem fourMomentumSchwartzVec_add (q : Fin 4 → ℝ) (n : ℕ)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumSchwartzVec q n (f + g) =
      fourMomentumSchwartzVec q n f + fourMomentumSchwartzVec q n g := by
  unfold fourMomentumSchwartzVec
  rw [fourMomentumEvenSchwartzTerm_add, fourMomentumOddSchwartzTerm_add,
      add_smul, add_smul]
  abel

theorem fourMomentumSchwartzVec_smul (q : Fin 4 → ℝ) (n : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumSchwartzVec q n (c • f) =
      c • fourMomentumSchwartzVec q n f := by
  unfold fourMomentumSchwartzVec
  rw [fourMomentumEvenSchwartzTerm_smul, fourMomentumOddSchwartzTerm_smul,
      smul_add, mul_smul, mul_smul]

@[simp]
theorem inner_wightmanVacuum_fourMomentumSchwartzVec (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ⟪wightmanVacuum (fourMomentumWightmanData q),
      fourMomentumSchwartzVec q n f⟫_ℂ =
    fourMomentumW q n α f := by
  unfold fourMomentumSchwartzVec
  rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_wightmanVacuum_fourMomentumWightmanData_self,
      inner_wightmanVacuum_fourMomentumWightmanOneParticle,
      mul_one, mul_zero, add_zero, fourMomentumW_apply]
  rfl

@[simp]
theorem inner_fourMomentumWightmanOneParticle_fourMomentumSchwartzVec
    (q : Fin 4 → ℝ) (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ⟪fourMomentumWightmanOneParticle q,
      fourMomentumSchwartzVec q n f⟫_ℂ =
    fourMomentumOddSchwartzTerm q n f := by
  unfold fourMomentumSchwartzVec
  rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_fourMomentumWightmanOneParticle_wightmanVacuum,
      inner_fourMomentumWightmanOneParticle_self,
      mul_zero, mul_one, zero_add]

theorem inner_fourMomentumSchwartzVec_eq (q : Fin 4 → ℝ) (j k : ℕ)
    (fj : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (fk : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ⟪fourMomentumSchwartzVec q j fj, fourMomentumSchwartzVec q k fk⟫_ℂ =
      star (fourMomentumEvenSchwartzTerm q j fj) *
        fourMomentumEvenSchwartzTerm q k fk +
      star (fourMomentumOddSchwartzTerm q j fj) *
        fourMomentumOddSchwartzTerm q k fk := by
  unfold fourMomentumSchwartzVec
  rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_wightmanVacuum_fourMomentumWightmanData_self,
      inner_wightmanVacuum_fourMomentumWightmanOneParticle,
      inner_fourMomentumWightmanOneParticle_wightmanVacuum,
      inner_fourMomentumWightmanOneParticle_self, ← Complex.star_def]
  simp only [mul_one, mul_zero, add_zero, zero_add]

theorem inner_fourMomentumSchwartzVec_eq_fourMomentumW (q : Fin 4 → ℝ)
    (j k : ℕ)
    (fj : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (fk : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hg : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      g x = (starRingEnd ℂ) (fj (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        fk (fun i => x (Fin.natAdd j i)))
    (α : Fin (j + k) → Unit) :
    ⟪fourMomentumSchwartzVec q j fj, fourMomentumSchwartzVec q k fk⟫_ℂ =
      fourMomentumW q (j + k) α g := by
  rw [inner_fourMomentumSchwartzVec_eq,
      fourMomentumW_apply_split_rev_mul q j k fj fk g hg α]
  unfold fourMomentumEvenSchwartzTerm fourMomentumOddSchwartzTerm
  by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · have hj1 : j % 2 = 1 := by omega
    have hk1 : k % 2 = 1 := by omega
    simp [hj1, hk1]

theorem wightmanTranslate_fourMomentumSchwartzVec (q a : Fin 4 → ℝ)
    (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    wightmanTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) a
      (fourMomentumSchwartzVec q n f) =
    fourMomentumSchwartzVec q n (schwartzDiagTranslateN n a f) := by
  let htransW : WightmanTranslationInvariant (fourMomentumWightmanData q).W :=
    fourMomentumW_wightmanTranslationInvariant q
  have h1 := wightmanTranslate_fourMomentumWightmanOneParticle q a
  change wightmanTranslate (fourMomentumWightmanData q) htransW a _ = _ at h1
  change wightmanTranslate (fourMomentumWightmanData q) htransW a _ = _
  unfold fourMomentumSchwartzVec
  rw [map_add, map_smul, map_smul, wightmanTranslate_vacuum, h1,
      fourMomentumEvenSchwartzTerm_translate,
      fourMomentumOddSchwartzTerm_translate,
      smul_smul, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
def compactSchwartzStarFun (j : ℕ) (f : CompactSchwartz j)
    (x : Fin j → Fin 4 → ℝ) : ℂ :=
  (starRingEnd ℂ) (f.val (fun i => x (Fin.rev i)))

omit [Fintype ι] [DecidableEq ι] in
lemma compactSchwartzStarFun_contDiff (j : ℕ) (f : CompactSchwartz j) :
    ContDiff ℝ (⊤ : ℕ∞) (compactSchwartzStarFun j f) := by
  have h_rev : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin j → Fin 4 → ℝ => (fun i : Fin j => x (Fin.rev i))) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => Fin 4 → ℝ) (Fin.rev i))
  exact Complex.conjCLE.contDiff.comp (f.val.smooth'.comp h_rev)

omit [Fintype ι] [DecidableEq ι] in
lemma compactSchwartzStarFun_hasCompactSupport (j : ℕ)
    (f : CompactSchwartz j) :
    HasCompactSupport (compactSchwartzStarFun j f) := by
  have h_cont : Continuous
      (fun y : Fin j → Fin 4 → ℝ => (fun i : Fin j => y (Fin.rev i))) :=
    continuous_pi (fun i => continuous_apply (Fin.rev i))
  refine HasCompactSupport.of_support_subset_isCompact
    (f.property.isCompact.image h_cont) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have h_ne : f.val (fun i => x (Fin.rev i)) ≠ 0 := by
    intro h0
    apply hx
    simp [compactSchwartzStarFun, h0]
  refine ⟨fun i => x (Fin.rev i), subset_tsupport _ h_ne, ?_⟩
  ext i μ
  change x (Fin.rev (Fin.rev i)) μ = x i μ
  rw [Fin.rev_rev]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def compactSchwartzStar (j : ℕ) (f : CompactSchwartz j) :
    CompactSchwartz j :=
  ⟨(compactSchwartzStarFun_hasCompactSupport j f).toSchwartzMap
      (compactSchwartzStarFun_contDiff j f),
   compactSchwartzStarFun_hasCompactSupport j f⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzStar_apply (j : ℕ) (f : CompactSchwartz j)
    (x : Fin j → Fin 4 → ℝ) :
    (compactSchwartzStar j f).val x =
      (starRingEnd ℂ) (f.val (fun i => x (Fin.rev i))) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzStar_star (j : ℕ) (f : CompactSchwartz j) :
    compactSchwartzStar j (compactSchwartzStar j f) = f := by
  apply Subtype.ext
  ext x
  simp only [compactSchwartzStar_apply, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Fin.rev_rev]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzStar_translate (j : ℕ) (a : Fin 4 → ℝ)
    (f : CompactSchwartz j) :
    compactSchwartzStar j (compactSchwartzTranslate j a f) =
      compactSchwartzTranslate j a (compactSchwartzStar j f) := by
  apply Subtype.ext
  ext x
  simp [compactSchwartzStar_apply]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzStar_lorentz (j : ℕ) (L : SL2C)
    (f : CompactSchwartz j) :
    compactSchwartzStar j (compactSchwartzLorentz j L f) =
      compactSchwartzLorentz j L (compactSchwartzStar j f) := by
  apply Subtype.ext
  ext x
  simp [compactSchwartzStar_apply, schwartzLorentzCLM_apply]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def compactSchwartzTensor (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    CompactSchwartz (j + k) :=
  ⟨wightmanConcatSchwartz j k (compactSchwartzStar j f) g,
   wightmanConcatFun_hasCompactSupport j k (compactSchwartzStar j f) g⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTensor_apply (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    (compactSchwartzTensor j k f g).val x =
      f.val (fun i => x (Fin.castAdd k i)) *
        g.val (fun i => x (Fin.natAdd j i)) := by
  change wightmanConcatSchwartz j k (compactSchwartzStar j f) g x = _
  simp only [wightmanConcatSchwartz_apply, compactSchwartzStar_apply,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.rev_rev]

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConcatSchwartz_eq_compactSchwartzTensor_star (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k f g =
      (compactSchwartzTensor j k (compactSchwartzStar j f) g).val := by
  ext x
  simp [wightmanConcatSchwartz_apply, compactSchwartzTensor_apply]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_compactSchwartzStar (j : ℕ) (f : CompactSchwartz j) :
    (∫ x : Fin j → Fin 4 → ℝ, (compactSchwartzStar j f).val x) =
      star (∫ x : Fin j → Fin 4 → ℝ, f.val x) := by
  change (∫ x : Fin j → Fin 4 → ℝ,
      (starRingEnd ℂ) (f.val (fun i => x (Fin.rev i)))) = _
  rw [integral_conj, integral_comp_rev, ← Complex.star_def]

omit [Fintype ι] [DecidableEq ι] in
lemma integral_compactSchwartzTensor (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    (∫ x : Fin (j + k) → Fin 4 → ℝ, (compactSchwartzTensor j k f g).val x) =
      (∫ y : Fin j → Fin 4 → ℝ, f.val y) *
        (∫ z : Fin k → Fin 4 → ℝ, g.val z) := by
  change (∫ x : Fin (j + k) → Fin 4 → ℝ,
      wightmanConcatSchwartz j k (compactSchwartzStar j f) g x) = _
  rw [integral_wightmanConcatSchwartz, integral_compactSchwartzStar, star_star]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTensor_translate (j k : ℕ) (a : Fin 4 → ℝ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    compactSchwartzTensor j k
      (compactSchwartzTranslate j a f) (compactSchwartzTranslate k a g) =
      compactSchwartzTranslate (j + k) a (compactSchwartzTensor j k f g) := by
  apply Subtype.ext
  ext x
  simp [compactSchwartzTensor_apply]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTensor_lorentz (j k : ℕ) (L : SL2C)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    compactSchwartzTensor j k
      (compactSchwartzLorentz j L f) (compactSchwartzLorentz k L g) =
      compactSchwartzLorentz (j + k) L (compactSchwartzTensor j k f g) := by
  apply Subtype.ext
  ext x
  simp [compactSchwartzTensor_apply, schwartzLorentzCLM_apply]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wightmanConfigMul (A B : WightmanConfig ι) :
    WightmanConfig ι :=
  ⟨A.1 + B.1, (Fin.append A.2.1 B.2.1,
    compactSchwartzTensor A.1 B.1 A.2.2 B.2.2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigMul_fst (A B : WightmanConfig ι) :
    (wightmanConfigMul A B).1 = A.1 + B.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigMul_snd_fst (A B : WightmanConfig ι) :
    (wightmanConfigMul A B).2.1 = Fin.append A.2.1 B.2.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigMul_snd_snd (A B : WightmanConfig ι) :
    (wightmanConfigMul A B).2.2 =
      compactSchwartzTensor A.1 B.1 A.2.2 B.2.2 := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma integral_wightmanConfigMul (A B : WightmanConfig ι) :
    (∫ x : Fin (wightmanConfigMul A B).1 → Fin 4 → ℝ,
      (wightmanConfigMul A B).2.2.val x) =
    (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
      (∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z) :=
  integral_compactSchwartzTensor A.1 B.1 A.2.2 B.2.2

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigTranslate_wightmanConfigMul (a : Fin 4 → ℝ)
    (A B : WightmanConfig ι) :
    wightmanConfigTranslate a (wightmanConfigMul A B) =
      wightmanConfigMul (wightmanConfigTranslate a A)
        (wightmanConfigTranslate a B) := by
  unfold wightmanConfigTranslate wightmanConfigMul
  dsimp only
  rw [compactSchwartzTensor_translate]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigLorentz_wightmanConfigMul (L : SL2C)
    (A B : WightmanConfig ι) :
    wightmanConfigLorentz L (wightmanConfigMul A B) =
      wightmanConfigMul (wightmanConfigLorentz L A)
        (wightmanConfigLorentz L B) := by
  unfold wightmanConfigLorentz wightmanConfigMul
  dsimp only
  rw [compactSchwartzTensor_lorentz]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wightmanSingleFieldConfig (α : ι)
    (f : CompactSchwartz 1) : WightmanConfig ι :=
  ⟨1, (fun _ => α, f)⟩

noncomputable def wightmanFieldLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  wightmanLiftConfigMap WData (wightmanConfigMul A)

noncomputable def wightmanSingleFieldLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (α : ι) (f : CompactSchwartz 1) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  wightmanFieldLM WData (wightmanSingleFieldConfig α f)

@[simp]
lemma wightmanFieldLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : WightmanConfig ι) :
    wightmanFieldLM WData A (wightmanBasisPre WData B) =
      wightmanBasisPre WData (wightmanConfigMul A B) :=
  wightmanLiftConfigMap_wightmanBasisPre WData (wightmanConfigMul A) B

@[simp]
lemma wightmanFieldLM_wightmanVacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    wightmanFieldLM WData A (wightmanVacuumPre WData) =
      wightmanBasisPre WData (wightmanConfigMul A (wightmanVacuumConfig ι)) :=
  wightmanFieldLM_wightmanBasisPre WData A (wightmanVacuumConfig ι)

@[simp]
lemma wightmanSingleFieldLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (α : ι) (f : CompactSchwartz 1)
    (B : WightmanConfig ι) :
    wightmanSingleFieldLM WData α f (wightmanBasisPre WData B) =
      wightmanBasisPre WData
        (wightmanConfigMul (wightmanSingleFieldConfig α f) B) :=
  wightmanFieldLM_wightmanBasisPre WData (wightmanSingleFieldConfig α f) B

theorem wightmanTranslateLM_wightmanFieldLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ)
    (A : WightmanConfig ι) (Ψ : WightmanPreHilbertSpace WData) :
    wightmanTranslateLM WData a (wightmanFieldLM WData A Ψ) =
      wightmanFieldLM WData (wightmanConfigTranslate a A)
        (wightmanTranslateLM WData a Ψ) := by
  unfold wightmanTranslateLM wightmanFieldLM
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← wightmanLiftConfigMap_comp, ← wightmanLiftConfigMap_comp]
  congr 2

theorem wightmanScalarLorentzLM_wightmanFieldLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (L : SL2C)
    (A : WightmanConfig ι) (Ψ : WightmanPreHilbertSpace WData) :
    wightmanScalarLorentzLM WData L (wightmanFieldLM WData A Ψ) =
      wightmanFieldLM WData (wightmanConfigLorentz L A)
        (wightmanScalarLorentzLM WData L Ψ) := by
  unfold wightmanScalarLorentzLM wightmanFieldLM
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← wightmanLiftConfigMap_comp, ← wightmanLiftConfigMap_comp]
  congr 2

theorem wightmanTranslateLM_wightmanScalarLorentzLM_wightmanFieldLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ) (L : SL2C)
    (A : WightmanConfig ι) (Ψ : WightmanPreHilbertSpace WData) :
    wightmanTranslateLM WData a
      (wightmanScalarLorentzLM WData L (wightmanFieldLM WData A Ψ)) =
    wightmanFieldLM WData
      (wightmanConfigTranslate a (wightmanConfigLorentz L A))
      (wightmanTranslateLM WData a
        (wightmanScalarLorentzLM WData L Ψ)) := by
  rw [wightmanScalarLorentzLM_wightmanFieldLM,
      wightmanTranslateLM_wightmanFieldLM]

theorem wightmanBasis_wightmanConfigMul_of_osData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A B : WightmanConfig ι) :
    wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
        (wightmanConfigMul A B) =
      ((∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
        (∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z)) •
        wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
          (wightmanBaseConfig (A.1 + B.1) (Fin.append A.2.1 B.2.1)) := by
  rw [wightmanBasis_eq_integral_smul_wightmanBaseConfig,
      integral_wightmanConfigMul]
  rfl

theorem toWightmanHilbert_wightmanFieldLM_wightmanVacuumPre_of_osData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : WightmanConfig ι) :
    toWightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw)
        (wightmanFieldLM (wightmanPositiveDataOfOSData D W hspec h_schw) A
          (wightmanVacuumPre (wightmanPositiveDataOfOSData D W hspec h_schw))) =
      (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
        wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
          (wightmanBaseConfig (A.1 + 0)
            (Fin.append A.2.1 (wightmanVacuumConfig ι).2.1)) := by
  rw [wightmanFieldLM_wightmanVacuumPre]
  change wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
      (wightmanConfigMul A (wightmanVacuumConfig ι)) = _
  rw [wightmanBasis_wightmanConfigMul_of_osData,
      integral_wightmanVacuumConfig, mul_one]
  rfl

noncomputable def wightmanCyclicSubmodule
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    Submodule ℂ (WightmanHilbert WData) :=
  Submodule.span ℂ (Set.range (wightmanBasis WData))

def WightmanVacuumCyclic
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) : Prop :=
  Dense (wightmanCyclicSubmodule WData : Set (WightmanHilbert WData))

lemma wightmanBasis_mem_wightmanCyclicSubmodule
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    wightmanBasis WData A ∈ wightmanCyclicSubmodule WData :=
  Submodule.subset_span (Set.mem_range_self A)

lemma wightmanVacuum_mem_wightmanCyclicSubmodule
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanVacuum WData ∈ wightmanCyclicSubmodule WData :=
  wightmanBasis_mem_wightmanCyclicSubmodule WData (wightmanVacuumConfig ι)

lemma toWightmanHilbert_mem_wightmanCyclicSubmodule
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (Ψ : WightmanPreHilbertSpace WData) :
    toWightmanHilbert WData Ψ ∈ wightmanCyclicSubmodule WData := by
  have h_expand : toWightmanHilbert WData Ψ =
      ∑ A ∈ Ψ.toFinsupp.support,
        Ψ.toFinsupp A • wightmanBasis WData A := by
    conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
  rw [h_expand]
  exact Submodule.sum_mem (wightmanCyclicSubmodule WData) (fun A _ =>
    Submodule.smul_mem (wightmanCyclicSubmodule WData) (Ψ.toFinsupp A)
      (wightmanBasis_mem_wightmanCyclicSubmodule WData A))

theorem wightmanVacuumCyclic
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    WightmanVacuumCyclic WData := by
  unfold WightmanVacuumCyclic
  have h_dense : DenseRange (toWightmanHilbert WData) :=
    UniformSpace.Completion.denseRange_coe
  refine Dense.mono ?_ h_dense
  rintro x ⟨Ψ, rfl⟩
  exact toWightmanHilbert_mem_wightmanCyclicSubmodule WData Ψ

theorem eq_zero_of_inner_wightmanBasis_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    {Φ : WightmanHilbert WData}
    (horth : ∀ A : WightmanConfig ι, ⟪wightmanBasis WData A, Φ⟫_ℂ = 0) :
    Φ = 0 := by
  have h_pre : ∀ Ψ : WightmanPreHilbertSpace WData,
      ⟪toWightmanHilbert WData Ψ, Φ⟫_ℂ = 0 := by
    intro Ψ
    have h_expand : toWightmanHilbert WData Ψ =
        ∑ A ∈ Ψ.toFinsupp.support,
          Ψ.toFinsupp A • wightmanBasis WData A := by
      conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
    rw [h_expand, sum_inner]
    refine Finset.sum_eq_zero (fun A _ => ?_)
    rw [inner_smul_left, horth A, mul_zero]
  have h_all : ∀ x : WightmanHilbert WData, ⟪x, Φ⟫_ℂ = 0 := by
    intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih Ψ => exact h_pre Ψ
  exact inner_self_eq_zero.mp (h_all Φ)

theorem eq_of_inner_wightmanBasis_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    {Φ₁ Φ₂ : WightmanHilbert WData}
    (h : ∀ A : WightmanConfig ι,
      ⟪wightmanBasis WData A, Φ₁⟫_ℂ = ⟪wightmanBasis WData A, Φ₂⟫_ℂ) :
    Φ₁ = Φ₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_wightmanBasis_eq_zero WData (fun A => ?_)
  rw [inner_sub_right, h A, sub_self]

theorem phase4_wightman_field_cyclicity_master
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (q : Fin 4 → ℝ) :
    WightmanVacuumCyclic WData ∧
    (∀ (Φ : WightmanHilbert WData),
      (∀ A : WightmanConfig ι, ⟪wightmanBasis WData A, Φ⟫_ℂ = 0) → Φ = 0) ∧
    (∀ (a : Fin 4 → ℝ) (A : WightmanConfig ι)
      (Ψ : WightmanPreHilbertSpace WData),
      wightmanTranslateLM WData a (wightmanFieldLM WData A Ψ) =
        wightmanFieldLM WData (wightmanConfigTranslate a A)
          (wightmanTranslateLM WData a Ψ)) ∧
    (∀ (L : SL2C) (A : WightmanConfig ι)
      (Ψ : WightmanPreHilbertSpace WData),
      wightmanScalarLorentzLM WData L (wightmanFieldLM WData A Ψ) =
        wightmanFieldLM WData (wightmanConfigLorentz L A)
          (wightmanScalarLorentzLM WData L Ψ)) ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      ⟪wightmanVacuum (fourMomentumWightmanData q),
        fourMomentumSchwartzVec q n f⟫_ℂ =
      fourMomentumW q n α f) ∧
    (∀ (a : Fin 4 → ℝ) (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      wightmanTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) a
        (fourMomentumSchwartzVec q n f) =
      fourMomentumSchwartzVec q n (schwartzDiagTranslateN n a f)) :=
  ⟨wightmanVacuumCyclic WData,
   fun _ => eq_zero_of_inner_wightmanBasis_eq_zero WData,
   wightmanTranslateLM_wightmanFieldLM WData,
   wightmanScalarLorentzLM_wightmanFieldLM WData,
   inner_wightmanVacuum_fourMomentumSchwartzVec q,
   fun a n f => wightmanTranslate_fourMomentumSchwartzVec q a n f⟩

omit [Fintype ι] [DecidableEq ι] in
theorem minkowskiInner_nonneg_of_mem_closure_forward_light_cone
    {q v : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone)
    (hv : v ∈ forward_light_cone) :
    0 ≤ minkowskiInner q v := by
  have h_bound := minkowskiInner_ge_coneGap_closure v q hq
  have h_gap := coneGap_pos v hv
  have hq0 : 0 ≤ q 0 := (closure_forward_light_cone_subset hq).1
  have h_prod : 0 ≤ coneGap v * q 0 := mul_nonneg (le_of_lt h_gap) hq0
  exact h_prod.trans h_bound

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wightmanComplexTranslatePhase
    (q a v : Fin 4 → ℝ) : ℂ :=
  Complex.exp
    (Complex.I * ((minkowskiInner q a : ℝ) : ℂ) -
      ((minkowskiInner q v : ℝ) : ℂ))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma norm_wightmanComplexTranslatePhase (q a v : Fin 4 → ℝ) :
    ‖wightmanComplexTranslatePhase q a v‖ =
      Real.exp (-minkowskiInner q v) := by
  unfold wightmanComplexTranslatePhase
  rw [Complex.norm_exp]
  congr 1
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem norm_wightmanComplexTranslatePhase_le_one_iff
    (q a v : Fin 4 → ℝ) :
    ‖wightmanComplexTranslatePhase q a v‖ ≤ 1 ↔
      0 ≤ minkowskiInner q v := by
  rw [norm_wightmanComplexTranslatePhase, Real.exp_le_one_iff]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem norm_wightmanComplexTranslatePhase_le_one_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone)
    (a : Fin 4 → ℝ) {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    ‖wightmanComplexTranslatePhase q a v‖ ≤ 1 := by
  rw [norm_wightmanComplexTranslatePhase_le_one_iff]
  exact minkowskiInner_nonneg_of_mem_closure_forward_light_cone hq hv

def WightmanEigenstatePositiveEnergy
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) : Prop :=
  ∀ (p : Fin 4 → ℝ) (Ψ : WightmanHilbert WData),
    Ψ ≠ 0 →
    (∀ a : Fin 4 → ℝ,
      wightmanTranslate WData htrans a Ψ =
        Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ) →
    ∀ v ∈ forward_light_cone, 0 ≤ minkowskiInner p v

theorem wightmanEigenstate_timeEnergy_nonneg
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hposE : WightmanEigenstatePositiveEnergy WData htrans)
    {p : Fin 4 → ℝ} {Ψ : WightmanHilbert WData} (hΨ : Ψ ≠ 0)
    (heig : ∀ a : Fin 4 → ℝ,
      wightmanTranslate WData htrans a Ψ =
        Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ) :
    0 ≤ p 0 := by
  have h1 := hposE p Ψ hΨ heig (euclidTimeVec 1)
    timeUnitVec_mem_forward_light_cone
  have h_inner : minkowskiInner p (euclidTimeVec 1) = p 0 := by
    simp [minkowskiInner_explicit, euclidTimeVec]
  rwa [h_inner] at h1

theorem wightmanEigenstate_eq_zero_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (htrans : WightmanTranslationInvariant WData.W)
    {p : Fin 4 → ℝ} {Ψ : WightmanHilbert WData} (hΨ : Ψ ≠ 0)
    (heig : ∀ a : Fin 4 → ℝ,
      wightmanTranslate WData htrans a Ψ =
        Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ) :
    p = 0 := by
  by_contra hp
  obtain ⟨a, ha⟩ := exists_minkowskiInner_eq_pi_of_ne_zero hp
  have h1 := heig a
  rw [wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
      WData hspec htrans a,
      ContinuousLinearMap.id_apply, ha] at h1
  have h_sub :
      (Complex.exp (Complex.I * (Real.pi : ℂ)) - 1) • Ψ = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  exact hΨ ((smul_eq_zero.mp h_sub).resolve_left exp_I_mul_pi_sub_one_ne_zero)

theorem wightmanEigenstatePositiveEnergy_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (htrans : WightmanTranslationInvariant WData.W) :
    WightmanEigenstatePositiveEnergy WData htrans := by
  intro p Ψ hΨ heig v _hv
  have hp0 :=
    wightmanEigenstate_eq_zero_of_zeroMomentumSpectrumCondition
      WData hspec htrans hΨ heig
  subst hp0
  simp [minkowskiInner_explicit]

theorem fourMomentumWightman_eigenstate_momentum_eq_zero_or_eq
    (q p : Fin 4 → ℝ) {Ψ : WightmanHilbert (fourMomentumWightmanData q)}
    (hΨ : Ψ ≠ 0)
    (heig : ∀ a : Fin 4 → ℝ,
      wightmanTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) a Ψ =
      Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ) :
    p = 0 ∨ p = q := by
  by_cases hc0 : ⟪wightmanVacuum (fourMomentumWightmanData q), Ψ⟫_ℂ = 0
  · have hc1 : ⟪fourMomentumWightmanOneParticle q, Ψ⟫_ℂ ≠ 0 := by
      intro hc1_zero
      apply hΨ
      rw [fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q Ψ,
          hc0, hc1_zero, zero_smul, zero_smul, add_zero]
    refine Or.inr ?_
    by_contra hpq
    have h_sub_ne : p - q ≠ 0 := sub_ne_zero.mpr hpq
    obtain ⟨a, ha⟩ := exists_minkowskiInner_eq_pi_of_ne_zero h_sub_ne
    have h_act :
        ⟪fourMomentumWightmanOneParticle q,
          wightmanTranslate (fourMomentumWightmanData q)
            (fourMomentumW_wightmanTranslationInvariant q) a Ψ⟫_ℂ =
        ⟪fourMomentumWightmanOneParticle q,
          Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ⟫_ℂ :=
      congrArg (fun x => ⟪fourMomentumWightmanOneParticle q, x⟫_ℂ) (heig a)
    rw [wightmanTranslate_fourMomentumWightmanData_apply,
        inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right,
        inner_fourMomentumWightmanOneParticle_wightmanVacuum,
        inner_fourMomentumWightmanOneParticle_self,
        mul_zero, mul_one, zero_add] at h_act
    have h_exp_q_ne :
        Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have h_diff_inner :
        minkowskiInner p a = Real.pi + minkowskiInner q a := by
      have h_sub_inner :
          minkowskiInner (p - q) a =
            minkowskiInner p a - minkowskiInner q a := by
        simp [minkowskiInner_explicit]
        ring
      linarith
    have h_exp_p :
        Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ)) *
          Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) := by
      rw [h_diff_inner, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [h_exp_p, inner_smul_right] at h_act
    have h_zero :
        (Complex.exp (Complex.I * (Real.pi : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) *
            ⟪fourMomentumWightmanOneParticle q, Ψ⟫_ℂ) = 0 := by
      linear_combination -h_act
    have h_prod_ne :
        Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) *
          ⟪fourMomentumWightmanOneParticle q, Ψ⟫_ℂ ≠ 0 :=
      mul_ne_zero h_exp_q_ne hc1
    exact h_prod_ne
      ((mul_eq_zero.mp h_zero).resolve_left exp_I_mul_pi_sub_one_ne_zero)
  · refine Or.inl ?_
    by_contra hp
    obtain ⟨a, ha⟩ := exists_minkowskiInner_eq_pi_of_ne_zero hp
    have h_act :
        ⟪wightmanVacuum (fourMomentumWightmanData q),
          wightmanTranslate (fourMomentumWightmanData q)
            (fourMomentumW_wightmanTranslationInvariant q) a Ψ⟫_ℂ =
        ⟪wightmanVacuum (fourMomentumWightmanData q),
          Complex.exp (Complex.I * ((minkowskiInner p a : ℝ) : ℂ)) • Ψ⟫_ℂ :=
      congrArg
        (fun x => ⟪wightmanVacuum (fourMomentumWightmanData q), x⟫_ℂ) (heig a)
    rw [wightmanTranslate_fourMomentumWightmanData_apply,
        inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right,
        inner_wightmanVacuum_fourMomentumWightmanData_self,
        inner_wightmanVacuum_fourMomentumWightmanOneParticle,
        mul_one, mul_zero, mul_zero, add_zero, ha,
        inner_smul_right] at h_act
    have h_zero :
        (Complex.exp (Complex.I * (Real.pi : ℂ)) - 1) *
          ⟪wightmanVacuum (fourMomentumWightmanData q), Ψ⟫_ℂ = 0 := by
      linear_combination -h_act
    exact hc0
      ((mul_eq_zero.mp h_zero).resolve_left exp_I_mul_pi_sub_one_ne_zero)

theorem wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_iff
    (q : Fin 4 → ℝ) :
    WightmanEigenstatePositiveEnergy (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔
      ∀ v ∈ forward_light_cone, 0 ≤ minkowskiInner q v := by
  refine ⟨fun hpos v hv => ?_, fun hq p Ψ hΨ heig v hv => ?_⟩
  · exact hpos q (fourMomentumWightmanOneParticle q)
      (fourMomentumWightmanOneParticle_ne_zero q)
      (wightmanTranslate_fourMomentumWightmanOneParticle q) v hv
  · rcases fourMomentumWightman_eigenstate_momentum_eq_zero_or_eq
      q p hΨ heig with rfl | rfl
    · simp [minkowskiInner_explicit]
    · exact hq v hv

theorem wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_of_mem_closure
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    WightmanEigenstatePositiveEnergy (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) := by
  rw [wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_iff]
  intro v hv
  exact minkowskiInner_nonneg_of_mem_closure_forward_light_cone hq hv

structure WightmanAxioms (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) where
  WData : WightmanPositiveData R S
  E : TubeExtension WData.W
  positivity : Positivity S WData.W
  poincare : PoincareCovariant R WData.W
  spectrum : ForwardConeSpectrumCondition WData.W
  weakLocality : WeakLocality η WData.W
  tube_covariant : TubeCovariant R E
  tube_pct : TubePCT η R E
  cyclic : WightmanVacuumCyclic WData

namespace WightmanAxioms

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ}

abbrev Hilbert (A : WightmanAxioms R S η) : Type _ :=
  WightmanHilbert A.WData

noncomputable def vacuum (A : WightmanAxioms R S η) : A.Hilbert :=
  wightmanVacuum A.WData

noncomputable def basis (A : WightmanAxioms R S η)
    (cfg : WightmanConfig ι) : A.Hilbert :=
  wightmanBasis A.WData cfg

theorem translationInvariant (A : WightmanAxioms R S η) :
    WightmanTranslationInvariant A.WData.W :=
  wightmanTranslationInvariant_of_poincare R A.poincare

noncomputable def translate (A : WightmanAxioms R S η) (a : Fin 4 → ℝ) :
    A.Hilbert →L[ℂ] A.Hilbert :=
  wightmanTranslate A.WData A.translationInvariant a

noncomputable def spatialTranslate (A : WightmanAxioms R S η)
    (a : Fin 3 → ℝ) : A.Hilbert →L[ℂ] A.Hilbert :=
  wightmanSpatialTranslate A.WData A.translationInvariant a

noncomputable def timeTranslate (A : WightmanAxioms R S η) (t : ℝ) :
    A.Hilbert →L[ℂ] A.Hilbert :=
  wightmanTimeTranslate A.WData A.translationInvariant t

@[simp]
theorem translate_zero (A : WightmanAxioms R S η) :
    A.translate 0 = ContinuousLinearMap.id ℂ A.Hilbert :=
  wightmanTranslate_zero A.WData A.translationInvariant

theorem translate_add (A : WightmanAxioms R S η) (a b : Fin 4 → ℝ) :
    A.translate (a + b) = (A.translate a).comp (A.translate b) :=
  wightmanTranslate_add A.WData A.translationInvariant a b

@[simp]
theorem translate_vacuum (A : WightmanAxioms R S η) (a : Fin 4 → ℝ) :
    A.translate a A.vacuum = A.vacuum :=
  wightmanTranslate_vacuum A.WData A.translationInvariant a

theorem inner_translate (A : WightmanAxioms R S η) (a : Fin 4 → ℝ)
    (x y : A.Hilbert) :
    ⟪A.translate a x, A.translate a y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_wightmanTranslate A.WData A.translationInvariant a x y

theorem norm_translate (A : WightmanAxioms R S η) (a : Fin 4 → ℝ)
    (x : A.Hilbert) :
    ‖A.translate a x‖ = ‖x‖ :=
  norm_wightmanTranslate A.WData A.translationInvariant a x

theorem complexCovariant (A : WightmanAxioms R S η) :
    ComplexCovariant R A.E :=
  complex_covariance_of_real R A.WData.W A.E A.tube_covariant

noncomputable def H_ext (A : WightmanAxioms R S η) :
    ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ :=
  spinor_H_ext R A.WData.W A.E

theorem H_ext_analytic (A : WightmanAxioms R S η) (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (A.H_ext n α) (extended_tube_n n) :=
  spinor_H_ext_analytic R A.WData.W A.E A.tube_covariant n α

theorem extendedTubeWeakLocality (A : WightmanAxioms R S η) :
    ExtendedTubeWeakLocality η A.H_ext :=
  extendedTubeWeakLocality_of_weakLocality R A.WData.W A.E
    A.tube_covariant A.weakLocality

theorem wightman_pct (A : WightmanAxioms R S η) :
    WightmanPCT η R A.WData.W :=
  wightman_pct_of_spectrumCondition R A.WData.W A.spectrum A.poincare A.weakLocality

theorem wrong_statistics_twoPoint_eq_zero (A : WightmanAxioms R S η)
    {ε : ℂ} (hε : R.HasSpinParity ε) (h_wrong : η ≠ ε)
    (β : Fin 2 → ι) :
    A.WData.W 2 β = 0 :=
  wrong_statistics_wightman_two_eq_zero S A.WData.W A.spectrum A.poincare
    A.positivity hε A.weakLocality h_wrong β

theorem spin_statistics (A : WightmanAxioms R S η)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ β : Fin 2 → ι, A.WData.W 2 β ≠ 0) :
    η = ε :=
  spin_statistics_of_spectrumCondition S A.WData.W A.spectrum A.poincare
    A.positivity hε A.weakLocality h_nondeg

theorem eq_zero_of_inner_basis_eq_zero (A : WightmanAxioms R S η)
    {Φ : A.Hilbert} (horth : ∀ cfg : WightmanConfig ι, ⟪A.basis cfg, Φ⟫_ℂ = 0) :
    Φ = 0 :=
  eq_zero_of_inner_wightmanBasis_eq_zero A.WData horth

theorem euclidExtendedTubePermLocality (A : WightmanAxioms R S η)
    (hloc : LocalCommutativity η A.WData.W) :
    EuclidExtendedTubePermLocality η A.H_ext :=
  euclidExtendedTubePermLocality_of_localCommutativity R A.WData.W A.E
    A.tube_covariant hloc

noncomputable def permutedSchwinger (A : WightmanAxioms R S η) : SchwingerFamily ι :=
  schwingerFromPermutedTube R A.WData.W η A.E

theorem permutedSchwinger_eq_schwingerFromTube_on_orderedEuclidN
    (A : WightmanAxioms R S η) (hη : η = 1 ∨ η = -1)
    (hloc : LocalCommutativity η A.WData.W)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    A.permutedSchwinger n α x = schwingerFromTube A.E n α x :=
  schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_of_localCommutativity
    R A.WData.W hη A.E A.tube_covariant hloc n α hx

theorem toFullEuclidOSAxioms (A : WightmanAxioms R S η)
    (hη : η = 1 ∨ η = -1) (htrans : TubeTranslationInvariant A.E)
    (hherm : TubeWickHermiticity S A.E)
    (hpos : OSReflectionPositive S (schwingerFromTube A.E))
    (hloc : LocalCommutativity η A.WData.W) :
    FullEuclidOSAxioms R S η A.permutedSchwinger :=
  schwingerFromPermutedTube_fullEuclidOSAxioms_of_localCommutativity
    R S A.WData.W hη A.E A.tube_covariant htrans hherm hpos hloc

end WightmanAxioms

theorem scalar_wightmanAxioms_spin_statistics {η : ℂ}
    (A : WightmanAxioms trivialRep trivialStarStructure η)
    (h_nondeg : ∃ β : Fin 2 → Unit, A.WData.W 2 β ≠ 0) :
    η = 1 :=
  A.spin_statistics trivialRep_spinParity h_nondeg

theorem vector_wightmanAxioms_spin_statistics {η : ℂ}
    (A : WightmanAxioms stdRep stdStarStructure η)
    (h_nondeg : ∃ β : Fin 2 → Fin 4, A.WData.W 2 β ≠ 0) :
    η = 1 :=
  A.spin_statistics stdRep_spinParity h_nondeg

theorem dirac_wightmanAxioms_spin_statistics {η : ℂ}
    (A : WightmanAxioms diracRep diracStarStructure η)
    (h_nondeg : ∃ β : Fin 2 → Fin 2 ⊕ Fin 2, A.WData.W 2 β ≠ 0) :
    η = -1 :=
  A.spin_statistics diracRep_spinParity h_nondeg

theorem spinorTensorBispinor_wightmanAxioms_spin_statistics (m₁ m₂ : ℕ) {η : ℂ}
    (A : WightmanAxioms
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
      (spinorTensorBispinorStarStructure m₁ m₂) η)
    (h_nondeg : ∃ β : Fin 2 → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)), A.WData.W 2 β ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) :=
  A.spin_statistics
    (directSumRep_spinParity (spinorTensorRep_spinParity m₁ m₂)
      (chiralSwapRep_spinParity (spinorTensorRep_spinParity m₁ m₂)))
    h_nondeg

structure WightmanAxiomsWithUniqueVacuum
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) extends
    WightmanAxioms R S η where
  vacuumNormalized : WightmanVacuumNormalized S WData.W
  cluster : ∀ a : Fin 4 → ℝ, a ≠ 0 → WightmanClusterAlong WData a
  vacuumUnique :
    WightmanVacuumUnique WData
      (wightmanTranslationInvariant_of_poincare R poincare)


end

end QFT
