import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.ForwardConeMeasure

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

theorem continuous_osDampedFieldCLM_uncurry {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (hdamped : OSDampedFieldBounded D) (α₀ : ι) (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun p : (Fin 3 → ℝ) × OSHilbert D =>
      osDampedFieldCLM D hdamped α₀ p.1 ε hε p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, v₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro δ hδ
  let A₀ := osDampedFieldCLM D hdamped α₀ 0 ε hε
  rcases Metric.tendsto_nhds_nhds.mp
      ((continuous_osDampedFieldCLM_apply D htrans hcont hdamped α₀ ε hε v₀).continuousAt
        (x := x₀))
      (δ / 2) (half_pos hδ) with ⟨r₁, hr₁, h_r₁⟩
  let r₂ : ℝ := (δ / 2) / (‖A₀‖ + 1)
  have hr₂ : 0 < r₂ := div_pos (half_pos hδ) (by positivity)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ⟨x_sp, v⟩ hp => ?_⟩
  have hx' : dist x_sp x₀ < r₁ :=
    (le_max_left (dist x_sp x₀) (dist v v₀)).trans_lt (lt_of_lt_of_le hp (min_le_left _ _))
  have hv' : dist v v₀ < r₂ :=
    (le_max_right (dist x_sp x₀) (dist v v₀)).trans_lt (lt_of_lt_of_le hp (min_le_right _ _))
  rw [dist_eq_norm] at hv' ⊢
  have h_split :
      osDampedFieldCLM D hdamped α₀ x_sp ε hε v - osDampedFieldCLM D hdamped α₀ x₀ ε hε v₀ =
      osDampedFieldCLM D hdamped α₀ x_sp ε hε (v - v₀) +
        (osDampedFieldCLM D hdamped α₀ x_sp ε hε v₀ -
          osDampedFieldCLM D hdamped α₀ x₀ ε hε v₀) := by
    rw [map_sub]
    abel
  rw [h_split]
  have hb₁ : ‖osDampedFieldCLM D hdamped α₀ x_sp ε hε (v - v₀)‖ < δ / 2 := by
    rw [osDampedFieldCLM_eq_conjugate_zero D htrans hdamped α₀ x_sp ε hε (v - v₀),
        norm_osSpatialTranslate]
    calc ‖A₀ (osSpatialTranslate D htrans (-x_sp) (v - v₀))‖
        ≤ ‖A₀‖ * ‖osSpatialTranslate D htrans (-x_sp) (v - v₀)‖ := A₀.le_opNorm _
      _ = ‖A₀‖ * ‖v - v₀‖ := by rw [norm_osSpatialTranslate]
      _ ≤ (‖A₀‖ + 1) * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖A₀‖ + 1) * r₂ := mul_lt_mul_of_pos_left hv' (by positivity)
      _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
  have hb₂ : ‖osDampedFieldCLM D hdamped α₀ x_sp ε hε v₀ -
      osDampedFieldCLM D hdamped α₀ x₀ ε hε v₀‖ < δ / 2 := by
    simpa [dist_eq_norm] using h_r₁ hx'
  exact (norm_add_le _ _).trans_lt ((add_lt_add hb₁ hb₂).trans_eq (add_halves δ))

theorem osSpinorRot_osDampedFieldCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (hdamped : OSDampedFieldBounded D) (U : SU2) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (x : OSHilbert D) :
    osSpinorRot D hrot U (osDampedFieldCLM D hdamped α₀ x_sp ε hε x) =
      ∑ β₀ : ι, osSpinorRotMatrix R U⁻¹ α₀ β₀ •
        osDampedFieldCLM D hdamped β₀ (euclidSpatialRot U x_sp) ε hε
          (osSpinorRot D hrot U x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((osSpinorRot D hrot U).continuous.comp
        (osDampedFieldCLM D hdamped α₀ x_sp ε hε).continuous)
      (continuous_finsetSum _ (fun β₀ _ =>
        Continuous.const_smul
          ((osDampedFieldCLM D hdamped β₀ (euclidSpatialRot U x_sp) ε hε).continuous.comp
            (osSpinorRot D hrot U).continuous)
          (osSpinorRotMatrix R U⁻¹ α₀ β₀)))
  | ih Ψ =>
    change osSpinorRot D hrot U
        (osDampedFieldCLM D hdamped α₀ x_sp ε hε (toOSHilbert D Ψ)) =
      ∑ β₀ : ι, osSpinorRotMatrix R U⁻¹ α₀ β₀ •
        osDampedFieldCLM D hdamped β₀ (euclidSpatialRot U x_sp) ε hε
          (osSpinorRot D hrot U (toOSHilbert D Ψ))
    rw [osDampedFieldCLM_toOSHilbert, osSpinorRot_toOSHilbert, osSpinorRotLM_osPrependShiftLM,
        map_sum]
    refine Finset.sum_congr rfl (fun β₀ _ => ?_)
    rw [(toOSHilbert D).map_smul, osSpinorRot_toOSHilbert, osDampedFieldCLM_toOSHilbert]

lemma osDampedFieldCLM_congr_eps {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (α₀ : ι) (x_sp : Fin 3 → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (heq : ε₁ = ε₂) (x : OSHilbert D) :
    osDampedFieldCLM D hdamped α₀ x_sp ε₁ hε₁ x =
      osDampedFieldCLM D hdamped α₀ x_sp ε₂ hε₂ x := by
  subst heq
  rfl

theorem osContractionSemigroup_osDampedFieldCLM_osContractionSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (hdamped : OSDampedFieldBounded D) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 ≤ δ) (x : OSHilbert D) :
    osContractionSemigroup D hcontr δ hδ
      (osDampedFieldCLM D hdamped α₀ x_sp ε hε
        (osContractionSemigroup D hcontr δ hδ x)) =
      osDampedFieldCLM D hdamped α₀ x_sp (ε + δ) (by linarith) x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osContractionSemigroup D hcontr δ hδ
        (osDampedFieldCLM D hdamped α₀ x_sp ε hε
          (osContractionSemigroup D hcontr δ hδ (toOSHilbert D Ψ))) =
      osDampedFieldCLM D hdamped α₀ x_sp (ε + δ) (by linarith) (toOSHilbert D Ψ)
    rw [osContractionSemigroup_toOSHilbert, osDampedFieldCLM_toOSHilbert,
        osContractionSemigroup_toOSHilbert, osDampedFieldCLM_toOSHilbert,
        osTimeShiftLM_osPrependShiftLM_osTimeShiftLM]

def osClusterSemigroupTotal {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) (z : ℂ) :
    OSHilbert hOS.toReflectionPositiveData →L[ℂ] OSHilbert hOS.toReflectionPositiveData :=
  canonicalOSHolomorphicSemigroupTotal hOS.toReflectionPositiveData hOS.os1_translation
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData hOS.os1_translation
      hcluster)
    hOS.os0_smooth z

def osMultiTimeState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (_ : Fin (m + 1) → ι) (_ : Fin (m + 1) → Fin 3 → ℝ)
      (_ : Fin m → ℂ) (ε : ℝ) (_ : 0 < ε), OSHilbert hOS.toReflectionPositiveData
  | 0, α, x_sp, _, ε, hε =>
      osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
        (osVacuum hOS.toReflectionPositiveData)
  | m + 1, α, x_sp, τ, ε, hε =>
      osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
        (osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
          (osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε))

@[simp]
lemma osMultiTimeState_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (α : Fin 1 → ι) (x_sp : Fin 1 → Fin 3 → ℝ) (τ : Fin 0 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    osMultiTimeState hOS hcluster hdamped 0 α x_sp τ ε hε =
      osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
        (osVacuum hOS.toReflectionPositiveData) := rfl

@[simp]
lemma osMultiTimeState_succ {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 2) → ι) (x_sp : Fin (m + 2) → Fin 3 → ℝ)
    (τ : Fin (m + 1) → ℂ) (ε : ℝ) (hε : 0 < ε) :
    osMultiTimeState hOS hcluster hdamped (m + 1) α x_sp τ ε hε =
      osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
        (osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
          (osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε)) := rfl

def osMultiTimeSlice {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε) : ℂ :=
  ⟪osVacuum hOS.toReflectionPositiveData,
    osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε⟫_ℂ

theorem differentiableOn_osMultiTimeState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
      (ε : ℝ) (hε : 0 < ε),
      DifferentiableOn ℂ (fun τ : Fin m → ℂ =>
        osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε)
        {τ : Fin m → ℂ | ∀ k, 2 * ε < (τ k).re}
  | 0, α, x_sp, ε, hε => differentiableOn_const _
  | m + 1, α, x_sp, ε, hε => by
      let U := {τ : Fin (m + 1) → ℂ | ∀ k, 2 * ε < (τ k).re}
      let tailCLM : (Fin (m + 1) → ℂ) →L[ℂ] (Fin m → ℂ) :=
        ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj j.succ)
      have h_tail_diff : DifferentiableOn ℂ (fun τ : Fin (m + 1) → ℂ =>
          osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε) U := by
        have h_maps : Set.MapsTo tailCLM U {τ' : Fin m → ℂ | ∀ j, 2 * ε < (τ' j).re} :=
          fun τ (hτ : ∀ k, 2 * ε < (τ k).re) j => hτ j.succ
        have h_comp := (differentiableOn_osMultiTimeState hOS hcluster hdamped m
          (Fin.tail α) (Fin.tail x_sp) ε hε).comp tailCLM.differentiableOn h_maps
        exact h_comp.congr (fun τ _ => rfl)
      have h_arg_diff : DifferentiableOn ℂ
          (fun τ : Fin (m + 1) → ℂ => τ 0 - 2 * (ε : ℂ)) U :=
        (differentiableOn_apply (0 : Fin (m + 1)) U).sub (differentiableOn_const (2 * (ε : ℂ)))
      have h_Z_diff : DifferentiableOn ℂ
          (fun τ : Fin (m + 1) → ℂ =>
            osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))) U :=
        (differentiableOn_canonicalOSHolomorphicSemigroupTotal
          hOS.toReflectionPositiveData hOS.os1_translation
          (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
            hOS.os1_translation hcluster)
          hOS.os0_smooth).comp h_arg_diff (fun τ hτ => by
            change 0 < (τ 0 - 2 * (ε : ℂ)).re
            have h0 := hτ 0
            simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            linarith)
      exact (osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
        ).differentiable.comp_differentiableOn (h_Z_diff.clm_apply h_tail_diff)

theorem differentiableOn_osMultiTimeSlice {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    DifferentiableOn ℂ (fun τ : Fin m → ℂ =>
      osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε hε)
      {τ : Fin m → ℂ | ∀ k, 2 * ε < (τ k).re} :=
  (innerSL ℂ (osVacuum hOS.toReflectionPositiveData)).differentiable.comp_differentiableOn
    (differentiableOn_osMultiTimeState hOS hcluster hdamped m α x_sp ε hε)

theorem continuousOn_osMultiTimeState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) :
    ∀ (α : Fin (m + 1) → ι) (ε : ℝ) (hε : 0 < ε),
      ContinuousOn
        (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
          osMultiTimeState hOS hcluster hdamped m α p.1 p.2 ε hε)
        (Set.univ ×ˢ {τ : Fin m → ℂ | ∀ k, 2 * ε ≤ (τ k).re}) := by
  induction m with
  | zero =>
      intro α ε hε
      have h_damp := continuous_osDampedFieldCLM_apply
        hOS.toReflectionPositiveData hOS.os1_translation
        (fun n β => (hOS.os0_smooth n β).continuousOn) hdamped (α 0) ε hε
        (osVacuum hOS.toReflectionPositiveData)
      have h_in : Continuous
          (fun p : (Fin 1 → Fin 3 → ℝ) × (Fin 0 → ℂ) => p.1 0) :=
        (@continuous_apply (Fin 1) (fun _ => Fin 3 → ℝ) _ 0).comp continuous_fst
      exact (h_damp.comp h_in).continuousOn
  | succ m ih =>
      intro α ε hε
      let D := hOS.toReflectionPositiveData
      let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
      let Dom := (Fin (m + 2) → Fin 3 → ℝ) × (Fin (m + 1) → ℂ)
      let W := (Set.univ : Set (Fin (m + 2) → Fin 3 → ℝ)) ×ˢ
        {τ : Fin (m + 1) → ℂ | ∀ k, 2 * ε ≤ (τ k).re}
      have h_fst : Continuous (Prod.fst : Dom → Fin (m + 2) → Fin 3 → ℝ) := continuous_fst
      have h_snd : Continuous (Prod.snd : Dom → Fin (m + 1) → ℂ) := continuous_snd
      have h_tail_map : Continuous (fun p : Dom => (Fin.tail p.1, Fin.tail p.2)) :=
        (continuous_pi (fun j : Fin (m + 1) =>
          (@continuous_apply (Fin (m + 2)) (fun _ => Fin 3 → ℝ) _ j.succ).comp h_fst)).prodMk
          (continuous_pi (fun j : Fin m =>
            (@continuous_apply (Fin (m + 1)) (fun _ => ℂ) _ j.succ).comp h_snd))
      have h_tail_cont : ContinuousOn
          (fun p : Dom =>
            osMultiTimeState hOS hcluster hdamped m
              (Fin.tail α) (Fin.tail p.1) (Fin.tail p.2) ε hε) W :=
        (ih (Fin.tail α) ε hε).comp h_tail_map.continuousOn
          (fun p hp => ⟨trivial, fun j => hp.2 j.succ⟩)
      have h_z_cont : Continuous (fun p : Dom => p.2 0 - 2 * (ε : ℂ)) :=
        ((@continuous_apply (Fin (m + 1)) (fun _ => ℂ) _ 0).comp h_snd).sub continuous_const
      have h_x0_cont : Continuous (fun p : Dom => p.1 0) :=
        (@continuous_apply (Fin (m + 2)) (fun _ => Fin 3 → ℝ) _ 0).comp h_fst
      intro p₀ hp₀
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      let zf : Dom → ℂ := fun p => p.2 0 - 2 * (ε : ℂ)
      let vf : Dom → OSHilbert D := fun p =>
        osMultiTimeState hOS hcluster hdamped m (Fin.tail α) (Fin.tail p.1) (Fin.tail p.2) ε hε
      let Z := canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
      let A₀ := osDampedFieldCLM D hdamped (α 0) 0 ε hε
      let u₀ : OSHilbert D := Z (zf p₀) (vf p₀)
      have hz_mem : ∀ p ∈ W, zf p ∈ rightHalfPlane := by
        intro p hp
        change 0 ≤ (p.2 0 - 2 * (ε : ℂ)).re
        have h0 := hp.2 0
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      have hA_x0 := (continuous_osDampedFieldCLM_apply D hOS.os1_translation
        (fun n β => (hOS.os0_smooth n β).continuousOn) hdamped (α 0) ε hε u₀).comp h_x0_cont
      rcases Metric.tendsto_nhds_nhds.mp (hA_x0.continuousAt (x := p₀))
          (δ / 2) (half_pos hδ) with ⟨r₁, hr₁, h_r₁⟩
      let η_u : ℝ := (δ / 2) / (‖A₀‖ + 1)
      have hη_u : 0 < η_u := div_pos (half_pos hδ) (by positivity)
      have hZ_z0 : ContinuousWithinAt (fun p : Dom => Z (zf p) (vf p₀)) W p₀ :=
        (continuousOn_canonicalOSHolomorphicSemigroupTotal_apply
          D hOS.os1_translation hcontr hOS.os0_smooth (vf p₀)).comp
          h_z_cont.continuousOn hz_mem p₀ hp₀
      rcases Metric.tendsto_nhdsWithin_nhds.mp hZ_z0 (η_u / 2) (half_pos hη_u) with
        ⟨r₂, hr₂, h_r₂⟩
      rcases Metric.tendsto_nhdsWithin_nhds.mp (h_tail_cont p₀ hp₀)
          (η_u / 2) (half_pos hη_u) with ⟨r₃, hr₃, h_r₃⟩
      refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun p hp h_dist => ?_⟩
      have hd₁ : dist p p₀ < r₁ := lt_of_lt_of_le h_dist (min_le_left _ _)
      have hd₂ : dist p p₀ < r₂ :=
        lt_of_lt_of_le h_dist ((min_le_right _ _).trans (min_le_left _ _))
      have hd₃ : dist p p₀ < r₃ :=
        lt_of_lt_of_le h_dist ((min_le_right _ _).trans (min_le_right _ _))
      have hu_lt : ‖Z (zf p) (vf p) - u₀‖ < η_u := by
        have h_sp : Z (zf p) (vf p) - u₀ =
            Z (zf p) (vf p - vf p₀) + (Z (zf p) (vf p₀) - Z (zf p₀) (vf p₀)) := by
          dsimp [u₀]
          rw [map_sub]
          abel
        rw [h_sp]
        have hb_v : ‖Z (zf p) (vf p - vf p₀)‖ < η_u / 2 :=
          (norm_canonicalOSHolomorphicSemigroupTotal_apply_le D hOS.os1_translation hcontr
            hOS.os0_smooth (zf p) (vf p - vf p₀)).trans_lt
            (by simpa [vf, dist_eq_norm] using h_r₃ hp hd₃)
        have hb_z : ‖Z (zf p) (vf p₀) - Z (zf p₀) (vf p₀)‖ < η_u / 2 := by
          simpa [dist_eq_norm] using h_r₂ hp hd₂
        exact (norm_add_le _ _).trans_lt ((add_lt_add hb_v hb_z).trans_eq (add_halves η_u))
      rw [dist_eq_norm, osMultiTimeState_succ, osMultiTimeState_succ]
      change ‖osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε (Z (zf p) (vf p)) -
          osDampedFieldCLM D hdamped (α 0) (p₀.1 0) ε hε u₀‖ < δ
      have h_sp2 :
          osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε (Z (zf p) (vf p)) -
            osDampedFieldCLM D hdamped (α 0) (p₀.1 0) ε hε u₀ =
          osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε (Z (zf p) (vf p) - u₀) +
            (osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε u₀ -
              osDampedFieldCLM D hdamped (α 0) (p₀.1 0) ε hε u₀) := by
        rw [map_sub]
        abel
      rw [h_sp2]
      have hb₁ : ‖osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε (Z (zf p) (vf p) - u₀)‖ <
          δ / 2 := by
        let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
        rw [osDampedFieldCLM_eq_conjugate_zero D htrans hdamped (α 0) (p.1 0) ε hε,
            norm_osSpatialTranslate]
        calc ‖A₀ (osSpatialTranslate D htrans (-p.1 0) (Z (zf p) (vf p) - u₀))‖
            ≤ ‖A₀‖ * ‖osSpatialTranslate D htrans (-p.1 0)
                (Z (zf p) (vf p) - u₀)‖ := A₀.le_opNorm _
          _ = ‖A₀‖ * ‖Z (zf p) (vf p) - u₀‖ := by rw [norm_osSpatialTranslate]
          _ ≤ (‖A₀‖ + 1) * ‖Z (zf p) (vf p) - u₀‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖A₀‖ + 1) * η_u := mul_lt_mul_of_pos_left hu_lt (by positivity)
          _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
      have hb₂ : ‖osDampedFieldCLM D hdamped (α 0) (p.1 0) ε hε u₀ -
          osDampedFieldCLM D hdamped (α 0) (p₀.1 0) ε hε u₀‖ < δ / 2 := by
        simpa [dist_eq_norm] using h_r₁ hd₁
      exact (norm_add_le _ _).trans_lt ((add_lt_add hb₁ hb₂).trans_eq (add_halves δ))

theorem continuousOn_osMultiTimeSlice {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (ε : ℝ) (hε : 0 < ε) :
    ContinuousOn
      (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
        osMultiTimeSlice hOS hcluster hdamped m α p.1 p.2 ε hε)
      (Set.univ ×ˢ {τ : Fin m → ℂ | ∀ k, 2 * ε ≤ (τ k).re}) :=
  (innerSL ℂ (osVacuum hOS.toReflectionPositiveData)).continuous.comp_continuousOn
    (continuousOn_osMultiTimeState hOS hcluster hdamped m α ε hε)

def osShiftedOrderedPoint (m : ℕ) (x : Fin (m + 1) → Fin 4 → ℝ) (ε : ℝ) :
    Fin (m + 1) → Fin 4 → ℝ :=
  fun i => x i + euclidTimeVec (ε - x 0 0)

lemma euclidTimeVec_add_spatialPart (v : Fin 4 → ℝ) (ε : ℝ) :
    euclidTimeVec ε + euclidSpatialVec (spatialPart v) = v + euclidTimeVec (ε - v 0) := by
  ext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [euclidTimeVec, euclidSpatialVec]
  · simp [euclidTimeVec, euclidSpatialVec, spatialPart]

lemma osShiftedOrderedPoint_mem_posOrderedEuclidN (m : ℕ)
    {x : Fin (m + 1) → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN (m + 1))
    {ε : ℝ} (hε : 0 < ε) :
    osShiftedOrderedPoint m x ε ∈ posOrderedEuclidN (m + 1) := by
  refine orderedEuclidN_pos_of_zero_pos (m + 1)
    (shift_mem_orderedEuclidN (m + 1) hx (euclidTimeVec (ε - x 0 0))) (fun _ => ?_)
  dsimp [osShiftedOrderedPoint]
  simp only [euclidTimeVec, ↓reduceIte]
  linarith

theorem osMultiTimeState_real_eq_osIteratedFieldState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x : Fin (m + 1) → Fin 4 → ℝ)
      (hx : x ∈ orderedEuclidN (m + 1)) (ε : ℝ) (hε : 0 < ε)
      (_ : ∀ k : Fin m, 2 * ε ≤ x k.succ 0 - x k.castSucc 0),
      osMultiTimeState hOS hcluster hdamped m α (fun i => spatialPart (x i))
        (fun k => ((x k.succ 0 - x k.castSucc 0 : ℝ) : ℂ)) ε hε =
        osIteratedFieldState hOS.toReflectionPositiveData (m + 1) α
          (osShiftedOrderedPoint m x ε)
          (osShiftedOrderedPoint_mem_posOrderedEuclidN m hx hε)
  | 0, α, x, hx, ε, hε, _ => by
      rw [osMultiTimeState_zero, osDampedFieldCLM_osVacuum,
          osOneParticleState_eq_osBasis, osIteratedFieldState_eq_osBasis]
      congr 1
      apply osConfig_mk_eq
      · ext i
        fin_cases i
        rfl
      · ext i μ
        fin_cases i
        exact congrFun (euclidTimeVec_add_spatialPart (x 0) ε) μ
  | m + 1, α, x, hx, ε, hε, hsep => by
      let D := hOS.toReflectionPositiveData
      let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
      let x' : Fin (m + 1) → Fin 4 → ℝ := Fin.tail x
      have hx' : x' ∈ orderedEuclidN (m + 1) := by
        intro j hj
        have hlt : (Fin.succ j).val + 1 < m + 2 := by dsimp; omega
        have heq : (⟨(Fin.succ j).val + 1, hlt⟩ : Fin (m + 2)) = Fin.succ ⟨j.val + 1, hj⟩ := by
          ext; rfl
        have hstep := hx (Fin.succ j) hlt
        rwa [heq] at hstep
      have hsep' : ∀ j : Fin m, 2 * ε ≤ x' j.succ 0 - x' j.castSucc 0 := fun j => hsep j.succ
      have h_ih := osMultiTimeState_real_eq_osIteratedFieldState hOS hcluster hdamped m
        (Fin.tail α) x' hx' ε hε hsep'
      have h_sp_tail : Fin.tail (fun i : Fin (m + 2) => spatialPart (x i)) =
          fun j : Fin (m + 1) => spatialPart (x' j) := rfl
      have h_tau_tail : Fin.tail
          (fun k : Fin (m + 1) => ((x k.succ 0 - x k.castSucc 0 : ℝ) : ℂ)) =
          fun j : Fin m => ((x' j.succ 0 - x' j.castSucc 0 : ℝ) : ℂ) := by
        ext j
        rfl
      rw [osMultiTimeState_succ, h_sp_tail, h_tau_tail, h_ih]
      have hτ0_nonneg : 0 ≤ x 1 0 - x 0 0 - 2 * ε := by
        have h0 := hsep 0
        dsimp at h0
        linarith
      have h_sub_coe : (((x (0 : Fin (m + 1)).succ 0 - x (0 : Fin (m + 1)).castSucc 0 : ℝ) : ℂ) -
          2 * (ε : ℂ)) = ((x 1 0 - x 0 0 - 2 * ε : ℝ) : ℂ) := by
        change ((x 1 0 - x 0 0 : ℝ) : ℂ) - 2 * (ε : ℂ) = _
        push_cast
        ring
      rw [h_sub_coe]
      unfold osClusterSemigroupTotal
      rw [canonicalOSHolomorphicSemigroupTotal_real_eq D hOS.os1_translation hcontr hOS.os0_smooth
          (x 1 0 - x 0 0 - 2 * ε) hτ0_nonneg,
          osContractionSemigroup_osIteratedFieldState,
          osDampedFieldCLM_osIteratedFieldState,
          osIteratedFieldState_eq_osBasis, osIteratedFieldState_eq_osBasis]
      congr 1
      apply osConfig_mk_eq (Fin.cons_self_tail α)
      ext i μ
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrFun (euclidTimeVec_add_spatialPart (x 0) ε) μ
      · refine Fin.cases ?_ (fun r => ?_) μ
        · simp [osPrependPoint, osShiftedOrderedPoint, x', Fin.tail, euclidTimeVec,
            euclidSpatialVec]
          ring
        · simp [osPrependPoint, osShiftedOrderedPoint, x', Fin.tail, euclidTimeVec]

theorem osMultiTimeSlice_real_eq_schwinger
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x : Fin (m + 1) → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN (m + 1)) (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ k : Fin m, 2 * ε ≤ x k.succ 0 - x k.castSucc 0) :
    osMultiTimeSlice hOS hcluster hdamped m α (fun i => spatialPart (x i))
      (fun k => ((x k.succ 0 - x k.castSucc 0 : ℝ) : ℂ)) ε hε = 𝒮 (m + 1) α x := by
  unfold osMultiTimeSlice
  rw [osMultiTimeState_real_eq_osIteratedFieldState hOS hcluster hdamped m α x hx ε hε hsep,
      inner_osVacuum_osIteratedFieldState]
  exact hOS.os1_translation (m + 1) α x hx (euclidTimeVec (ε - x 0 0))

theorem osContractionSemigroup_osMultiTimeState_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
      (τ : Fin m → ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
      (_ : ∀ k : Fin m, 2 * ε₂ ≤ (τ k).re),
      osContractionSemigroup hOS.toReflectionPositiveData
        (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
          hOS.os1_translation hcluster)
        (ε₂ - ε₁) (sub_nonneg.mpr hle)
        (osMultiTimeState hOS hcluster hdamped m α x_sp τ ε₁ hε₁) =
        osMultiTimeState hOS hcluster hdamped m α x_sp τ ε₂ (lt_of_lt_of_le hε₁ hle)
  | 0, α, x_sp, τ, ε₁, ε₂, hε₁, hle, _ => by
      let D := hOS.toReflectionPositiveData
      let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
      rw [osMultiTimeState_zero, osMultiTimeState_zero]
      conv_lhs =>
        rw [← osContractionSemigroup_vacuum D hcontr (ε₂ - ε₁) (sub_nonneg.mpr hle)]
      rw [osContractionSemigroup_osDampedFieldCLM_osContractionSemigroup]
      exact osDampedFieldCLM_congr_eps D hdamped (α 0) (x_sp 0) _ _ (by ring) (osVacuum D)
  | m + 1, α, x_sp, τ, ε₁, ε₂, hε₁, hle, hτ => by
      let D := hOS.toReflectionPositiveData
      let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
      let δ := ε₂ - ε₁
      have hδ : 0 ≤ δ := sub_nonneg.mpr hle
      have h_ih := osContractionSemigroup_osMultiTimeState_eq hOS hcluster hdamped m
        (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) hε₁ hle (fun j => hτ j.succ)
      rw [osMultiTimeState_succ, osMultiTimeState_succ]
      have hz_mid : (τ 0 - 2 * (ε₂ : ℂ)) ∈ rightHalfPlane := by
        change 0 ≤ (τ 0 - 2 * (ε₂ : ℂ)).re
        have h0 := hτ 0
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      have hz_δ : (δ : ℂ) ∈ rightHalfPlane := ofReal_mem_rightHalfPlane hδ
      have h_split_z : τ 0 - 2 * (ε₁ : ℂ) =
          (δ : ℂ) + ((τ 0 - 2 * (ε₂ : ℂ)) + (δ : ℂ)) := by
        dsimp [δ]
        push_cast
        ring
      have h_Z_factor : osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε₁ : ℂ)) =
          (osContractionSemigroup D hcontr δ hδ).comp
            ((osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε₂ : ℂ))).comp
              (osContractionSemigroup D hcontr δ hδ)) := by
        unfold osClusterSemigroupTotal
        rw [h_split_z,
            canonicalOSHolomorphicSemigroupTotal_add D hOS.os1_translation hcontr hOS.os0_smooth
              hz_δ (add_mem_rightHalfPlane hz_mid hz_δ),
            canonicalOSHolomorphicSemigroupTotal_add D hOS.os1_translation hcontr hOS.os0_smooth
              hz_mid hz_δ,
            canonicalOSHolomorphicSemigroupTotal_real_eq D hOS.os1_translation hcontr
              hOS.os0_smooth δ hδ]
      rw [h_Z_factor]
      simp only [ContinuousLinearMap.comp_apply]
      rw [h_ih, osContractionSemigroup_osDampedFieldCLM_osContractionSemigroup]
      exact osDampedFieldCLM_congr_eps D hdamped (α 0) (x_sp 0) _ _ (by ring) _

theorem osMultiTimeSlice_eps_eq_of_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (hτ : ∀ k : Fin m, 2 * ε₂ ≤ (τ k).re) :
    osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε₁ hε₁ =
      osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε₂ (lt_of_lt_of_le hε₁ hle) := by
  unfold osMultiTimeSlice
  rw [← osContractionSemigroup_osMultiTimeState_eq hOS hcluster hdamped m α x_sp τ hε₁ hle hτ]
  have h_symm := osContractionSemigroup_isSymmetric hOS.toReflectionPositiveData
    hOS.os1_translation
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)
    (ε₂ - ε₁) (sub_nonneg.mpr hle) (osVacuum hOS.toReflectionPositiveData)
    (osMultiTimeState hOS hcluster hdamped m α x_sp τ ε₁ hε₁)
  have h_vac := osContractionSemigroup_vacuum hOS.toReflectionPositiveData
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)
    (ε₂ - ε₁) (sub_nonneg.mpr hle)
  exact (h_symm.symm.trans
    (congrArg (fun v => ⟪v, osMultiTimeState hOS hcluster hdamped m α x_sp τ ε₁ hε₁⟫_ℂ) h_vac)).symm

theorem osMultiTimeSlice_eps_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hτ : ∀ k : Fin m, 2 * max ε₁ ε₂ ≤ (τ k).re) :
    osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε₁ hε₁ =
      osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε₂ hε₂ := by
  have hmin : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have h1 := osMultiTimeSlice_eps_eq_of_le hOS hcluster hdamped m α x_sp τ
    hmin (min_le_left ε₁ ε₂) (fun k => (mul_le_mul_of_nonneg_left
      (le_max_left ε₁ ε₂) zero_le_two).trans (hτ k))
  have h2 := osMultiTimeSlice_eps_eq_of_le hOS hcluster hdamped m α x_sp τ
    hmin (min_le_right ε₁ ε₂) (fun k => (mul_le_mul_of_nonneg_left
      (le_max_right ε₁ ε₂) zero_le_two).trans (hτ k))
  exact h1.symm.trans h2

theorem osSpatialTranslate_osMultiTimeState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
      (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε) (a : Fin 3 → ℝ),
      osSpatialTranslate hOS.toReflectionPositiveData hOS.os1_translation a
        (osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε) =
        osMultiTimeState hOS hcluster hdamped m α (fun i => x_sp i + a) τ ε hε
  | 0, α, x_sp, τ, ε, hε, a => by
      let D := hOS.toReflectionPositiveData
      let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
      rw [osMultiTimeState_zero, osMultiTimeState_zero,
          osSpatialTranslate_osDampedFieldCLM _ htrans,
          osSpatialTranslate_vacuum _ htrans]
  | m + 1, α, x_sp, τ, ε, hε, a => by
      let D := hOS.toReflectionPositiveData
      let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
      let hcontr := osContractionCondition_of_timeCluster D htrans hcluster
      rw [osMultiTimeState_succ, osMultiTimeState_succ,
          osSpatialTranslate_osDampedFieldCLM _ htrans]
      congr 1
      unfold osClusterSemigroupTotal
      have h_comm := congrArg
        (fun L => L (osMultiTimeState hOS hcluster hdamped m
          (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε))
        (osSpatialTranslate_comm_canonicalOSHolomorphicSemigroupTotal
          D htrans hcontr hOS.os0_smooth a (τ 0 - 2 * (ε : ℂ)))
      dsimp at h_comm
      rw [h_comm, osSpatialTranslate_osMultiTimeState hOS hcluster hdamped m
          (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε a]
      rfl

theorem osMultiTimeSlice_spatial_shift
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε) (a : Fin 3 → ℝ) :
    osMultiTimeSlice hOS hcluster hdamped m α (fun i => x_sp i + a) τ ε hε =
      osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε hε := by
  let D := hOS.toReflectionPositiveData
  let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
  unfold osMultiTimeSlice
  rw [← osSpatialTranslate_osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε a]
  conv_lhs => rw [← osSpatialTranslate_vacuum D htrans a]
  exact inner_osSpatialTranslate D htrans a _ _

theorem osSpinorRot_osMultiTimeState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (m : ℕ) (U : SU2) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
      (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε),
      osSpinorRot hOS.toReflectionPositiveData hOS.osSpinorRotCovariant U
        (osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε) =
        ∑ β : Fin (m + 1) → ι,
          (∏ i : Fin (m + 1), osSpinorRotMatrix R U⁻¹ (α i) (β i)) •
            osMultiTimeState hOS hcluster hdamped m β
              (fun i => euclidSpatialRot U (x_sp i)) τ ε hε
  | 0, U, α, x_sp, τ, ε, hε => by
      let D := hOS.toReflectionPositiveData
      let hrot : OSSpinorRotCovariant R D.𝒮 := hOS.osSpinorRotCovariant
      rw [osMultiTimeState_zero, osSpinorRot_osDampedFieldCLM _ hrot,
          osSpinorRot_osVacuum _ hrot,
          ← (Equiv.funUnique (Fin 1) ι).sum_comp]
      refine Finset.sum_congr rfl (fun β₀ _ => ?_)
      rw [Fin.prod_univ_one]
      rfl
  | m + 1, U, α, x_sp, τ, ε, hε => by
      let D := hOS.toReflectionPositiveData
      let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
      let hrot : OSSpinorRotCovariant R D.𝒮 := hOS.osSpinorRotCovariant
      let hcontr := osContractionCondition_of_timeCluster D htrans hcluster
      rw [osMultiTimeState_succ, osSpinorRot_osDampedFieldCLM _ hrot]
      have h_comm : osSpinorRot D hrot U
          (osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
            (osMultiTimeState hOS hcluster hdamped m
              (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε)) =
          osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
            (osSpinorRot D hrot U
              (osMultiTimeState hOS hcluster hdamped m
                (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε)) := by
        unfold osClusterSemigroupTotal
        exact congrArg
          (fun L => L (osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε))
          (osSpinorRot_comm_canonicalOSHolomorphicSemigroupTotal
            D htrans hrot hcontr hOS.os0_smooth
            U (τ 0 - 2 * (ε : ℂ)))
      rw [h_comm, osSpinorRot_osMultiTimeState hOS hcluster hdamped m U
          (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε, map_sum]
      rw [← (finConsEquiv (m + 1) ι).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun β₀ _ => ?_)
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun δ _ => ?_)
      rw [map_smul, map_smul, smul_smul]
      have h_c : osSpinorRotMatrix R U⁻¹ (α 0) β₀ *
          ∏ i : Fin (m + 1), osSpinorRotMatrix R U⁻¹ (Fin.tail α i) (δ i) =
          ∏ i : Fin (m + 2),
            osSpinorRotMatrix R U⁻¹ (α i) ((finConsEquiv (m + 1) ι (β₀, δ)) i) := by
        change osSpinorRotMatrix R U⁻¹ (α 0) β₀ *
            ∏ i : Fin (m + 1), osSpinorRotMatrix R U⁻¹ (Fin.tail α i) (δ i) =
          ∏ i : Fin (m + 2), osSpinorRotMatrix R U⁻¹ (α i) (@Fin.cons (m + 1) (fun _ => ι) β₀ δ i)
        conv_rhs => rw [Fin.prod_univ_succ]
        simp [Fin.tail]
      have h_v : osDampedFieldCLM D hdamped β₀ (euclidSpatialRot U (x_sp 0)) ε hε
          ((osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ)))
            (osMultiTimeState hOS hcluster hdamped m δ
              (fun i => euclidSpatialRot U (Fin.tail x_sp i)) (Fin.tail τ) ε hε)) =
          osMultiTimeState hOS hcluster hdamped (m + 1)
            (finConsEquiv (m + 1) ι (β₀, δ))
            (fun i => euclidSpatialRot U (x_sp i)) τ ε hε := by
        change _ = osMultiTimeState hOS hcluster hdamped (m + 1)
          (@Fin.cons (m + 1) (fun _ => ι) β₀ δ)
          (fun i => euclidSpatialRot U (x_sp i)) τ ε hε
        rw [osMultiTimeState_succ]
        rfl
      rw [h_c, h_v]

theorem osMultiTimeSlice_spinorRot
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (U : SU2) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε) :
    osMultiTimeSlice hOS hcluster hdamped m α
      (fun i => euclidSpatialRot U (x_sp i)) τ ε hε =
      ∑ β : Fin (m + 1) → ι,
        (∏ i : Fin (m + 1), osSpinorRotMatrix R U (α i) (β i)) *
          osMultiTimeSlice hOS hcluster hdamped m β x_sp τ ε hε := by
  let D := hOS.toReflectionPositiveData
  let hrot : OSSpinorRotCovariant R D.𝒮 := hOS.osSpinorRotCovariant
  unfold osMultiTimeSlice
  have h_unit := (inner_osSpinorRot D hrot U⁻¹
    (osVacuum D)
    (osMultiTimeState hOS hcluster hdamped m α
      (fun i => euclidSpatialRot U (x_sp i)) τ ε hε)).symm
  rw [osSpinorRot_osVacuum D hrot,
      osSpinorRot_osMultiTimeState hOS hcluster hdamped m U⁻¹,
      inv_inv, inner_sum] at h_unit
  have h_sp : (fun i : Fin (m + 1) => euclidSpatialRot U⁻¹ (euclidSpatialRot U (x_sp i))) =
      x_sp := funext (fun i => euclidSpatialRot_inv_apply U (x_sp i))
  refine h_unit.trans (Finset.sum_congr rfl (fun β _ => ?_))
  rw [inner_smul_right, h_sp]

def osMultiTimeMinRe : ∀ {m : ℕ}, (Fin m → ℂ) → ℝ
  | 0, _ => 4
  | _ + 1, τ => min (τ 0).re (osMultiTimeMinRe (Fin.tail τ))

lemma osMultiTimeMinRe_le_four : ∀ {m : ℕ} (τ : Fin m → ℂ), osMultiTimeMinRe τ ≤ 4
  | 0, _ => le_rfl
  | _ + 1, τ => (min_le_right _ _).trans (osMultiTimeMinRe_le_four (Fin.tail τ))

lemma osMultiTimeMinRe_le_apply :
    ∀ {m : ℕ} (τ : Fin m → ℂ) (k : Fin m), osMultiTimeMinRe τ ≤ (τ k).re
  | 0, _, k => Fin.elim0 k
  | _ + 1, τ, k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (osMultiTimeMinRe_le_apply (Fin.tail τ) j)

lemma osMultiTimeMinRe_pos_iff :
    ∀ {m : ℕ} (τ : Fin m → ℂ), 0 < osMultiTimeMinRe τ ↔ ∀ k : Fin m, 0 < (τ k).re
  | 0, _ => ⟨fun _ k => Fin.elim0 k, fun _ => by norm_num [osMultiTimeMinRe]⟩
  | _ + 1, τ => by
      dsimp [osMultiTimeMinRe]
      rw [lt_min_iff, osMultiTimeMinRe_pos_iff]
      exact ⟨fun h k => Fin.cases h.1 (fun j => h.2 j) k,
        fun h => ⟨h 0, fun j => h j.succ⟩⟩

lemma continuous_osMultiTimeMinRe : ∀ (m : ℕ), Continuous (@osMultiTimeMinRe m)
  | 0 => continuous_const
  | m + 1 =>
      (Complex.continuous_re.comp (continuous_apply (0 : Fin (m + 1)))).min
        ((continuous_osMultiTimeMinRe m).comp
          (continuous_pi (fun j => continuous_apply j.succ)))

def osMultiTimeEps {m : ℕ} (τ : Fin m → ℂ) : ℝ :=
  (1 / 4 : ℝ) * osMultiTimeMinRe τ

lemma osMultiTimeEps_pos {m : ℕ} {τ : Fin m → ℂ} (h : 0 < osMultiTimeMinRe τ) :
    0 < osMultiTimeEps τ :=
  mul_pos (by norm_num) h

lemma two_mul_osMultiTimeEps_le {m : ℕ} {τ : Fin m → ℂ}
    (h : 0 < osMultiTimeMinRe τ) (k : Fin m) :
    2 * osMultiTimeEps τ ≤ (τ k).re := by
  have h1 : 2 * osMultiTimeEps τ = (1 / 2 : ℝ) * osMultiTimeMinRe τ := by
    dsimp [osMultiTimeEps]
    ring
  have h2 : (1 / 2 : ℝ) * osMultiTimeMinRe τ ≤ osMultiTimeMinRe τ := by linarith
  exact (h1.trans_le h2).trans (osMultiTimeMinRe_le_apply τ k)

lemma one_add_inv_osMultiTimeEps_le :
    ∀ {m : ℕ} (τ : Fin m → ℂ), (∀ k : Fin m, 0 < (τ k).re) →
      1 + (osMultiTimeEps τ)⁻¹ ≤ 4 * ∏ k : Fin m, (1 + ((τ k).re)⁻¹)
  | 0, _, _ => by
      dsimp [osMultiTimeEps, osMultiTimeMinRe]
      norm_num
  | m + 1, τ, hτ => by
      have h0 : 0 < (τ 0).re := hτ 0
      have h_tail : ∀ j : Fin m, 0 < (Fin.tail τ j).re := fun j => hτ j.succ
      have h_prod_ge : 1 ≤ ∏ j : Fin m, (1 + ((Fin.tail τ j).re)⁻¹) :=
        Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb => by nlinarith) le_rfl
          (fun j _ => by linarith [inv_pos.mpr (h_tail j)])
      have h_first_ge : 1 ≤ 1 + ((τ 0).re)⁻¹ := by linarith [inv_pos.mpr h0]
      rw [Fin.prod_univ_succ]
      by_cases hle : (τ 0).re ≤ osMultiTimeMinRe (Fin.tail τ)
      · have h_min : osMultiTimeMinRe τ = (τ 0).re := min_eq_left hle
        have h_inv : (osMultiTimeEps τ)⁻¹ = 4 * ((τ 0).re)⁻¹ := by
          dsimp [osMultiTimeEps]
          rw [h_min, mul_inv, inv_div, div_one]
        rw [h_inv]
        calc 1 + 4 * ((τ 0).re)⁻¹
            ≤ 4 * (1 + ((τ 0).re)⁻¹) * 1 := by linarith
          _ ≤ 4 * (1 + ((τ 0).re)⁻¹) * ∏ j : Fin m, (1 + ((Fin.tail τ j).re)⁻¹) :=
              mul_le_mul_of_nonneg_left h_prod_ge (by positivity)
          _ = 4 * ((1 + ((τ 0).re)⁻¹) * ∏ i : Fin m, (1 + ((τ i.succ).re)⁻¹)) := by
              simp [Fin.tail, mul_assoc]
      · have hgt : osMultiTimeMinRe (Fin.tail τ) < (τ 0).re := not_le.mp hle
        have h_min : osMultiTimeMinRe τ = osMultiTimeMinRe (Fin.tail τ) :=
          min_eq_right hgt.le
        have h_eq_eps : osMultiTimeEps τ = osMultiTimeEps (Fin.tail τ) := by
          dsimp [osMultiTimeEps]
          rw [h_min]
        rw [h_eq_eps]
        calc 1 + (osMultiTimeEps (Fin.tail τ))⁻¹
            ≤ 4 * ∏ j : Fin m, (1 + ((Fin.tail τ j).re)⁻¹) :=
              one_add_inv_osMultiTimeEps_le (Fin.tail τ) h_tail
          _ = 4 * (1 * ∏ j : Fin m, (1 + ((Fin.tail τ j).re)⁻¹)) := by ring
          _ ≤ 4 * ((1 + ((τ 0).re)⁻¹) * ∏ j : Fin m, (1 + ((Fin.tail τ j).re)⁻¹)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h_first_ge (by linarith)) (by norm_num)
          _ = 4 * ((1 + ((τ 0).re)⁻¹) * ∏ i : Fin m, (1 + ((τ i.succ).re)⁻¹)) := by
              simp [Fin.tail]

def osMultiTimeH {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (n : ℕ) (_ : Fin n → ι) (_ : Fin n → Fin 3 → ℝ) (_ : Fin (n - 1) → ℂ), ℂ
  | 0, α, _, _ => 𝒮 0 α 0
  | m + 1, α, x_sp, τ =>
      if hpos : 0 < osMultiTimeMinRe τ then
        osMultiTimeSlice hOS hcluster hdamped m α x_sp τ
          (osMultiTimeEps τ) (osMultiTimeEps_pos hpos)
      else 0

theorem osMultiTimeH_eq_slice {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε)
    (hτ : ∀ k : Fin m, 2 * ε ≤ (τ k).re) :
    osMultiTimeH hOS hcluster hdamped (m + 1) α x_sp τ =
      osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε hε := by
  have hpos : 0 < osMultiTimeMinRe τ :=
    (osMultiTimeMinRe_pos_iff τ).mpr (fun k => by linarith [hτ k])
  dsimp [osMultiTimeH]
  rw [dite_eq_left hpos]
  exact osMultiTimeSlice_eps_eq hOS hcluster hdamped m α x_sp τ
    (osMultiTimeEps_pos hpos) hε (fun k => by
      rw [mul_max_of_nonneg _ _ zero_le_two]
      exact max_le (two_mul_osMultiTimeEps_le hpos k) (hτ k))

theorem differentiableOn_osMultiTimeH {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) :
    DifferentiableOn ℂ (osMultiTimeH hOS hcluster hdamped n α x_sp)
      {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re} := by
  cases n with
  | zero => exact differentiableOn_const _
  | succ m =>
    intro τ₀ hτ₀
    have hpos₀ : 0 < osMultiTimeMinRe τ₀ := (osMultiTimeMinRe_pos_iff τ₀).mpr hτ₀
    let ε₀ : ℝ := osMultiTimeEps τ₀
    have hε₀ : 0 < ε₀ := osMultiTimeEps_pos hpos₀
    let V : Set (Fin m → ℂ) := {τ | ∀ k, 2 * ε₀ < (τ k).re}
    have hV_open : IsOpen V := by
      have h_eq : V = ⋂ k : Fin m, {τ : Fin m → ℂ | 2 * ε₀ < (τ k).re} := by
        ext τ
        simp [V]
      rw [h_eq]
      exact isOpen_iInter_of_finite (fun k =>
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply k)))
    have hτ₀_mem : τ₀ ∈ V := by
      intro k
      have h1 : 2 * ε₀ = (1 / 2 : ℝ) * osMultiTimeMinRe τ₀ := by
        dsimp [ε₀, osMultiTimeEps]
        ring
      have h2 : (1 / 2 : ℝ) * osMultiTimeMinRe τ₀ < osMultiTimeMinRe τ₀ := by linarith
      exact (h1.trans_lt h2).trans_le (osMultiTimeMinRe_le_apply τ₀ k)
    have h_diff_V : DifferentiableOn ℂ (osMultiTimeH hOS hcluster hdamped (m + 1) α x_sp) V :=
      (differentiableOn_osMultiTimeSlice hOS hcluster hdamped m α x_sp ε₀ hε₀).congr
        (fun τ hτ => osMultiTimeH_eq_slice hOS hcluster hdamped m α x_sp τ ε₀ hε₀
          (fun k => (hτ k).le))
    exact (h_diff_V.differentiableAt (hV_open.mem_nhds hτ₀_mem)).differentiableWithinAt

theorem continuousOn_osMultiTimeH {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (n : ℕ) (α : Fin n → ι) :
    ContinuousOn
      (fun p : (Fin n → Fin 3 → ℝ) × (Fin (n - 1) → ℂ) =>
        osMultiTimeH hOS hcluster hdamped n α p.1 p.2)
      (Set.univ ×ˢ {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re}) := by
  cases n with
  | zero => exact continuousOn_const
  | succ m =>
    intro ⟨x₀, τ₀⟩ hp₀
    have hτ₀ : ∀ k : Fin m, 0 < (τ₀ k).re := hp₀.2
    have hpos₀ : 0 < osMultiTimeMinRe τ₀ := (osMultiTimeMinRe_pos_iff τ₀).mpr hτ₀
    let ε₀ : ℝ := osMultiTimeEps τ₀
    have hε₀ : 0 < ε₀ := osMultiTimeEps_pos hpos₀
    let V : Set (Fin m → ℂ) := {τ | ∀ k, 2 * ε₀ < (τ k).re}
    have hV_open : IsOpen V := by
      have h_eq : V = ⋂ k : Fin m, {τ : Fin m → ℂ | 2 * ε₀ < (τ k).re} := by
        ext τ
        simp [V]
      rw [h_eq]
      exact isOpen_iInter_of_finite (fun k =>
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply k)))
    have hτ₀_mem : τ₀ ∈ V := by
      intro k
      have h1 : 2 * ε₀ = (1 / 2 : ℝ) * osMultiTimeMinRe τ₀ := by
        dsimp [ε₀, osMultiTimeEps]
        ring
      have h2 : (1 / 2 : ℝ) * osMultiTimeMinRe τ₀ < osMultiTimeMinRe τ₀ := by linarith
      exact (h1.trans_lt h2).trans_le (osMultiTimeMinRe_le_apply τ₀ k)
    have h_open_prod : IsOpen ((Set.univ : Set (Fin (m + 1) → Fin 3 → ℝ)) ×ˢ V) :=
      isOpen_univ.prod hV_open
    have h_cont_prod : ContinuousOn
        (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
          osMultiTimeH hOS hcluster hdamped (m + 1) α p.1 p.2)
        (Set.univ ×ˢ V) :=
      ((continuousOn_osMultiTimeSlice hOS hcluster hdamped m α ε₀ hε₀).mono
        (Set.prod_mono Set.Subset.rfl (fun _ hτ k => (hτ k).le))).congr
        (fun p hp => osMultiTimeH_eq_slice hOS hcluster hdamped m α p.1 p.2 ε₀ hε₀
          (fun k => (hp.2 k).le))
    exact (h_cont_prod.continuousAt (h_open_prod.mem_nhds ⟨trivial, hτ₀_mem⟩)).continuousWithinAt

theorem osMultiTimeH_real_eq_schwinger {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (_ : x ∈ orderedEuclidN n),
      osMultiTimeH hOS hcluster hdamped n α (fun i => spatialPart (x i))
        (fun k : Fin (n - 1) =>
          ((x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 : ℝ) : ℂ)) =
        𝒮 n α x
  | 0, α, x, _ => by
      dsimp [osMultiTimeH]
      congr 1
      exact Subsingleton.elim 0 x
  | m + 1, α, x, hx => by
      let τ_x : Fin m → ℂ := fun k => ((x k.succ 0 - x k.castSucc 0 : ℝ) : ℂ)
      have h_tau_eq : (fun k : Fin m =>
          ((x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 : ℝ) : ℂ)) = τ_x := by
        ext k
        rfl
      change osMultiTimeH hOS hcluster hdamped (m + 1) α (fun i => spatialPart (x i))
          (fun k : Fin m => ((x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 : ℝ) : ℂ)) =
        𝒮 (m + 1) α x
      rw [h_tau_eq]
      have hτ_pos : ∀ k : Fin m, 0 < (τ_x k).re := by
        intro k
        change 0 < x k.succ 0 - x k.castSucc 0
        have hlt : (k.castSucc).val + 1 < m + 1 := by dsimp; omega
        have h_succ : (⟨(k.castSucc).val + 1, hlt⟩ : Fin (m + 1)) = k.succ := by ext; rfl
        have hstep := hx k.castSucc hlt
        rw [h_succ] at hstep
        linarith
      have hpos : 0 < osMultiTimeMinRe τ_x := (osMultiTimeMinRe_pos_iff τ_x).mpr hτ_pos
      rw [osMultiTimeH_eq_slice hOS hcluster hdamped m α (fun i => spatialPart (x i))
          τ_x (osMultiTimeEps τ_x) (osMultiTimeEps_pos hpos)
          (fun k => two_mul_osMultiTimeEps_le hpos k)]
      exact osMultiTimeSlice_real_eq_schwinger hOS hcluster hdamped m α x hx
        (osMultiTimeEps τ_x) (osMultiTimeEps_pos hpos)
        (fun k => two_mul_osMultiTimeEps_le hpos k)

theorem osMultiTimeH_spatial_shift {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ)
      (τ : Fin (n - 1) → ℂ) (a : Fin 3 → ℝ),
      osMultiTimeH hOS hcluster hdamped n α (fun i => x_sp i + a) τ =
        osMultiTimeH hOS hcluster hdamped n α x_sp τ
  | 0, _, _, _, _ => rfl
  | m + 1, α, x_sp, τ, a => by
      dsimp [osMultiTimeH]
      split_ifs with hpos
      · exact osMultiTimeSlice_spatial_shift hOS hcluster hdamped m α x_sp τ
          (osMultiTimeEps τ) (osMultiTimeEps_pos hpos) a
      · rfl

theorem osMultiTimeH_spinorRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (n : ℕ) (U : SU2) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ)
      (τ : Fin (n - 1) → ℂ),
      osMultiTimeH hOS hcluster hdamped n α (fun i => euclidSpatialRot U (x_sp i)) τ =
        ∑ β : Fin n → ι,
          (∏ i : Fin n, osSpinorRotMatrix R U (α i) (β i)) *
            osMultiTimeH hOS hcluster hdamped n β x_sp τ
  | 0, U, α, _, _ => by
      dsimp [osMultiTimeH]
      rw [Finset.univ_unique, Finset.sum_singleton]
      have h_prod : (∏ i : Fin 0, osSpinorRotMatrix R U (α i) ((default : Fin 0 → ι) i)) = 1 :=
        Finset.prod_eq_one (fun i _ => Fin.elim0 i)
      have h_eq : (default : Fin 0 → ι) = α := Subsingleton.elim _ _
      rw [h_prod, one_mul, h_eq]
  | m + 1, U, α, x_sp, τ => by
      dsimp [osMultiTimeH]
      split_ifs with hpos
      · exact osMultiTimeSlice_spinorRot hOS hcluster hdamped m U α x_sp τ
          (osMultiTimeEps τ) (osMultiTimeEps_pos hpos)
      · symm
        exact Finset.sum_eq_zero (fun _ _ => mul_zero _)

lemma norm_osMultiTimeState_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    {C₀ : ℝ} {K : ℕ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε)
      (x : OSHilbert hOS.toReflectionPositiveData),
      ‖osDampedFieldCLM hOS.toReflectionPositiveData hdamped α₀ x_sp ε hε x‖ ≤
        C₀ * (1 + ε⁻¹) ^ K * ‖x‖) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
      (τ : Fin m → ℂ) (ε : ℝ) (hε : 0 < ε),
      ‖osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε‖ ≤
        (C₀ * (1 + ε⁻¹) ^ K) ^ (m + 1) * ‖osVacuum hOS.toReflectionPositiveData‖
  | 0, α, x_sp, τ, ε, hε => by
      rw [osMultiTimeState_zero, Nat.zero_add, pow_one]
      exact hbd (α 0) (x_sp 0) ε hε (osVacuum hOS.toReflectionPositiveData)
  | m + 1, α, x_sp, τ, ε, hε => by
      rw [osMultiTimeState_succ]
      have h1 := hbd (α 0) (x_sp 0) ε hε
        (osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
          (osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε))
      have h2 : ‖osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
          (osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε)‖ ≤
          ‖osMultiTimeState hOS hcluster hdamped m
            (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε‖ :=
        norm_canonicalOSHolomorphicSemigroupTotal_apply_le
          hOS.toReflectionPositiveData hOS.os1_translation
          (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
            hOS.os1_translation hcluster)
          hOS.os0_smooth _ _
      have h3 := norm_osMultiTimeState_le hOS hcluster hdamped hC₀ hbd m
        (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε
      have h_fac_nonneg : 0 ≤ C₀ * (1 + ε⁻¹) ^ K :=
        mul_nonneg hC₀ (pow_nonneg (by positivity) K)
      calc ‖osDampedFieldCLM hOS.toReflectionPositiveData hdamped (α 0) (x_sp 0) ε hε
            (osClusterSemigroupTotal hOS hcluster (τ 0 - 2 * (ε : ℂ))
              (osMultiTimeState hOS hcluster hdamped m
                (Fin.tail α) (Fin.tail x_sp) (Fin.tail τ) ε hε))‖
          ≤ (C₀ * (1 + ε⁻¹) ^ K) *
              ((C₀ * (1 + ε⁻¹) ^ K) ^ (m + 1) *
                ‖osVacuum hOS.toReflectionPositiveData‖) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) h_fac_nonneg)
        _ = (C₀ * (1 + ε⁻¹) ^ K) ^ (m + 1 + 1) * ‖osVacuum hOS.toReflectionPositiveData‖ := by
            rw [pow_succ' (C₀ * (1 + ε⁻¹) ^ K) (m + 1)]
            ring

theorem exists_osMultiTimeH_growth_bound
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    ∀ (n : ℕ), ∃ (C_n : ℝ) (M_n : ℕ), 0 ≤ C_n ∧
      ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
        (∀ k : Fin (n - 1), 0 < (τ k).re) →
        ‖osMultiTimeH hOS hcluster hdamped n α x_sp τ‖ ≤
          C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹) ^ M_n
  | 0 => by
      refine ⟨‖𝒮 0 Fin.elim0 0‖, 0, norm_nonneg _, fun α x_sp τ _ => ?_⟩
      dsimp [osMultiTimeH]
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      have h_prod : (∏ k : Fin 0, (1 + ((τ k).re)⁻¹) ^ 0) = 1 :=
        Finset.prod_eq_one (fun k _ => Fin.elim0 k)
      rw [hα, h_prod, mul_one]
  | m + 1 => by
      rcases exists_osDampedFieldCLM_bound hOS.toReflectionPositiveData hdamped with
        ⟨C₀, K, hC₀, hbd⟩
      let M_n : ℕ := (m + 1) * K
      let C_n : ℝ := ‖osVacuum hOS.toReflectionPositiveData‖ ^ 2 * C₀ ^ (m + 1) * 4 ^ M_n
      refine ⟨C_n, M_n, by dsimp [C_n]; positivity, fun α x_sp τ hτ => ?_⟩
      have hpos : 0 < osMultiTimeMinRe τ := (osMultiTimeMinRe_pos_iff τ).mpr hτ
      let ε := osMultiTimeEps τ
      have hε : 0 < ε := osMultiTimeEps_pos hpos
      have h_eq : osMultiTimeH hOS hcluster hdamped (m + 1) α x_sp τ =
          osMultiTimeSlice hOS hcluster hdamped m α x_sp τ ε hε :=
        osMultiTimeH_eq_slice hOS hcluster hdamped m α x_sp τ ε hε
          (fun k => two_mul_osMultiTimeEps_le hpos k)
      rw [h_eq]
      unfold osMultiTimeSlice
      have h_state := norm_osMultiTimeState_le hOS hcluster hdamped hC₀ hbd m α x_sp τ ε hε
      have h_inner : ‖⟪osVacuum hOS.toReflectionPositiveData,
          osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε⟫_ℂ‖ ≤
          (‖osVacuum hOS.toReflectionPositiveData‖ ^ 2 * C₀ ^ (m + 1)) * (1 + ε⁻¹) ^ M_n := by
        calc ‖⟪osVacuum hOS.toReflectionPositiveData,
              osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε⟫_ℂ‖
            ≤ ‖osVacuum hOS.toReflectionPositiveData‖ *
                ((C₀ * (1 + ε⁻¹) ^ K) ^ (m + 1) * ‖osVacuum hOS.toReflectionPositiveData‖) :=
              (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left h_state (norm_nonneg _))
          _ = (‖osVacuum hOS.toReflectionPositiveData‖ ^ 2 * C₀ ^ (m + 1)) *
                (1 + ε⁻¹) ^ M_n := by
              dsimp [M_n]
              rw [mul_pow, ← pow_mul, mul_comm K (m + 1)]
              ring
      have h_eps_prod : (1 + ε⁻¹) ^ M_n ≤
          4 ^ M_n * ∏ k : Fin m, (1 + ((τ k).re)⁻¹) ^ M_n := by
        have h1 := pow_le_pow_left₀ (by positivity)
          (one_add_inv_osMultiTimeEps_le τ hτ) M_n
        rw [mul_pow, ← Finset.prod_pow] at h1
        exact h1
      calc ‖⟪osVacuum hOS.toReflectionPositiveData,
            osMultiTimeState hOS hcluster hdamped m α x_sp τ ε hε⟫_ℂ‖
          ≤ (‖osVacuum hOS.toReflectionPositiveData‖ ^ 2 * C₀ ^ (m + 1)) *
              (4 ^ M_n * ∏ k : Fin m, (1 + ((τ k).re)⁻¹) ^ M_n) :=
            h_inner.trans (mul_le_mul_of_nonneg_left h_eps_prod (by positivity))
        _ = C_n * ∏ k : Fin m, (1 + ((τ k).re)⁻¹) ^ M_n := by
            dsimp [C_n]
            ring

end

section Phase2Theme6

open Complex Set

section Phase2LinearGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def OSLinearGrowthCondition (𝒮 : SchwingerFamily ι) : Prop :=
  ∃ (C A : ℝ) (M : ℕ), 0 ≤ C ∧ 1 ≤ A ∧
    ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤
        C * A ^ n * ((n.factorial : ℝ) ^ M) *
          ∏ k : Fin (n - 1),
            (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M

noncomputable def osStarRowBound {R : HolomorphicLorentzRep ι} (S : StarStructure R) : ℝ :=
  1 + ∑ a : ι, ∑ b : ι, ‖S.C a b‖

lemma one_le_osStarRowBound {R : HolomorphicLorentzRep ι} (S : StarStructure R) :
    1 ≤ osStarRowBound S := by
  dsimp [osStarRowBound]
  have hnn : 0 ≤ ∑ a : ι, ∑ b : ι, ‖S.C a b‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

lemma sum_norm_starStructure_le {R : HolomorphicLorentzRep ι} (S : StarStructure R) (a : ι) :
    ∑ b : ι, ‖S.C a b‖ ≤ osStarRowBound S := by
  dsimp [osStarRowBound]
  have h1 : ∑ b : ι, ‖S.C a b‖ ≤ ∑ a' : ι, ∑ b : ι, ‖S.C a' b‖ :=
    Finset.single_le_sum (f := fun a' => ∑ b : ι, ‖S.C a' b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  linarith

lemma sum_prod_norm_starStructure_le {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (k : ℕ) (α : Fin k → ι) :
    (∑ β : Fin k → ι, ∏ i : Fin k, ‖S.C (α i) (β i)‖) ≤ (osStarRowBound S) ^ k := by
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : ι) => ‖S.C (α i) b‖)]
  calc (∏ i : Fin k, ∑ b : ι, ‖S.C (α i) b‖)
      ≤ ∏ _i : Fin k, osStarRowBound S :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun i _ => sum_norm_starStructure_le S (α i))
    _ = (osStarRowBound S) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem osDiagonalKernelBounded_of_linearGrowth
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) {𝒮 : SchwingerFamily ι}
    (hlg : OSLinearGrowthCondition 𝒮) :
    OSDiagonalKernelBounded S 𝒮 := by
  rcases hlg with ⟨C_lg, A_lg, M, hC, hA, hlg_bd⟩
  rintro ⟨j, α, x, hx⟩
  let p₀ : Fin (j + j) → Fin 4 → ℝ := osConcatPoint j j x x
  have hp₀_ord : p₀ ∈ orderedEuclidN (j + j) := osConcatPoint_mem_orderedEuclidN j j hx hx
  let B₀ : ℝ := C_lg * A_lg ^ (j + j) * (((j + j).factorial : ℝ) ^ M) *
    ∏ k : Fin (j + j - 1),
      (1 + (p₀ ⟨k.val + 1, by omega⟩ 0 - p₀ ⟨k.val, by omega⟩ 0)⁻¹) ^ M
  refine ⟨(osStarRowBound S) ^ j * B₀, fun τ hτ => ?_⟩
  let x_τ : Fin j → Fin 4 → ℝ := fun i => x i + euclidTimeVec τ
  let p_τ : Fin (j + j) → Fin 4 → ℝ := osConcatPoint j j x_τ x_τ
  have hx_τ : x_τ ∈ posOrderedEuclidN j := timeShift_mem_posOrderedEuclidN j hx hτ
  have hp_τ_ord : p_τ ∈ orderedEuclidN (j + j) :=
    osConcatPoint_mem_orderedEuclidN j j hx_τ hx_τ
  have hp_τ_time : ∀ m : Fin (j + j),
      p_τ m 0 = if m.val < j then p₀ m 0 - τ else p₀ m 0 + τ := by
    intro m
    by_cases hm : m.val < j
    · have hm_eq : m = Fin.castAdd j ⟨m.val, hm⟩ := by ext; rfl
      rw [ite_eq_left hm, hm_eq]
      dsimp only [p_τ, p₀, x_τ]
      rw [osConcatPoint_castAdd, osConcatPoint_castAdd, euclidTimeReflect_add,
        euclidTimeReflect_euclidTimeVec]
      simp [euclidTimeVec]
      ring
    · have h_ge : j ≤ m.val := by omega
      have hm_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
        ext; dsimp; omega
      rw [ite_eq_right hm, hm_eq]
      dsimp only [p_τ, p₀, x_τ]
      rw [osConcatPoint_natAdd, osConcatPoint_natAdd]
      simp [euclidTimeVec]
  have h_prod_le : (∏ k : Fin (j + j - 1),
        (1 + (p_τ ⟨k.val + 1, by omega⟩ 0 - p_τ ⟨k.val, by omega⟩ 0)⁻¹) ^ M) ≤
      ∏ k : Fin (j + j - 1),
        (1 + (p₀ ⟨k.val + 1, by omega⟩ 0 - p₀ ⟨k.val, by omega⟩ 0)⁻¹) ^ M := by
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · have hk_lt := hp_τ_ord ⟨k.val, by omega⟩ (by dsimp; omega)
      have hd : 0 < p_τ ⟨k.val + 1, by omega⟩ 0 - p_τ ⟨k.val, by omega⟩ 0 := by linarith
      positivity
    · have hk₀_lt := hp₀_ord ⟨k.val, by omega⟩ (by dsimp; omega)
      have hd₀ : 0 < p₀ ⟨k.val + 1, by omega⟩ 0 - p₀ ⟨k.val, by omega⟩ 0 := by linarith
      have hd_le : p₀ ⟨k.val + 1, by omega⟩ 0 - p₀ ⟨k.val, by omega⟩ 0 ≤
          p_τ ⟨k.val + 1, by omega⟩ 0 - p_τ ⟨k.val, by omega⟩ 0 := by
        rw [hp_τ_time ⟨k.val + 1, by omega⟩, hp_τ_time ⟨k.val, by omega⟩]
        dsimp only
        split_ifs <;> first | omega | linarith
      have h_inv := inv_anti₀ hd₀ hd_le
      have hk_τ_lt := hp_τ_ord ⟨k.val, by omega⟩ (by dsimp; omega)
      have hd_τ : 0 < p_τ ⟨k.val + 1, by omega⟩ 0 - p_τ ⟨k.val, by omega⟩ 0 := by linarith
      exact pow_le_pow_left₀ (by positivity) (by linarith) M
  have hS_le : ∀ β : Fin j → ι, ‖𝒮 (j + j) (osConcatIdx j j β α) p_τ‖ ≤ B₀ := by
    intro β
    exact (hlg_bd (j + j) (osConcatIdx j j β α) p_τ hp_τ_ord).trans
      (mul_le_mul_of_nonneg_left h_prod_le (by positivity))
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans (hS_le α)
  dsimp only [osKernel, osConfigTimeShift]
  calc ‖∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
          𝒮 (j + j) (osConcatIdx j j β α) p_τ‖
      ≤ ∑ β : Fin j → ι, ‖(∏ i : Fin j, S.C (α i) (β i)) *
          𝒮 (j + j) (osConcatIdx j j β α) p_τ‖ := norm_sum_le _ _
    _ ≤ ∑ β : Fin j → ι, (∏ i : Fin j, ‖S.C (α i) (β i)‖) * B₀ := by
        refine Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (hS_le β)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∑ β : Fin j → ι, ∏ i : Fin j, ‖S.C (α i) (β i)‖) * B₀ := (Finset.sum_mul _ _ _).symm
    _ ≤ (osStarRowBound S) ^ j * B₀ :=
        mul_le_mul_of_nonneg_right (sum_prod_norm_starStructure_le S j α) hB₀_nn

theorem osContractionCondition_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (hlg : OSLinearGrowthCondition 𝒮) :
    OSContractionCondition hOS.toReflectionPositiveData :=
  osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
    hOS.os1_translation (osDiagonalKernelBounded_of_linearGrowth S hlg)

noncomputable def osContractionSemigroupTotal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData) (z : ℂ) :
    OSHilbert hOS.toReflectionPositiveData →L[ℂ] OSHilbert hOS.toReflectionPositiveData :=
  canonicalOSHolomorphicSemigroupTotal hOS.toReflectionPositiveData
    hOS.os1_translation hcontr hOS.os0_smooth z

noncomputable def osLeftState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (x : posOrderedEuclidN j) : OSHilbert D :=
  ∑ γ : Fin j → ι, (∏ i : Fin j, S.C (α i) (γ i)) • osBasis D ⟨j, (γ, x)⟩

lemma inner_osLeftState_osBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j k : ℕ) (α : Fin j → ι)
    (x : posOrderedEuclidN j) (β : Fin k → ι) (y : posOrderedEuclidN k) :
    ⟪osLeftState D j α x, osBasis D ⟨k, (β, y)⟩⟫_ℂ =
      D.𝒮 (j + k) (osConcatIdx j k α β) (osConcatPoint j k x.val y.val) := by
  dsimp only [osLeftState]
  rw [sum_inner]
  simp_rw [inner_smul_left]
  have h_in : ∀ γ : Fin j → ι,
      ⟪osBasis D ⟨j, (γ, x)⟩, osBasis D ⟨k, (β, y)⟩⟫_ℂ =
        osKernel S D.𝒮 ⟨j, (γ, x)⟩ ⟨k, (β, y)⟩ :=
    fun γ => inner_osBasis D ⟨j, (γ, x)⟩ ⟨k, (β, y)⟩
  simp_rw [h_in]
  dsimp only [osKernel]
  have h_rearrange :
      (∑ γ : Fin j → ι,
        (starRingEnd ℂ) (∏ i : Fin j, S.C (α i) (γ i)) *
          ∑ δL : Fin j → ι,
            (∏ i : Fin j, S.C (γ i) (δL i)) *
              D.𝒮 (j + k) (osConcatIdx j k δL β) (osConcatPoint j k x.val y.val)) =
      ∑ δL : Fin j → ι,
        (∑ γ : Fin j → ι, ∏ i : Fin j, star (S.C (α i) (γ i)) * S.C (γ i) (δL i)) *
          D.𝒮 (j + k) (osConcatIdx j k δL β) (osConcatPoint j k x.val y.val) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δL _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  rw [h_rearrange]
  simp_rw [sum_prod_star_C_mul_C S j α]
  simp

lemma inner_osLeftState_self {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j : ℕ) (α : Fin j → ι) (x : posOrderedEuclidN j) :
    ⟪osLeftState D j α x, osLeftState D j α x⟫_ℂ =
      ∑ γ : Fin j → ι, (∏ i : Fin j, S.C (α i) (γ i)) *
        D.𝒮 (j + j) (osConcatIdx j j α γ) (osConcatPoint j j x.val x.val) := by
  conv_lhs => rhs; unfold osLeftState
  rw [inner_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [inner_smul_right, inner_osLeftState_osBasis]

lemma norm_sq_osLeftState_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j : ℕ) (α : Fin j → ι) (x : posOrderedEuclidN j)
    {B : ℝ} (hB : 0 ≤ B)
    (h_bd : ∀ γ : Fin j → ι,
      ‖D.𝒮 (j + j) (osConcatIdx j j α γ) (osConcatPoint j j x.val x.val)‖ ≤ B) :
    ‖osLeftState D j α x‖ ^ 2 ≤ (osStarRowBound S) ^ j * B := by
  have h_norm : ‖osLeftState D j α x‖ ^ 2 = ‖⟪osLeftState D j α x, osLeftState D j α x⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h_norm, inner_osLeftState_self]
  calc ‖∑ γ : Fin j → ι, (∏ i : Fin j, S.C (α i) (γ i)) *
          D.𝒮 (j + j) (osConcatIdx j j α γ) (osConcatPoint j j x.val x.val)‖
      ≤ ∑ γ : Fin j → ι, ‖(∏ i : Fin j, S.C (α i) (γ i)) *
          D.𝒮 (j + j) (osConcatIdx j j α γ) (osConcatPoint j j x.val x.val)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ γ : Fin j → ι, (∏ i : Fin j, ‖S.C (α i) (γ i)‖) * B := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (h_bd γ) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∑ γ : Fin j → ι, ∏ i : Fin j, ‖S.C (α i) (γ i)‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (osStarRowBound S) ^ j * B :=
        mul_le_mul_of_nonneg_right (sum_prod_norm_starStructure_le S j α) hB

lemma norm_sq_osBasis_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (k : ℕ) (β : Fin k → ι) (y : posOrderedEuclidN k)
    {B : ℝ} (hB : 0 ≤ B)
    (h_bd : ∀ γ : Fin k → ι,
      ‖D.𝒮 (k + k) (osConcatIdx k k γ β) (osConcatPoint k k y.val y.val)‖ ≤ B) :
    ‖osBasis D ⟨k, (β, y)⟩‖ ^ 2 ≤ (osStarRowBound S) ^ k * B := by
  let A : OSConfig ι := ⟨k, (β, y)⟩
  have h_norm : ‖osBasis D A‖ ^ 2 = ‖⟪osBasis D A, osBasis D A⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  change ‖osBasis D A‖ ^ 2 ≤ (osStarRowBound S) ^ k * B
  rw [h_norm, inner_osBasis, osKernel]
  calc ‖∑ γ : Fin k → ι, (∏ i : Fin k, S.C (β i) (γ i)) *
          D.𝒮 (k + k) (osConcatIdx k k γ β) (osConcatPoint k k y.val y.val)‖
      ≤ ∑ γ : Fin k → ι, ‖(∏ i : Fin k, S.C (β i) (γ i)) *
          D.𝒮 (k + k) (osConcatIdx k k γ β) (osConcatPoint k k y.val y.val)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ γ : Fin k → ι, (∏ i : Fin k, ‖S.C (β i) (γ i)‖) * B := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (h_bd γ) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∑ γ : Fin k → ι, ∏ i : Fin k, ‖S.C (β i) (γ i)‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (osStarRowBound S) ^ k * B :=
        mul_le_mul_of_nonneg_right (sum_prod_norm_starStructure_le S k β) hB

end Phase2LinearGrowth

section Phase2HilbertAnalytic

lemma continuousOn_intervalIntegral_of_continuousOn_prod {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X]
    {W : Set X} {a b C : ℝ} (hab : a ≤ b) {g : X → ℝ → ℂ}
    (hg_cont : ContinuousOn (fun q : X × ℝ => g q.1 q.2) (W ×ˢ Set.uIcc a b))
    (hg_bdd : ∀ p ∈ W, ∀ θ ∈ Set.Ioc a b, ‖g p θ‖ ≤ C) :
    ContinuousOn (fun p : X => ∫ θ in a..b, g p θ) W := by
  have h_eq_set : (fun p : X => ∫ θ in a..b, g p θ) = fun p => ∫ θ in Set.Ioc a b, g p θ := by
    ext p; exact intervalIntegral.integral_of_le hab
  rw [h_eq_set]
  have h_int_b : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioc a b)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine MeasureTheory.continuousOn_of_dominated ?_ ?_ h_int_b ?_
  · intro p hp
    have hc : ContinuousOn (fun θ : ℝ => g p θ) (Set.uIcc a b) :=
      hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hp, hθ⟩
    exact (hc.aestronglyMeasurable_of_isCompact isCompact_uIcc measurableSet_uIcc).mono_set
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)
  · intro p hp
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ =>
      hg_bdd p hp θ hθ)
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
    exact hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun p hp => ⟨hp, Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hθ)⟩

private lemma deriv_snd_loc_eq_circleIntegral {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    (hF_diff2 : ∀ u ∈ U, DifferentiableOn ℂ (fun v => F u v) V)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    ∃ ρ > (0 : ℝ), Metric.closedBall u₀ (2 * ρ) ⊆ U ∧ Metric.closedBall v₀ (2 * ρ) ⊆ V ∧
      ∃ B ≥ (0 : ℝ),
        (∀ u ∈ Metric.closedBall u₀ (2 * ρ), ∀ v ∈ Metric.closedBall v₀ (2 * ρ), ‖F u v‖ ≤ B) ∧
        (∀ u ∈ Metric.ball u₀ ρ, ∀ v ∈ Metric.ball v₀ ρ,
          deriv (fun w => F u w) v =
            (2 * Real.pi * I : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (I * ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)) *
                  (((v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - v) ^ 2)⁻¹ *
                    F u (v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)))) := by
  rcases Metric.isOpen_iff.mp hU u₀ hu₀ with ⟨r₁, hr₁, hsub₁⟩
  rcases Metric.isOpen_iff.mp hV v₀ hv₀ with ⟨r₂, hr₂, hsub₂⟩
  let ρ : ℝ := min r₁ r₂ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hcbU : Metric.closedBall u₀ (2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith [min_le_left r₁ r₂])).trans hsub₁
  have hcbV : Metric.closedBall v₀ (2 * ρ) ⊆ V :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith [min_le_right r₁ r₂])).trans hsub₂
  have hK_comp : IsCompact (Metric.closedBall u₀ (2 * ρ) ×ˢ Metric.closedBall v₀ (2 * ρ)) :=
    (isCompact_closedBall u₀ (2 * ρ)).prod (isCompact_closedBall v₀ (2 * ρ))
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
    (hF.continuousOn.mono (Set.prod_mono hcbU hcbV))
  refine ⟨ρ, hρ, hcbU, hcbV, max B 0, le_max_right _ _,
    fun u hu v hv => (hB (u, v) ⟨hu, hv⟩).trans (le_max_left _ _), fun u hu v hv => ?_⟩
  have huU : u ∈ U :=
    hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
  have hv_ball : v ∈ Metric.ball v₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) hv
  have h_cauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    hV hcbV (hF_diff2 u huU) hv_ball
  rw [← h_cauchy, smul_eq_mul, circleIntegral]
  refine congrArg ((2 * Real.pi * I : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => ?_)
  simp only [circleMap, deriv_circleMap, smul_eq_mul]
  ring

private lemma continuousOn_deriv_snd_of_differentiableOn_prod {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    (hF_diff2 : ∀ u ∈ U, DifferentiableOn ℂ (fun v => F u v) V) :
    ContinuousOn (fun p : ℂ × ℂ => deriv (fun w => F p.1 w) p.2) (U ×ˢ V) := by
  intro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩
  obtain ⟨ρ, hρ, hcbU, hcbV, B, hB, hF_bdd, h_eq⟩ :=
    deriv_snd_loc_eq_circleIntegral hU hV hF hF_diff2 hu₀ hv₀
  let W : Set (ℂ × ℂ) := Metric.ball u₀ ρ ×ˢ Metric.ball v₀ ρ
  have hW_open : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  let g : (ℂ × ℂ) → ℝ → ℂ := fun p θ =>
    (I * ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)) *
      (((v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - p.2) ^ 2)⁻¹ *
        F p.1 (v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)))
  have hg_cont : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => g q.1 q.2)
      (W ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have h_circ_cont : Continuous (fun θ : ℝ => v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    have h_denom_ne : ∀ q ∈ W ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi),
        (v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑q.2 * I) - q.1.2) ^ 2 ≠ 0 := by
      rintro ⟨⟨u, v⟩, θ⟩ ⟨⟨_, hv⟩, _⟩
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun h_eq => ?_)
      have h1 : ‖v - v₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have h2 : ‖v - v₀‖ = 2 * ρ := by
        dsimp only at h_eq
        have : v - v₀ = ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) := by
          rw [← h_eq]; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hF_comp : ContinuousOn
        (fun q : (ℂ × ℂ) × ℝ => F q.1.1 (v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑q.2 * I)))
        (W ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
      refine hF.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk (h_circ_cont.comp
          continuous_snd)).continuousOn
        fun q hq => ⟨hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith)
          hq.1.1)),
          hcbV ?_⟩
      dsimp only [Function.comp_apply]
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
    have h_pre : ContinuousOn
        (fun q : (ℂ × ℂ) × ℝ => I * ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑q.2 * I))
        (W ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
    have h_inv : ContinuousOn
        (fun q : (ℂ × ℂ) × ℝ => ((v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑q.2 * I) - q.1.2) ^ 2)⁻¹)
        (W ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      (((h_circ_cont.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).pow
        2).continuousOn.inv₀
        h_denom_ne
    exact h_pre.mul (h_inv.mul hF_comp)
  have h_int_cont : ContinuousOn (fun p : ℂ × ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) W := by
    refine continuousOn_intervalIntegral_of_continuousOn_prod (by positivity) hg_cont
      (C := 2 * ρ * ((ρ ^ 2)⁻¹ * B)) fun p hp θ _ => ?_
    have h_dist_ge : ρ ≤ ‖v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - p.2‖ := by
      have h1 : ‖p.2 - v₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
      have h2 : ‖((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)‖ = 2 * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h3 : v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - p.2 =
          ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - (p.2 - v₀) := by ring
      rw [h3]
      linarith [norm_sub_norm_le (((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)) (p.2 - v₀)]
    have h_inv_le : ‖((v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) - p.2) ^ 2)⁻¹‖ ≤
        (ρ ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le h_dist_ge 2)
    have hF_le : ‖F p.1 (v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I))‖ ≤ B := by
      refine hF_bdd p.1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith)
        hp.1)) _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h_inv_le hF_le (norm_nonneg _) (by positivity)) (by positivity)
  have h_ca : ContinuousAt (fun p : ℂ × ℂ => (2 * Real.pi * I : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) (u₀, v₀) :=
    (continuousOn_const.mul h_int_cont).continuousAt
      (hW_open.mem_nhds ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩)
  have h_ev : (fun p : ℂ × ℂ => deriv (fun w => F p.1 w) p.2) =ᶠ[𝓝 (u₀, v₀)]
      fun p => (2 * Real.pi * I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ :=
    Filter.eventually_of_mem
      (hW_open.mem_nhds ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩)
      fun p hp => h_eq p.1 hp.1 p.2 hp.2
  exact (h_ca.congr h_ev.symm).continuousWithinAt

private lemma differentiableAt_deriv_snd_left {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    (hF_diff1 : ∀ v ∈ V, DifferentiableOn ℂ (fun u => F u v) U)
    (hF_diff2 : ∀ u ∈ U, DifferentiableOn ℂ (fun v => F u v) V)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    DifferentiableAt ℂ (fun u => deriv (fun w => F u w) v₀) u₀ := by
  obtain ⟨ρ, hρ, hcbU, hcbV, B, hB, hF_bdd, h_eq⟩ :=
    deriv_snd_loc_eq_circleIntegral hU hV hF hF_diff2 hu₀ hv₀
  let c : ℝ → ℂ := fun θ => v₀ + ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)
  let K_pre : ℝ → ℂ := fun θ =>
    (I * ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I)) * (((c θ - v₀) ^ 2)⁻¹)
  have hK_pre_norm : ∀ θ : ℝ, ‖K_pre θ‖ = (2 * ρ)⁻¹ := by
    intro θ
    have hc : c θ - v₀ = ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) := by dsimp [c]; ring
    dsimp [K_pre]
    rw [hc, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
      norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
    field_simp [h2ρ.ne']
  have hK_pre_cont : Continuous K_pre := by
    have hc : ∀ θ : ℝ, c θ - v₀ = ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) := fun θ => by
      dsimp [c]; ring
    have h_eq' : K_pre = fun θ : ℝ => I * (((2 * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ := by
      ext θ; dsimp [K_pre]; rw [hc]
      have hne : ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
      field_simp [hne]
    rw [h_eq']
    exact continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).inv₀ fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _))
  have hc_mem : ∀ θ : ℝ, c θ ∈ Metric.closedBall v₀ (2 * ρ) := fun θ => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : c θ - v₀ = ((2 * ρ : ℝ) : ℂ) * Complex.exp (↑θ * I) := by dsimp [c]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_deriv_bd : ∀ u ∈ Metric.ball u₀ ρ, ∀ θ : ℝ,
      ‖deriv (fun u' => F u' (c θ)) u‖ ≤ B / ρ := fun u hu θ =>
    norm_deriv_le_of_ball_bound hρ
      ((hF_diff1 (c θ) (hcbV (hc_mem θ))).mono (Metric.ball_subset_closedBall.trans hcbU))
      (fun u' hu' => hF_bdd u' (Metric.ball_subset_closedBall hu') (c θ) (hc_mem θ)) hu
  let G_int : ℂ → ℝ → ℂ := fun u θ => K_pre θ * F u (c θ)
  let G'_int : ℂ → ℝ → ℂ := fun u θ => K_pre θ * deriv (fun u' => F u' (c θ)) u
  have h_meas_G : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (G_int u) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    filter_upwards [Metric.ball_mem_nhds u₀ hρ] with u hu
    have huU : u ∈ U :=
      hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
    have hFc : Continuous (fun θ : ℝ => F u (c θ)) :=
      (hF_diff2 u huU).continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
        fun θ => hcbV (hc_mem θ)
    exact (hK_pre_cont.mul hFc).aestronglyMeasurable
  have h_int_G0 : IntervalIntegrable (G_int u₀) volume 0 (2 * Real.pi) := by
    have hFc : Continuous (fun θ : ℝ => F u₀ (c θ)) :=
      (hF_diff2 u₀ hu₀).continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
        fun θ => hcbV (hc_mem θ)
    exact (hK_pre_cont.mul hFc).intervalIntegrable _ _
  have h_meas_G' : AEStronglyMeasurable (G'_int u₀)
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    have h_d_meas : Measurable (fun θ : ℝ => deriv (fun u' => F u' (c θ)) u₀) := by
      refine measurable_deriv_of_continuous_on_ball hρ (fun u hu => ?_) (fun θ => ?_)
      · have huU : u ∈ U := hcbU (Metric.ball_subset_closedBall hu)
        exact (hF_diff2 u huU).continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
          fun θ => hcbV (hc_mem θ)
      · exact (hF_diff1 (c θ) (hcbV (hc_mem θ))).differentiableAt (hU.mem_nhds hu₀)
    exact (hK_pre_cont.measurable.mul h_d_meas).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ u ∈ Metric.ball u₀ ρ, ‖G'_int u θ‖ ≤ (2 * ρ)⁻¹ * (B / ρ) :=
    Filter.Eventually.of_forall fun θ _ u hu => by
      dsimp [G'_int]
      rw [norm_mul, hK_pre_norm]
      exact mul_le_mul_of_nonneg_left (hF_deriv_bd u hu θ) (by positivity)
  have h_deriv : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ u ∈ Metric.ball u₀ ρ, HasDerivAt (fun u' => G_int u' θ) (G'_int u θ) u :=
    Filter.Eventually.of_forall fun θ _ u hu => by
      have huU : u ∈ U :=
        hcbU (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
      have hda : DifferentiableAt ℂ (fun u' => F u' (c θ)) u :=
        (hF_diff1 (c θ) (hcbV (hc_mem θ))).differentiableAt (hU.mem_nhds huU)
      exact hda.hasDerivAt.const_mul (K_pre θ)
  have h_int_da : DifferentiableAt ℂ (fun u => ∫ θ in (0 : ℝ)..(2 * Real.pi), G_int u θ) u₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u₀ hρ) h_meas_G h_int_G0 h_meas_G' h_bound
      intervalIntegrable_const h_deriv).2.differentiableAt
  have h_ev : (fun u => deriv (fun w => F u w) v₀) =ᶠ[𝓝 u₀]
      fun u => (2 * Real.pi * I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G_int u θ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hρ) fun u hu => by
      dsimp only
      rw [h_eq u hu v₀ (Metric.mem_ball_self hρ)]
      refine congrArg ((2 * Real.pi * I : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => ?_)
      dsimp [G_int, K_pre, c]; ring
  exact (h_int_da.const_mul _).congr_of_eventuallyEq h_ev

lemma differentiableOn_deriv_snd_of_differentiableOn_prod {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V)) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deriv (fun w => F p.1 w) p.2) (U ×ˢ V) := by
  have h_open : IsOpen (U ×ˢ V) := hU.prod hV
  have hF_diff1 : ∀ v ∈ V, DifferentiableOn ℂ (fun u => F u v) U := fun v hv =>
    hF.comp (differentiable_id.prodMk (differentiable_const v)).differentiableOn fun u hu => ⟨hu,
      hv⟩
  have hF_diff2 : ∀ u ∈ U, DifferentiableOn ℂ (fun v => F u v) V := fun u hu =>
    hF.comp ((differentiable_const u).prodMk differentiable_id).differentiableOn fun v hv => ⟨hu,
      hv⟩
  have h_cont : ContinuousOn (fun p : ℂ × ℂ => deriv (fun w => F p.1 w) p.2) (U ×ˢ V) :=
    continuousOn_deriv_snd_of_differentiableOn_prod hU hV hF hF_diff2
  have h_diff_right : ∀ u₀ ∈ U, ∀ v₀ ∈ V,
      DifferentiableAt ℂ (fun v => deriv (fun w => F u₀ w) v) v₀ := fun u₀ hu₀ v₀ hv₀ =>
    (((hF_diff2 u₀ hu₀).analyticOnNhd hV).deriv v₀ hv₀).differentiableAt
  have h_diff_left : ∀ u₀ ∈ U, ∀ v₀ ∈ V,
      DifferentiableAt ℂ (fun u => deriv (fun w => F u w) v₀) u₀ := fun u₀ hu₀ v₀ hv₀ =>
    differentiableAt_deriv_snd_left hU hV hF hF_diff1 hF_diff2 hu₀ hv₀
  let split : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))
  let merge : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin 2 =>
      if i = 0 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ
  have h_sm : ∀ p : ℂ × ℂ, split (merge p) = p := fun p => by
    ext <;> simp [split, merge]
  let W2 : Set (Fin 2 → ℂ) := split ⁻¹' (U ×ˢ V)
  have hW2_open : IsOpen W2 := h_open.preimage split.continuous
  let G2 : (Fin 2 → ℂ) → ℂ := fun z => deriv (fun w => F (z 0) w) (z 1)
  have hG2_cont : ContinuousOn G2 W2 :=
    h_cont.comp split.continuous.continuousOn fun _ hz => hz
  have hG2_holo : DifferentiableOn ℂ G2 W2 := by
    refine osgood_nd 2 hW2_open G2 hG2_cont fun z hz m => ?_
    fin_cases m
    · dsimp only
      have h_fun : (fun w => G2 (Function.update z 0 w)) =
        fun w => deriv (fun w' => F w w') (z 1) := by
        ext w; simp [G2]
      change DifferentiableAt ℂ (fun w => G2 (Function.update z 0 w)) (z 0)
      rw [h_fun]
      exact h_diff_left (z 0) hz.1 (z 1) hz.2
    · dsimp only
      have h_fun : (fun w => G2 (Function.update z 1 w)) =
        fun w => deriv (fun w' => F (z 0) w') w := by
        ext w; simp [G2]
      change DifferentiableAt ℂ (fun w => G2 (Function.update z 1 w)) (z 1)
      rw [h_fun]
      exact h_diff_right (z 0) hz.1 (z 1) hz.2
  have h_comp := hG2_holo.comp merge.differentiable.differentiableOn
    fun p hp => by change split (merge p) ∈ U ×ˢ V; rwa [h_sm]
  refine h_comp.congr fun p _ => ?_
  simp [Function.comp_apply, G2, merge]

lemma differentiableOn_iteratedDeriv_prod {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V)) :
    ∀ n m : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => iteratedDeriv n (fun u => iteratedDeriv m (fun v => F u v) p.2) p.1)
      (U ×ˢ V) := by
  have h_inner : ∀ m : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => iteratedDeriv m (fun v => F p.1 v) p.2) (U ×ˢ V) := by
    intro m
    induction m with
    | zero => simpa using hF
    | succ m ih =>
      have h1 := differentiableOn_deriv_snd_of_differentiableOn_prod hU hV
        (F := fun u v => iteratedDeriv m (fun w => F u w) v) ih
      refine h1.congr fun p _ => ?_
      simp [iteratedDeriv_succ]
  intro n m
  let G : ℂ → ℂ → ℂ := fun v u => iteratedDeriv m (fun w => F u w) v
  have hG : DifferentiableOn ℂ (fun p : ℂ × ℂ => G p.1 p.2) (V ×ˢ U) := by
    let swap : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
    exact (h_inner m).comp swap.differentiable.differentiableOn fun p hp => ⟨hp.2, hp.1⟩
  have h_outer : ∀ n' : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => iteratedDeriv n' (fun u => G p.1 u) p.2) (V ×ˢ U) := by
    intro n'
    induction n' with
    | zero => simpa using hG
    | succ n' ih =>
      have h1 := differentiableOn_deriv_snd_of_differentiableOn_prod hV hU
        (F := fun v u => iteratedDeriv n' (fun w => G v w) u) ih
      refine h1.congr fun p _ => ?_
      simp [iteratedDeriv_succ]
  let swap : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  exact (h_outer n).comp swap.differentiable.differentiableOn fun p hp => ⟨hp.2, hp.1⟩

lemma tendsto_mixed_diffQuot_of_holo_prod {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    Tendsto
      (fun p : ℂ × ℂ =>
        (p.1 * p.2)⁻¹ * (F (u₀ + p.1) (v₀ + p.2) - F (u₀ + p.1) v₀ - F u₀ (v₀ + p.2) + F u₀ v₀))
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ))
      (𝓝 (deriv (fun u => deriv (fun v => F u v) v₀) u₀)) := by
  have hF1 : DifferentiableOn ℂ (fun p : ℂ × ℂ => deriv (fun v => F p.1 v) p.2) (U ×ˢ V) :=
    differentiableOn_deriv_snd_of_differentiableOn_prod hU hV hF
  have hF11 : DifferentiableOn ℂ
      (fun p : ℂ × ℂ => deriv (fun u => deriv (fun v => F u v) p.2) p.1) (U ×ˢ V) := by
    have h := differentiableOn_iteratedDeriv_prod hU hV hF 1 1
    refine h.congr fun p _ => ?_
    simp [iteratedDeriv_one]
  let L : ℂ := deriv (fun u => deriv (fun v => F u v) v₀) u₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_cont11 : ContinuousAt
      (fun p : ℂ × ℂ => deriv (fun u => deriv (fun v => F u v) p.2) p.1) (u₀, v₀) :=
    (hF11 (u₀, v₀) ⟨hu₀, hv₀⟩).continuousWithinAt.continuousAt ((hU.prod hV).mem_nhds ⟨hu₀, hv₀⟩)
  rcases Metric.isOpen_iff.mp hU u₀ hu₀ with ⟨r₀, hr₀, hr₀_sub⟩
  rcases Metric.isOpen_iff.mp hV v₀ hv₀ with ⟨r₀', hr₀', hr₀'_sub⟩
  rcases Metric.tendsto_nhds.mp h_cont11 (ε / 2) (by positivity) |>
      (fun h => Metric.mem_nhds_iff.mp h) with ⟨r₁, hr₁, hr₁_sub⟩
  let r : ℝ := min (min r₀ r₀') r₁
  have hr : 0 < r := lt_min (lt_min hr₀ hr₀') hr₁
  have h_mem : (Metric.ball (0 : ℂ) r \ {0}) ×ˢ (Metric.ball (0 : ℂ) r \ {0}) ∈
      𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ) :=
    Filter.prod_mem_prod (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
      (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
  filter_upwards [h_mem] with ⟨h₁, h₂⟩ ⟨⟨hh₁_b, hh₁_ne⟩, ⟨hh₂_b, hh₂_ne⟩⟩
  have hh₁_r : ‖h₁‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh₁_b
  have hh₂_r : ‖h₂‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh₂_b
  let ψ : ℝ → ℝ → ℂ := fun t s =>
    deriv (fun u => deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂)) (u₀ + (t : ℂ) * h₁)
  have h_in_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      u₀ + (t : ℂ) * h₁ ∈ Metric.ball u₀ r ∧ v₀ + (s : ℂ) * h₂ ∈ Metric.ball v₀ r := by
    intro t ht s hs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hh₁_r
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh₂_r
  have h_ftc_s : ∀ u ∈ U,
      F u (v₀ + h₂) - F u v₀ =
        h₂ * ∫ s in (0 : ℝ)..1, deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂) := by
    intro u hu
    have h_diff_v : DifferentiableOn ℂ (fun v => F u v) V :=
      hF.comp ((differentiable_const u).prodMk differentiable_id).differentiableOn fun v hv => ⟨hu,
        hv⟩
    have h_hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s' : ℝ => F u (v₀ + (s' : ℂ) * h₂))
          (h₂ * deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂)) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hv_s : v₀ + (s : ℂ) * h₂ ∈ V :=
        hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
          (h_in_ball 0 ⟨le_rfl, zero_le_one⟩ s hs).2)
      have h1 : HasDerivAt (fun v : ℂ => F u v) (deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂))
          (v₀ + (s : ℂ) * h₂) := (h_diff_v.differentiableAt (hV.mem_nhds hv_s)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℂ => v₀ + w * h₂) h₂ (s : ℂ) := by
        simpa using ((hasDerivAt_id (s : ℂ)).mul_const h₂).const_add v₀
      have h3 := (h1.comp (s : ℂ) h2).comp_ofReal
      simpa [mul_comm] using h3
    have h_int : IntervalIntegrable (fun s : ℝ => h₂ * deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have h_lin : Continuous (fun s : ℝ => (u, v₀ + (s : ℂ) * h₂)) :=
        continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const))
      exact continuousOn_const.mul (hF1.continuousOn.comp
        (g := fun p : ℂ × ℂ => deriv (fun v => F p.1 v) p.2)
        (f := fun s : ℝ => (u, v₀ + (s : ℂ) * h₂))
        h_lin.continuousOn fun s hs =>
        ⟨hu, hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
          (h_in_ball 0 ⟨le_rfl, zero_le_one⟩ s hs).2)⟩)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt h_hd h_int
    rw [intervalIntegral.integral_const_mul] at h_eq
    simpa using h_eq.symm
  have h_ftc_t : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun v => F (u₀ + h₁) v) (v₀ + (s : ℂ) * h₂) -
        deriv (fun v => F u₀ v) (v₀ + (s : ℂ) * h₂) =
        h₁ * ∫ t in (0 : ℝ)..1, ψ t s := by
    intro s hs
    have hv_s : v₀ + (s : ℂ) * h₂ ∈ V :=
      hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
        (h_in_ball 0 ⟨le_rfl, zero_le_one⟩ s hs).2)
    have h_diff_u : DifferentiableOn ℂ (fun u => deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂)) U :=
      hF1.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn fun u hu =>
        ⟨hu, hv_s⟩
    have h_hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t' : ℝ => deriv (fun v => F (u₀ + (t' : ℂ) * h₁) v) (v₀ + (s : ℂ) * h₂))
          (h₁ * ψ t s) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hu_t : u₀ + (t : ℂ) * h₁ ∈ U :=
        hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
          (h_in_ball t ht s hs).1)
      have h1 : HasDerivAt (fun u : ℂ => deriv (fun v => F u v) (v₀ + (s : ℂ) * h₂)) (ψ t s)
          (u₀ + (t : ℂ) * h₁) := (h_diff_u.differentiableAt (hU.mem_nhds hu_t)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℂ => u₀ + w * h₁) h₁ (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const h₁).const_add u₀
      have h3 := (h1.comp (t : ℂ) h2).comp_ofReal
      simpa [mul_comm] using h3
    have h_int : IntervalIntegrable (fun t : ℝ => h₁ * ψ t s) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have h_lin : Continuous (fun t : ℝ => (u₀ + (t : ℂ) * h₁, v₀ + (s : ℂ) * h₂)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk
          continuous_const
      exact continuousOn_const.mul (hF11.continuousOn.comp
        (g := fun p : ℂ × ℂ => deriv (fun u => deriv (fun v => F u v) p.2) p.1)
        (f := fun t : ℝ => (u₀ + (t : ℂ) * h₁, v₀ + (s : ℂ) * h₂))
        h_lin.continuousOn fun t ht =>
        ⟨hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
          (h_in_ball t ht s hs).1), hv_s⟩)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt h_hd h_int
    rw [intervalIntegral.integral_const_mul] at h_eq
    simpa using h_eq.symm
  have hu_h1 : u₀ + h₁ ∈ U := by
    have := (h_in_ball 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩).1
    simpa using hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) this)
  have h_double :
      (h₁ * h₂)⁻¹ * (F (u₀ + h₁) (v₀ + h₂) - F (u₀ + h₁) v₀ - F u₀ (v₀ + h₂) + F u₀ v₀) - L =
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (ψ t s - L) := by
    have h_sub_eq : F (u₀ + h₁) (v₀ + h₂) - F (u₀ + h₁) v₀ - F u₀ (v₀ + h₂) + F u₀ v₀ =
        (F (u₀ + h₁) (v₀ + h₂) - F (u₀ + h₁) v₀) - (F u₀ (v₀ + h₂) - F u₀ v₀) := by ring
    have h_i1 : IntervalIntegrable
        (fun s : ℝ => deriv (fun v => F (u₀ + h₁) v) (v₀ + (s : ℂ) * h₂)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have h_lin : Continuous (fun s : ℝ => (u₀ + h₁, v₀ + (s : ℂ) * h₂)) :=
        continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const))
      exact hF1.continuousOn.comp
        (g := fun p : ℂ × ℂ => deriv (fun v => F p.1 v) p.2)
        (f := fun s : ℝ => (u₀ + h₁, v₀ + (s : ℂ) * h₂))
        h_lin.continuousOn fun s hs =>
        ⟨hu_h1, hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
          (h_in_ball 0 ⟨le_rfl, zero_le_one⟩ s hs).2)⟩
    have h_i2 : IntervalIntegrable
        (fun s : ℝ => deriv (fun v => F u₀ v) (v₀ + (s : ℂ) * h₂)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have h_lin : Continuous (fun s : ℝ => (u₀, v₀ + (s : ℂ) * h₂)) :=
        continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const))
      exact hF1.continuousOn.comp
        (g := fun p : ℂ × ℂ => deriv (fun v => F p.1 v) p.2)
        (f := fun s : ℝ => (u₀, v₀ + (s : ℂ) * h₂))
        h_lin.continuousOn fun s hs =>
        ⟨hu₀, hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
          (h_in_ball 0 ⟨le_rfl, zero_le_one⟩ s hs).2)⟩
    have h_lhs :
        (h₁ * h₂)⁻¹ * (F (u₀ + h₁) (v₀ + h₂) - F (u₀ + h₁) v₀ - F u₀ (v₀ + h₂) + F u₀ v₀) =
          ∫ s in (0 : ℝ)..1,
            h₁⁻¹ * (deriv (fun v => F (u₀ + h₁) v) (v₀ + (s : ℂ) * h₂) -
              deriv (fun v => F u₀ v) (v₀ + (s : ℂ) * h₂)) := by
      rw [h_sub_eq, h_ftc_s (u₀ + h₁) hu_h1, h_ftc_s u₀ hu₀, ← mul_sub,
        ← intervalIntegral.integral_sub h_i1 h_i2, intervalIntegral.integral_const_mul,
        mul_inv, mul_comm h₁⁻¹ h₂⁻¹, mul_assoc, mul_left_comm h₁⁻¹, inv_mul_cancel_left₀ hh₂_ne]
    rw [h_lhs]
    have hL_int : L = ∫ _s in (0 : ℝ)..1, L := by simp
    conv_lhs => rhs; rw [hL_int]
    rw [← intervalIntegral.integral_sub ((h_i1.sub h_i2).const_mul h₁⁻¹) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [h_ftc_t s hs, inv_mul_cancel_left₀ hh₁_ne]
    have h_it : IntervalIntegrable (fun t : ℝ => ψ t s) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have h_lin : Continuous (fun t : ℝ => (u₀ + (t : ℂ) * h₁, v₀ + (s : ℂ) * h₂)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk
          continuous_const
      exact hF11.continuousOn.comp
        (g := fun p : ℂ × ℂ => deriv (fun u => deriv (fun v => F u v) p.2) p.1)
        (f := fun t : ℝ => (u₀ + (t : ℂ) * h₁, v₀ + (s : ℂ) * h₂))
        h_lin.continuousOn fun t ht =>
        ⟨hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
          (h_in_ball t ht s hs).1),
          hr₀'_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
            (h_in_ball t ht s hs).2)⟩
    have hL_t : L = ∫ _t in (0 : ℝ)..1, L := by simp
    conv_lhs => rhs; rw [hL_t]
    rw [← intervalIntegral.integral_sub h_it intervalIntegrable_const]
  rw [dist_eq_norm, h_double]
  have h_norm_le : ‖∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (ψ t s - L)‖ ≤ (ε / 2) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have h_inner : ‖∫ t in (0 : ℝ)..1, (ψ t s - L)‖ ≤ (ε / 2) * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h_pair : (u₀ + (t : ℂ) * h₁, v₀ + (s : ℂ) * h₂) ∈ Metric.ball (u₀, v₀) r₁ := by
        have h1 := Metric.ball_subset_ball (min_le_right _ _) (h_in_ball t ht_icc s hs_icc).1
        have h2 := Metric.ball_subset_ball (min_le_right _ _) (h_in_ball t ht_icc s hs_icc).2
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp h1) (Metric.mem_ball.mp h2)
      have h_lt := hr₁_sub h_pair
      dsimp only [Set.mem_ofPred_eq] at h_lt
      rw [dist_eq_norm] at h_lt
      exact le_of_lt h_lt
    simpa using h_inner
  have h_le2 : ‖∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (ψ t s - L)‖ ≤ ε / 2 := by
    simpa using h_norm_le
  linarith

lemma deriv_comm_of_holo_prod {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    deriv (fun v => deriv (fun u => F u v) u₀) v₀ =
      deriv (fun u => deriv (fun v => F u v) v₀) u₀ := by
  have h1 := tendsto_mixed_diffQuot_of_holo_prod hU hV hF hu₀ hv₀
  let swap : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hF_swap : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.2 p.1) (V ×ˢ U) :=
    hF.comp swap.differentiable.differentiableOn fun p hp => ⟨hp.2, hp.1⟩
  have h2 := tendsto_mixed_diffQuot_of_holo_prod hV hU (F := fun v u => F u v) hF_swap hv₀ hu₀
  have h_swap_t : Tendsto (fun p : ℂ × ℂ => (p.2, p.1))
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) :=
    Filter.Tendsto.prodMk Filter.tendsto_snd Filter.tendsto_fst
  have h2' : Tendsto
      (fun p : ℂ × ℂ =>
        (p.1 * p.2)⁻¹ * (F (u₀ + p.1) (v₀ + p.2) - F (u₀ + p.1) v₀ - F u₀ (v₀ + p.2) + F u₀ v₀))
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ))
      (𝓝 (deriv (fun v => deriv (fun u => F u v) u₀) v₀)) := by
    have hc := h2.comp h_swap_t
    refine hc.congr fun p => ?_
    dsimp only [Function.comp_apply]
    ring
  exact tendsto_nhds_unique h2' h1

lemma hilbert_cauchy_of_tendsto_inner {α : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {l : Filter α} [l.NeBot] {q : α → H} {L : ℂ}
    (h : Tendsto (fun p : α × α => ⟪q p.1, q p.2⟫_ℂ) (l ×ˢ l) (𝓝 L)) :
    Cauchy (Filter.map q l) := by
  rw [Metric.cauchy_iff]
  refine ⟨Filter.NeBot.map inferInstance q, fun ε hε => ?_⟩
  have h11 : Tendsto (fun p : α × α => ⟪q p.1, q p.1⟫_ℂ) (l ×ˢ l) (𝓝 L) :=
    h.comp (Filter.Tendsto.prodMk Filter.tendsto_fst Filter.tendsto_fst)
  have h22 : Tendsto (fun p : α × α => ⟪q p.2, q p.2⟫_ℂ) (l ×ˢ l) (𝓝 L) :=
    h.comp (Filter.Tendsto.prodMk Filter.tendsto_snd Filter.tendsto_snd)
  have h21 : Tendsto (fun p : α × α => ⟪q p.2, q p.1⟫_ℂ) (l ×ˢ l) (𝓝 L) :=
    h.comp (Filter.Tendsto.prodMk Filter.tendsto_snd Filter.tendsto_fst)
  have h_all : Tendsto (fun p : α × α => ⟪q p.1 - q p.2, q p.1 - q p.2⟫_ℂ) (l ×ˢ l) (𝓝 0) := by
    have h_eq : (fun p : α × α => ⟪q p.1 - q p.2, q p.1 - q p.2⟫_ℂ) =
        fun p => ⟪q p.1, q p.1⟫_ℂ - ⟪q p.1, q p.2⟫_ℂ - ⟪q p.2, q p.1⟫_ℂ + ⟪q p.2, q p.2⟫_ℂ := by
      ext p; rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [h_eq]
    have h0 := ((h11.sub h).sub h21).add h22
    have hL0 : L - L - L + L = 0 := by ring
    rwa [hL0] at h0
  have h_ev := Metric.tendsto_nhds.mp h_all ((ε / 2) ^ 2) (by positivity)
  rw [Filter.eventually_prod_iff] at h_ev
  rcases h_ev with ⟨p₁, hp₁, p₂, hp₂, h_imp⟩
  let S_set : Set α := {h | p₁ h ∧ p₂ h}
  have hS_mem : S_set ∈ l := Filter.inter_mem hp₁ hp₂
  refine ⟨q '' S_set, Filter.image_mem_map hS_mem, ?_⟩
  rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
  have hlt := h_imp hh₁.1 hh₂.2
  rw [dist_zero_right, inner_self_eq_norm_sq_to_K] at hlt
  have hsq : ‖q h₁ - q h₂‖ ^ 2 < (ε / 2) ^ 2 := by simpa using hlt
  have hlt2 : ‖q h₁ - q h₂‖ < ε / 2 := by nlinarith [norm_nonneg (q h₁ - q h₂)]
  rw [dist_eq_norm]
  linarith

lemma hilbert_hasDerivAt_real_of_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℝ → H} {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ U))
    (h_inner : ∀ s t : ℝ, (s : ℂ) ∈ U → (t : ℂ) ∈ U → ⟪Φ s, Φ t⟫_ℂ = F (s : ℂ) (t : ℂ))
    {s₀ : ℝ} (hs₀ : (s₀ : ℂ) ∈ U) :
    ∃ v : H, HasDerivAt Φ v s₀ ∧
      (∀ t : ℝ, (t : ℂ) ∈ U → ⟪v, Φ t⟫_ℂ = deriv (fun u => F u (t : ℂ)) (s₀ : ℂ)) ∧
      (∀ t : ℝ, (t : ℂ) ∈ U → ⟪Φ t, v⟫_ℂ = deriv (fun w => F (t : ℂ) w) (s₀ : ℂ)) := by
  let q : ℝ → H := fun h => (h : ℂ)⁻¹ • (Φ (s₀ + h) - Φ s₀)
  have h_mix := tendsto_mixed_diffQuot_of_holo_prod hU hU hF hs₀ hs₀
  let L : ℂ := deriv (fun u => deriv (fun v => F u v) (s₀ : ℂ)) (s₀ : ℂ)
  have h_real_mix : Tendsto
      (fun p : ℝ × ℝ =>
        ((p.1 : ℂ) * (p.2 : ℂ))⁻¹ *
          (F ((s₀ : ℂ) + (p.1 : ℂ)) ((s₀ : ℂ) + (p.2 : ℂ)) -
            F ((s₀ : ℂ) + (p.1 : ℂ)) (s₀ : ℂ) -
            F (s₀ : ℂ) ((s₀ : ℂ) + (p.2 : ℂ)) + F (s₀ : ℂ) (s₀ : ℂ)))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp),
         eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
    have h_emb : Tendsto (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ)))
        (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) :=
      Filter.Tendsto.prodMk (h1.comp Filter.tendsto_fst) (h1.comp Filter.tendsto_snd)
    have h_comp := h_mix.comp h_emb
    exact h_comp
  have h_inner_q : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ),
      ⟪q p.1, q p.2⟫_ℂ =
        ((p.1 : ℂ) * (p.2 : ℂ))⁻¹ *
          (F ((s₀ : ℂ) + (p.1 : ℂ)) ((s₀ : ℂ) + (p.2 : ℂ)) -
            F ((s₀ : ℂ) + (p.1 : ℂ)) (s₀ : ℂ) -
            F (s₀ : ℂ) ((s₀ : ℂ) + (p.2 : ℂ)) + F (s₀ : ℂ) (s₀ : ℂ)) := by
    rcases Metric.isOpen_iff.mp hU (s₀ : ℂ) hs₀ with ⟨r, hr, hr_sub⟩
    have h_mem : (Metric.ball (0 : ℝ) r \ {0}) ×ˢ (Metric.ball (0 : ℝ) r \ {0}) ∈
        𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ) :=
      Filter.prod_mem_prod (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
        (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
    filter_upwards [h_mem] with ⟨h₁, h₂⟩ ⟨⟨hh₁, _⟩, ⟨hh₂, _⟩⟩
    have hs1 : ((s₀ + h₁ : ℝ) : ℂ) ∈ U := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real]
      simpa [Metric.mem_ball, Real.dist_eq] using hh₁)
    have hs2 : ((s₀ + h₂ : ℝ) : ℂ) ∈ U := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real]
      simpa [Metric.mem_ball, Real.dist_eq] using hh₂)
    dsimp only [q]
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      h_inner _ _ hs1 hs2, h_inner _ _ hs1 hs₀, h_inner _ _ hs₀ hs2, h_inner _ _ hs₀ hs₀]
    simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_add]
    ring
  have h_tendsto_inner : Tendsto (fun p : ℝ × ℝ => ⟪q p.1, q p.2⟫_ℂ)
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    h_real_mix.congr' (h_inner_q.mono fun _ h => h.symm)
  have h_cauchy : Cauchy (Filter.map q (𝓝[≠] (0 : ℝ))) :=
    hilbert_cauchy_of_tendsto_inner h_tendsto_inner
  obtain ⟨v, hv⟩ := CompleteSpace.complete h_cauchy
  have h_hasDeriv : HasDerivAt Φ v s₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h_eq : (fun h : ℝ => h⁻¹ • (Φ (s₀ + h) - Φ s₀)) = q := by
      ext h; dsimp only [q]; rw [← Complex.ofReal_inv, Complex.coe_smul]
    rw [h_eq]
    exact hv
  refine ⟨v, h_hasDeriv, ?_, ?_⟩
  · intro t ht
    have h1 : Tendsto (fun h : ℝ => ⟪q h, Φ t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 ⟪v, Φ t⟫_ℂ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hv
    have hF_u : DifferentiableAt ℂ (fun u => F u (t : ℂ)) (s₀ : ℂ) :=
      (hF.comp (differentiable_id.prodMk (differentiable_const (t : ℂ))).differentiableOn
        fun u hu => ⟨hu, ht⟩).differentiableAt (hU.mem_nhds hs₀)
    have h2 : Tendsto (fun h : ℝ => (h : ℂ)⁻¹ * (F ((s₀ : ℂ) +
      (h : ℂ)) (t : ℂ) - F (s₀ : ℂ) (t : ℂ)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (fun u => F u (t : ℂ)) (s₀ : ℂ))) := by
      have h_sl := (hasDerivAt_iff_tendsto_slope_zero.mp hF_u.hasDerivAt)
      have h_emb : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
            (by simp),
           eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
      simpa [Function.comp_def, smul_eq_mul] using h_sl.comp h_emb
    have h_ev_eq : (fun h : ℝ => ⟪q h, Φ t⟫_ℂ) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h => (h : ℂ)⁻¹ * (F ((s₀ : ℂ) + (h : ℂ)) (t : ℂ) - F (s₀ : ℂ) (t : ℂ)) := by
      rcases Metric.isOpen_iff.mp hU (s₀ : ℂ) hs₀ with ⟨r, hr, hr_sub⟩
      filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _] with h ⟨hh, _⟩
      have hs1 : ((s₀ + h : ℝ) : ℂ) ∈ U := hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
          Complex.norm_real]
        simpa [Metric.mem_ball, Real.dist_eq] using hh)
      dsimp only [q]
      rw [inner_smul_left, inner_sub_left, h_inner _ _ hs1 ht, h_inner _ _ hs₀ ht]
      simp [Complex.ofReal_add]
    exact tendsto_nhds_unique h1 (h2.congr' h_ev_eq.symm)
  · intro t ht
    have h1 : Tendsto (fun h : ℝ => ⟪Φ t, q h⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 ⟪Φ t, v⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hv
    have hF_w : DifferentiableAt ℂ (fun w => F (t : ℂ) w) (s₀ : ℂ) :=
      (hF.comp ((differentiable_const (t : ℂ)).prodMk differentiable_id).differentiableOn
        fun w hw => ⟨ht, hw⟩).differentiableAt (hU.mem_nhds hs₀)
    have h2 : Tendsto (fun h : ℝ => (h : ℂ)⁻¹ * (F (t : ℂ) ((s₀ : ℂ) +
      (h : ℂ)) - F (t : ℂ) (s₀ : ℂ)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (fun w => F (t : ℂ) w) (s₀ : ℂ))) := by
      have h_sl := (hasDerivAt_iff_tendsto_slope_zero.mp hF_w.hasDerivAt)
      have h_emb : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
            (by simp),
           eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
      simpa [Function.comp_def, smul_eq_mul] using h_sl.comp h_emb
    have h_ev_eq : (fun h : ℝ => ⟪Φ t, q h⟫_ℂ) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h => (h : ℂ)⁻¹ * (F (t : ℂ) ((s₀ : ℂ) + (h : ℂ)) - F (t : ℂ) (s₀ : ℂ)) := by
      rcases Metric.isOpen_iff.mp hU (s₀ : ℂ) hs₀ with ⟨r, hr, hr_sub⟩
      filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _] with h ⟨hh, _⟩
      have hs1 : ((s₀ + h : ℝ) : ℂ) ∈ U := hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
          Complex.norm_real]
        simpa [Metric.mem_ball, Real.dist_eq] using hh)
      dsimp only [q]
      rw [inner_smul_right, inner_sub_right, h_inner _ _ ht hs1, h_inner _ _ ht hs₀]
      simp [Complex.ofReal_add]
    exact tendsto_nhds_unique h1 (h2.congr' h_ev_eq.symm)

lemma hilbert_differentiableAt_of_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set ℂ} (hU : IsOpen U)
    {Φ : ℂ → H} {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) ((star ⁻¹' U) ×ˢ U))
    (h_inner : ∀ u v : ℂ, u ∈ U → v ∈ U → ⟪Φ u, Φ v⟫_ℂ = F (star u) v)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ Φ z₀ := by
  let q : ℂ → H := fun h => h⁻¹ • (Φ (z₀ + h) - Φ z₀)
  let F_shift : ℂ → ℂ → ℂ := fun u v => F (star z₀ + u) (z₀ + v)
  let W0 : Set ℂ := {w : ℂ | z₀ + w ∈ U}
  have h_open_W0 : IsOpen W0 := hU.preimage (continuous_const.add continuous_id)
  have h_open_W0s : IsOpen (star ⁻¹' W0) := h_open_W0.preimage Complex.continuous_conj
  have h0_W0 : (0 : ℂ) ∈ W0 := by simpa [W0] using hz₀
  have h0_W0s : (0 : ℂ) ∈ star ⁻¹' W0 := by simpa [W0] using hz₀
  have hF_shift : DifferentiableOn ℂ (fun p : ℂ × ℂ => F_shift p.1 p.2) ((star ⁻¹' W0) ×ˢ W0) :=
    hF.comp ((differentiable_const (star z₀)).add differentiable_fst |>.prodMk
      ((differentiable_const z₀).add differentiable_snd)).differentiableOn
      fun p hp => by
        refine ⟨?_, hp.2⟩
        change star (star z₀ + p.1) ∈ U
        rw [star_add, star_star]
        exact hp.1
  have h_mix := tendsto_mixed_diffQuot_of_holo_prod h_open_W0s h_open_W0 hF_shift h0_W0s h0_W0
  let L : ℂ := deriv (fun u => deriv (fun v => F_shift u v) 0) 0
  have h_conj_emb : Tendsto (fun p : ℂ × ℂ => (star p.1, p.2))
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) := by
    have h1 : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp),
         eventually_nhdsWithin_of_forall fun x hx => star_ne_zero.mpr hx⟩
    exact Filter.Tendsto.prodMk (h1.comp Filter.tendsto_fst) Filter.tendsto_snd
  have h_mix_conj : Tendsto
      (fun p : ℂ × ℂ =>
        (star p.1 * p.2)⁻¹ *
          (F_shift (star p.1) p.2 - F_shift (star p.1) 0 - F_shift 0 p.2 + F_shift 0 0))
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    have h_comp := h_mix.comp h_conj_emb
    simpa [Function.comp_def, L] using h_comp
  have h_inner_q : ∀ᶠ p : ℂ × ℂ in 𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ),
      ⟪q p.1, q p.2⟫_ℂ =
        (star p.1 * p.2)⁻¹ *
          (F_shift (star p.1) p.2 - F_shift (star p.1) 0 - F_shift 0 p.2 + F_shift 0 0) := by
    rcases Metric.isOpen_iff.mp hU z₀ hz₀ with ⟨r, hr, hr_sub⟩
    have h_mem : (Metric.ball (0 : ℂ) r \ {0}) ×ˢ (Metric.ball (0 : ℂ) r \ {0}) ∈
        𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ) :=
      Filter.prod_mem_prod (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
        (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) _)
    filter_upwards [h_mem] with ⟨h₁, h₂⟩ ⟨⟨hh₁, _⟩, ⟨hh₂, _⟩⟩
    have hz1 : z₀ + h₁ ∈ U := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_zero_right] using hh₁)
    have hz2 : z₀ + h₂ ∈ U := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_zero_right] using hh₂)
    dsimp only [q, F_shift]
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      h_inner _ _ hz1 hz2, h_inner _ _ hz1 hz₀, h_inner _ _ hz₀ hz2, h_inner _ _ hz₀ hz₀]
    simp only [map_inv₀, star_add, add_zero, Complex.star_def]
    ring
  have h_tendsto_inner : Tendsto (fun p : ℂ × ℂ => ⟪q p.1, q p.2⟫_ℂ)
      (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 L) :=
    h_mix_conj.congr' (h_inner_q.mono fun _ h => h.symm)
  obtain ⟨v, hv⟩ := CompleteSpace.complete (hilbert_cauchy_of_tendsto_inner h_tendsto_inner)
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt

lemma hilbert_iterated_deriv_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {x₀ R : ℝ}
    (Φ : ℝ → H) (K : ℂ → ℂ → ℂ)
    (hK_holo : DifferentiableOn ℂ (fun p : ℂ × ℂ => K p.1 p.2)
      (Metric.ball (x₀ : ℂ) R ×ˢ Metric.ball (x₀ : ℂ) R))
    (hK_real : ∀ s ∈ Metric.ball x₀ R, ∀ t ∈ Metric.ball x₀ R,
      ⟪Φ s, Φ t⟫_ℂ = K (s : ℂ) (t : ℂ)) :
    ∃ Φ_d : ℕ → ℝ → H,
      Φ_d 0 = Φ ∧
      (∀ n m : ℕ, ∀ s t : ℝ, (s : ℂ) ∈ Metric.ball (x₀ : ℂ) R →
        (t : ℂ) ∈ Metric.ball (x₀ : ℂ) R →
        ⟪Φ_d n s, Φ_d m t⟫_ℂ =
          iteratedDeriv n (fun u => iteratedDeriv m (fun v => K u v) (t : ℂ)) (s : ℂ)) := by
  let S2 : Set ℂ := Metric.ball (x₀ : ℂ) R
  have hS2_open : IsOpen S2 := Metric.isOpen_ball
  let Kderiv : ℕ → ℕ → ℂ → ℂ → ℂ := fun n m u v =>
    iteratedDeriv n (fun u' => iteratedDeriv m (fun v' => K u' v') v) u
  have hKderiv_holo : ∀ n m : ℕ,
      DifferentiableOn ℂ (fun p : ℂ × ℂ => Kderiv n m p.1 p.2) (S2 ×ˢ S2) :=
    differentiableOn_iteratedDeriv_prod hS2_open hS2_open hK_holo
  classical
  let step : (n : ℕ) → (ℝ → H) → (ℝ → H) := fun n f s =>
    if h : (s : ℂ) ∈ S2 ∧
        (∀ a b : ℝ, (a : ℂ) ∈ S2 → (b : ℂ) ∈ S2 → ⟪f a, f b⟫_ℂ = Kderiv n n (a : ℂ) (b : ℂ)) then
      Classical.choose (hilbert_hasDerivAt_real_of_kernel hS2_open (hKderiv_holo n n) h.2 h.1)
    else 0
  let Φ_d : ℕ → ℝ → H := Nat.rec Φ step
  have h_comm_iter : ∀ (n p : ℕ) (w₀ u₀ : ℂ), w₀ ∈ S2 → u₀ ∈ S2 →
      deriv (fun w => iteratedDeriv p (fun u => iteratedDeriv n (fun v => K u v) w) u₀) w₀ =
        iteratedDeriv p (fun u => iteratedDeriv (n + 1) (fun v => K u v) w₀) u₀ := by
    intro n p
    induction p with
    | zero => intro w₀ u₀ _ _; simp [iteratedDeriv_succ]
    | succ p ihp =>
      intro w₀ u₀ hw₀ hu₀
      have h_eq1 : (fun w => iteratedDeriv (p + 1)
            (fun u => iteratedDeriv n (fun v => K u v) w) u₀) =
          fun w => deriv (fun u => iteratedDeriv p
            (fun u' => iteratedDeriv n (fun v => K u' v) w) u) u₀ := by
        ext w; simp [iteratedDeriv_succ]
      rw [h_eq1, deriv_comm_of_holo_prod hS2_open hS2_open (hKderiv_holo p n) hu₀ hw₀]
      have h_eq2 : deriv (fun u => deriv (fun w => iteratedDeriv p
            (fun u' => iteratedDeriv n (fun v => K u' v) w) u) w₀) u₀ =
          deriv (fun u => iteratedDeriv p
            (fun u' => iteratedDeriv (n + 1) (fun v => K u' v) w₀) u) u₀ := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hS2_open.mem_nhds hu₀] with u hu
        exact ihp w₀ u hw₀ hu
      rw [h_eq2]
      simp [iteratedDeriv_succ]
  have h_diag : ∀ n : ℕ,
      (∀ s t : ℝ, (s : ℂ) ∈ S2 → (t : ℂ) ∈ S2 →
        ⟪Φ_d n s, Φ_d n t⟫_ℂ = Kderiv n n (s : ℂ) (t : ℂ)) ∧
      (∀ s : ℝ, (s : ℂ) ∈ S2 → HasDerivAt (Φ_d n) (Φ_d (n + 1) s) s) := by
    intro n
    induction n with
    | zero =>
      have h00 : ∀ s t : ℝ, (s : ℂ) ∈ S2 → (t : ℂ) ∈ S2 →
          ⟪Φ_d 0 s, Φ_d 0 t⟫_ℂ = Kderiv 0 0 (s : ℂ) (t : ℂ) := by
        intro s t hs ht
        have hs' : s ∈ Metric.ball x₀ R := by
          simpa [S2, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
            Complex.norm_real] using hs
        have ht' : t ∈ Metric.ball x₀ R := by
          simpa [S2, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
            Complex.norm_real] using ht
        simpa [Φ_d, Kderiv] using hK_real s hs' t ht'
      refine ⟨h00, fun s hs => ?_⟩
      change HasDerivAt (Φ_d 0) (step 0 (Φ_d 0) s) s
      dsimp only [step]
      rw [dite_eq_left ⟨hs, h00⟩]
      exact (Classical.choose_spec
        (hilbert_hasDerivAt_real_of_kernel hS2_open (hKderiv_holo 0 0) h00 hs)).1
    | succ n ih =>
      have h_spec : ∀ s : ℝ, (hs : (s : ℂ) ∈ S2) →
          HasDerivAt (Φ_d n) (Φ_d (n + 1) s) s ∧
          (∀ t : ℝ, (t : ℂ) ∈ S2 →
            ⟪Φ_d (n + 1) s, Φ_d n t⟫_ℂ = deriv (fun u => Kderiv n n u (t : ℂ)) (s : ℂ)) := by
        intro s hs
        change HasDerivAt (Φ_d n) (step n (Φ_d n) s) s ∧
          (∀ t : ℝ, (t : ℂ) ∈ S2 →
            ⟪step n (Φ_d n) s, Φ_d n t⟫_ℂ = deriv (fun u => Kderiv n n u (t : ℂ)) (s : ℂ))
        dsimp only [step]
        rw [dite_eq_left ⟨hs, ih.1⟩]
        have hsp := Classical.choose_spec
          (hilbert_hasDerivAt_real_of_kernel hS2_open (hKderiv_holo n n) ih.1 hs)
        exact ⟨hsp.1, hsp.2.1⟩
      have h_nn : ∀ s t : ℝ, (s : ℂ) ∈ S2 → (t : ℂ) ∈ S2 →
          ⟪Φ_d (n + 1) s, Φ_d (n + 1) t⟫_ℂ = Kderiv (n + 1) (n + 1) (s : ℂ) (t : ℂ) := by
        intro s t hs ht
        have h1 : Tendsto (fun h : ℝ => ⟪Φ_d (n + 1) s, (h : ℂ)⁻¹ • (Φ_d n (t + h) - Φ_d n t)⟫_ℂ)
            (𝓝[≠] (0 : ℝ)) (𝓝 ⟪Φ_d (n + 1) s, Φ_d (n + 1) t⟫_ℂ) := by
          have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp (h_spec t ht).1
          have h_eq : (fun h : ℝ => ⟪Φ_d (n + 1) s, (h : ℂ)⁻¹ • (Φ_d n (t + h) - Φ_d n t)⟫_ℂ) =
              fun h : ℝ => ⟪Φ_d (n + 1) s, h⁻¹ • (Φ_d n (t + h) - Φ_d n t)⟫_ℂ := by
            ext h; rw [← Complex.ofReal_inv, Complex.coe_smul]
          rw [h_eq]
          exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp h_sl
        have hF_w : DifferentiableAt ℂ
            (fun w => deriv (fun u => Kderiv n n u w) (s : ℂ)) (t : ℂ) := by
          have h11 := differentiableOn_iteratedDeriv_prod hS2_open hS2_open (hKderiv_holo n n) 1 0
          have hslice :=
            h11.comp ((differentiable_const (s : ℂ)).prodMk differentiable_id).differentiableOn
            fun w hw => ⟨hs, hw⟩
          have h_eq : (fun w => deriv (fun u => Kderiv n n u w) (s : ℂ)) =
              fun w => iteratedDeriv 1 (fun u => iteratedDeriv 0 (fun v => Kderiv n n u v) w) (s :
                ℂ) := by
            ext w; simp [iteratedDeriv_one]
          rw [h_eq]
          exact hslice.differentiableAt (hS2_open.mem_nhds ht)
        have h2 : Tendsto (fun h : ℝ =>
              (h : ℂ)⁻¹ * (deriv (fun u => Kderiv n n u ((t : ℂ) + (h : ℂ))) (s : ℂ) -
                deriv (fun u => Kderiv n n u (t : ℂ)) (s : ℂ)))
            (𝓝[≠] (0 : ℝ))
            (𝓝 (deriv (fun w => deriv (fun u => Kderiv n n u w) (s : ℂ)) (t : ℂ))) := by
          have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp hF_w.hasDerivAt
          have h_emb : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
                (by simp),
               eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
          simpa [Function.comp_def, smul_eq_mul] using h_sl.comp h_emb
        have h_ev : (fun h : ℝ => ⟪Φ_d (n + 1) s,
          (h : ℂ)⁻¹ • (Φ_d n (t + h) - Φ_d n t)⟫_ℂ) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun h => (h : ℂ)⁻¹ * (deriv (fun u => Kderiv n n u ((t : ℂ) + (h : ℂ))) (s : ℂ) -
              deriv (fun u => Kderiv n n u (t : ℂ)) (s : ℂ)) := by
          rcases Metric.isOpen_iff.mp hS2_open (t : ℂ) ht with ⟨ρ, hρ, hρ_sub⟩
          filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hρ) _] with h ⟨hh, _⟩
          have ht1 : ((t + h : ℝ) : ℂ) ∈ S2 := hρ_sub (by
            rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
              Complex.norm_real]
            simpa [Metric.mem_ball, Real.dist_eq] using hh)
          rw [inner_smul_right, inner_sub_right, (h_spec s hs).2 (t + h) ht1,
            (h_spec s hs).2 t ht, Complex.ofReal_add]
        have h_lim := tendsto_nhds_unique h1 (h2.congr' h_ev.symm)
        have h_inner_eq : (fun w => deriv (fun u => Kderiv n n u w) (s : ℂ)) =
            fun w => iteratedDeriv (n +
              1) (fun u => iteratedDeriv n (fun v => K u v) w) (s : ℂ) := by
          ext w; simp [Kderiv, iteratedDeriv_succ]
        rw [h_lim, h_inner_eq, h_comm_iter n (n + 1) (t : ℂ) (s : ℂ) ht hs]
      refine ⟨h_nn, fun s hs => ?_⟩
      change HasDerivAt (Φ_d (n + 1)) (step (n + 1) (Φ_d (n + 1)) s) s
      dsimp only [step]
      rw [dite_eq_left ⟨hs, h_nn⟩]
      exact (Classical.choose_spec
        (hilbert_hasDerivAt_real_of_kernel hS2_open (hKderiv_holo (n + 1) (n + 1)) h_nn hs)).1
  have h_n0 : ∀ n : ℕ, ∀ s t : ℝ, (s : ℂ) ∈ S2 → (t : ℂ) ∈ S2 →
      ⟪Φ_d n s, Φ_d 0 t⟫_ℂ = Kderiv n 0 (s : ℂ) (t : ℂ) := by
    intro n
    induction n with
    | zero => exact (h_diag 0).1
    | succ n ih =>
      intro s t hs ht
      have h1 : Tendsto (fun h : ℝ => ⟪(h : ℂ)⁻¹ • (Φ_d n (s + h) - Φ_d n s), Φ_d 0 t⟫_ℂ)
          (𝓝[≠] (0 : ℝ)) (𝓝 ⟪Φ_d (n + 1) s, Φ_d 0 t⟫_ℂ) := by
        have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp ((h_diag n).2 s hs)
        have h_eq : (fun h : ℝ => ⟪(h : ℂ)⁻¹ • (Φ_d n (s + h) - Φ_d n s), Φ_d 0 t⟫_ℂ) =
            fun h : ℝ => ⟪h⁻¹ • (Φ_d n (s + h) - Φ_d n s), Φ_d 0 t⟫_ℂ := by
          ext h; rw [← Complex.ofReal_inv, Complex.coe_smul]
        rw [h_eq]
        exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp h_sl
      have hF_u : DifferentiableAt ℂ (fun u => Kderiv n 0 u (t : ℂ)) (s : ℂ) :=
        ((hKderiv_holo n 0).comp (differentiable_id.prodMk (differentiable_const (t :
          ℂ))).differentiableOn
          fun u hu => ⟨hu, ht⟩).differentiableAt (hS2_open.mem_nhds hs)
      have h2 : Tendsto (fun h : ℝ =>
            (h : ℂ)⁻¹ * (Kderiv n 0 ((s : ℂ) + (h : ℂ)) (t : ℂ) - Kderiv n 0 (s : ℂ) (t : ℂ)))
          (𝓝[≠] (0 : ℝ)) (𝓝 (Kderiv (n + 1) 0 (s : ℂ) (t : ℂ))) := by
        have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp hF_u.hasDerivAt
        have h_emb : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
              (by simp),
             eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
        simpa [Function.comp_def, smul_eq_mul, Kderiv, iteratedDeriv_succ] using h_sl.comp h_emb
      have h_ev : (fun h : ℝ => ⟪(h : ℂ)⁻¹ • (Φ_d n (s + h) - Φ_d n s), Φ_d 0 t⟫_ℂ) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun h => (h : ℂ)⁻¹ * (Kderiv n 0 ((s : ℂ) +
            (h : ℂ)) (t : ℂ) - Kderiv n 0 (s : ℂ) (t : ℂ)) := by
        rcases Metric.isOpen_iff.mp hS2_open (s : ℂ) hs with ⟨ρ, hρ, hρ_sub⟩
        filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hρ) _] with h ⟨hh, _⟩
        have hs1 : ((s + h : ℝ) : ℂ) ∈ S2 := hρ_sub (by
          rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
            Complex.norm_real]
          simpa [Metric.mem_ball, Real.dist_eq] using hh)
        rw [inner_smul_left, inner_sub_left, ih (s + h) t hs1 ht, ih s t hs ht]
        simp [Complex.ofReal_add]
      exact tendsto_nhds_unique h1 (h2.congr' h_ev.symm)
  refine ⟨Φ_d, rfl, fun n m => ?_⟩
  induction m with
  | zero => exact h_n0 n
  | succ m ihm =>
    intro s t hs ht
    have h1 : Tendsto (fun h : ℝ => ⟪Φ_d n s, (h : ℂ)⁻¹ • (Φ_d m (t + h) - Φ_d m t)⟫_ℂ)
        (𝓝[≠] (0 : ℝ)) (𝓝 ⟪Φ_d n s, Φ_d (m + 1) t⟫_ℂ) := by
      have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp ((h_diag m).2 t ht)
      have h_eq : (fun h : ℝ => ⟪Φ_d n s, (h : ℂ)⁻¹ • (Φ_d m (t + h) - Φ_d m t)⟫_ℂ) =
          fun h : ℝ => ⟪Φ_d n s, h⁻¹ • (Φ_d m (t + h) - Φ_d m t)⟫_ℂ := by
        ext h; rw [← Complex.ofReal_inv, Complex.coe_smul]
      rw [h_eq]
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp h_sl
    have hF_w : DifferentiableAt ℂ (fun w => Kderiv n m (s : ℂ) w) (t : ℂ) :=
      ((hKderiv_holo n m).comp ((differentiable_const (s : ℂ)).prodMk
        differentiable_id).differentiableOn
        fun w hw => ⟨hs, hw⟩).differentiableAt (hS2_open.mem_nhds ht)
    have h2 : Tendsto (fun h : ℝ =>
          (h : ℂ)⁻¹ * (Kderiv n m (s : ℂ) ((t : ℂ) + (h : ℂ)) - Kderiv n m (s : ℂ) (t : ℂ)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (fun w => Kderiv n m (s : ℂ) w) (t : ℂ))) := by
      have h_sl := hasDerivAt_iff_tendsto_slope_zero.mp hF_w.hasDerivAt
      have h_emb : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
            (by simp),
           eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
      simpa [Function.comp_def, smul_eq_mul] using h_sl.comp h_emb
    have h_ev : (fun h : ℝ => ⟪Φ_d n s, (h : ℂ)⁻¹ • (Φ_d m (t + h) - Φ_d m t)⟫_ℂ) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h => (h : ℂ)⁻¹ * (Kderiv n m (s : ℂ) ((t : ℂ) +
          (h : ℂ)) - Kderiv n m (s : ℂ) (t : ℂ)) := by
      rcases Metric.isOpen_iff.mp hS2_open (t : ℂ) ht with ⟨ρ, hρ, hρ_sub⟩
      filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hρ) _] with h ⟨hh, _⟩
      have ht1 : ((t + h : ℝ) : ℂ) ∈ S2 := hρ_sub (by
        rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
          Complex.norm_real]
        simpa [Metric.mem_ball, Real.dist_eq] using hh)
      rw [inner_smul_right, inner_sub_right, ihm s (t + h) hs ht1, ihm s t hs ht,
        Complex.ofReal_add]
    have h_lim := tendsto_nhds_unique h1 (h2.congr' h_ev.symm)
    rw [h_lim]
    exact h_comm_iter m n (t : ℂ) (s : ℂ) ht hs

lemma complex_taylor_hasSum {c : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c (r + δ))) {w : ℂ} (hw : w ∈ Metric.ball c r) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * (w - c) ^ n * iteratedDeriv n f c) (f w) := by
  let r' : NNReal := ⟨r, hr.le⟩
  have hr' : (0 : NNReal) < r' := NNReal.coe_pos.mp hr
  have h_diff_cl : DiffContOnCl ℂ f (Metric.ball c (r' : ℝ)) :=
    (hf.mono (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by change r < r + δ; linarith)))).diffContOnCl
  have h_fps := h_diff_cl.hasFPowerSeriesOnBall hr'
  have h_emem : w - c ∈ Metric.eball (0 : ℂ) (r' : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have hr'_eq : (r' : ENNReal) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
    rw [hr'_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have h_hs := h_fps.hasSum h_emem
  have h_eq : c + (w - c) = w := by ring
  rw [h_eq] at h_hs
  refine h_hs.congr_fun fun n => ?_
  have h_fact := h_fps.factorial_smul (w - c) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul] at h_fact
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc ((n.factorial : ℂ)⁻¹) * (w - c) ^ n * iteratedDeriv n f c
      = ((n.factorial : ℂ)⁻¹) * ((w - c) ^ n * iteratedDeriv n f c) := by ring
    _ = ((n.factorial : ℂ)⁻¹) * ((n.factorial : ℂ) *
      cauchyPowerSeries f c r' n (fun _ => w - c)) := by
        rw [← h_fact]
    _ = cauchyPowerSeries f c r' n (fun _ => w - c) := inv_mul_cancel_left₀ hfac _

lemma hilbert_holomorphic_ball_of_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {x₀ r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B)
    (Φ : ℝ → H) (K : ℂ → ℂ → ℂ)
    (hK_holo : DifferentiableOn ℂ (fun p : ℂ × ℂ => K p.1 p.2)
      (Metric.ball (x₀ : ℂ) R ×ˢ Metric.ball (x₀ : ℂ) R))
    (hK_bdd : ∀ u ∈ Metric.ball (x₀ : ℂ) R, ∀ v ∈ Metric.ball (x₀ : ℂ) R,
      ‖K u v‖ ≤ B)
    (hK_real : ∀ s ∈ Metric.ball x₀ R, ∀ t ∈ Metric.ball x₀ R,
      ⟪Φ s, Φ t⟫_ℂ = K (s : ℂ) (t : ℂ)) :
    ∃ Φ_ext : ℂ → H,
      DifferentiableOn ℂ Φ_ext (Metric.ball (x₀ : ℂ) r) ∧
      (∀ t ∈ Metric.ball x₀ r, Φ_ext (t : ℂ) = Φ t) ∧
      (∀ u ∈ Metric.ball (x₀ : ℂ) r, ∀ v ∈ Metric.ball (x₀ : ℂ) r,
        ⟪Φ_ext u, Φ_ext v⟫_ℂ = K (star u) v) := by
  let S2 : Set ℂ := Metric.ball (x₀ : ℂ) R
  have hR_pos : 0 < R := hr.trans hrR
  have hS2_open : IsOpen S2 := Metric.isOpen_ball
  let Kderiv : ℕ → ℕ → ℂ → ℂ → ℂ := fun n m u v =>
    iteratedDeriv n (fun u' => iteratedDeriv m (fun v' => K u' v') v) u
  have hKderiv_holo : ∀ n m : ℕ,
      DifferentiableOn ℂ (fun p : ℂ × ℂ => Kderiv n m p.1 p.2) (S2 ×ˢ S2) :=
    differentiableOn_iteratedDeriv_prod hS2_open hS2_open hK_holo
  have hKderiv_bdd : ∀ (n m : ℕ),
      ‖Kderiv n m (x₀ : ℂ) (x₀ : ℂ)‖ ≤
        (n.factorial : ℝ) * (m.factorial : ℝ) * B / (r ^ n * r ^ m) := by
    intro n m
    have h_inner_bdd : ∀ u ∈ Metric.closedBall (x₀ : ℂ) r,
        ‖iteratedDeriv m (fun v' => K u v') (x₀ : ℂ)‖ ≤ (m.factorial : ℝ) * B / r ^ m := by
      intro u hu
      have hu_S2 : u ∈ S2 := Metric.closedBall_subset_ball (by linarith) hu
      have hsub : Metric.closedBall (x₀ : ℂ) r ⊆ S2 := Metric.closedBall_subset_ball (by linarith)
      have h_diff_v : DifferentiableOn ℂ (fun v' => K u v') S2 :=
        hK_holo.comp ((differentiable_const u).prodMk differentiable_id).differentiableOn
          fun v hv => ⟨hu_S2, hv⟩
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (f := fun v' => K u v') (c := (x₀ : ℂ)) (R := r) (C := B) m hr
        ((h_diff_v.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
        (fun w hw => hK_bdd u hu_S2 w (hsub (Metric.sphere_subset_closedBall hw)))
    have h_outer_diff : DifferentiableOn ℂ
        (fun u => iteratedDeriv m (fun v' => K u v') (x₀ : ℂ)) S2 :=
      (hKderiv_holo 0 m).comp (differentiable_id.prodMk (differentiable_const (x₀ :
        ℂ))).differentiableOn
        fun u hu => ⟨hu, Metric.mem_ball_self (by positivity)⟩
    have hsub : Metric.closedBall (x₀ : ℂ) r ⊆ S2 := Metric.closedBall_subset_ball (by linarith)
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := fun u => iteratedDeriv m (fun v' => K u v') (x₀ : ℂ))
      (c := (x₀ : ℂ)) (R := r) (C := (m.factorial : ℝ) * B / r ^ m) n hr
      ((h_outer_diff.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
      (fun w hw => h_inner_bdd w (Metric.sphere_subset_closedBall hw))
    calc ‖Kderiv n m (x₀ : ℂ) (x₀ : ℂ)‖
        ≤ (n.factorial : ℝ) * ((m.factorial : ℝ) * B / r ^ m) / r ^ n := h1
      _ = (n.factorial : ℝ) * (m.factorial : ℝ) * B / (r ^ n * r ^ m) := by ring
  obtain ⟨Φ_d, hΦ_d0, hΦ_d_inner⟩ := hilbert_iterated_deriv_seq Φ K hK_holo hK_real
  let c : ℕ → H := fun n => ((n.factorial : ℂ)⁻¹) • (Φ_d n x₀)
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ Real.sqrt B / r ^ n := by
    intro n
    have h_nn := hΦ_d_inner n n x₀ x₀
      (Metric.mem_ball_self (by positivity)) (Metric.mem_ball_self (by positivity))
    have h_nsq : ‖Φ_d n x₀‖ ^ 2 = ‖Kderiv n n (x₀ : ℂ) (x₀ : ℂ)‖ := by
      dsimp only [Kderiv]; rw [← h_nn, inner_self_eq_norm_sq_to_K]; simp
    have h_bd := hKderiv_bdd n n
    have h_nle : ‖Φ_d n x₀‖ ≤ (n.factorial : ℝ) * Real.sqrt B / r ^ n := by
      have h_sq_le : ‖Φ_d n x₀‖ ^ 2 ≤ ((n.factorial : ℝ) * Real.sqrt B / r ^ n) ^ 2 := by
        rw [h_nsq, div_pow, mul_pow, Real.sq_sqrt hB, sq (r ^ n)]
        calc ‖Kderiv n n (x₀ : ℂ) (x₀ : ℂ)‖
            ≤ (n.factorial : ℝ) * (n.factorial : ℝ) * B / (r ^ n * r ^ n) := h_bd
          _ = (n.factorial : ℝ) ^ 2 * B / (r ^ n * r ^ n) := by ring
      nlinarith [norm_nonneg (Φ_d n x₀),
        div_nonneg (mul_nonneg (Nat.cast_nonneg n.factorial) (Real.sqrt_nonneg B)) (pow_nonneg
          hr.le n)]
    dsimp only [c]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc (n.factorial : ℝ)⁻¹ * ‖Φ_d n x₀‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * Real.sqrt B / r ^ n) :=
          mul_le_mul_of_nonneg_left h_nle (inv_nonneg.mpr hfac_pos.le)
      _ = Real.sqrt B / r ^ n := by field_simp [hfac_pos.ne']
  let Φ_ext : ℂ → H := fun w => ∑' n : ℕ, ((w - (x₀ : ℂ)) ^ n) • c n
  have h_summable : ∀ w ∈ Metric.ball (x₀ : ℂ) r,
    Summable (fun n : ℕ => ((w - (x₀ : ℂ)) ^ n) • c n) := by
    intro w hw
    have hw_lt : ‖w - (x₀ : ℂ)‖ / r < 1 :=
      (div_lt_one hr).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    refine Summable.of_norm_bounded (g := fun n : ℕ => Real.sqrt B * (‖w - (x₀ : ℂ)‖ / r) ^ n)
      ((summable_geometric_of_lt_one (by positivity) hw_lt).mul_left (Real.sqrt B)) fun n => ?_
    rw [norm_smul, norm_pow, div_pow]
    calc ‖w - (x₀ : ℂ)‖ ^ n * ‖c n‖
        ≤ ‖w - (x₀ : ℂ)‖ ^ n * (Real.sqrt B / r ^ n) :=
          mul_le_mul_of_nonneg_left (hc_norm n) (pow_nonneg (norm_nonneg _) n)
      _ = Real.sqrt B * (‖w - (x₀ : ℂ)‖ ^ n / r ^ n) := by ring
  have hΦ_holo : DifferentiableOn ℂ Φ_ext (Metric.ball (x₀ : ℂ) r) := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀ - (x₀ : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw₀
    let ρ : ℝ := (r + ‖w₀ - (x₀ : ℂ)‖) / 2
    have hρ_lt : ρ < r := by dsimp [ρ]; linarith
    have hw₀_ball : w₀ ∈ Metric.ball (x₀ : ℂ) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [ρ]; linarith
    have h_unif : TendstoUniformlyOn
        (fun N w => ∑ n ∈ Finset.range N, ((w - (x₀ : ℂ)) ^ n) • c n)
        Φ_ext atTop (Metric.ball (x₀ : ℂ) ρ) := by
      refine tendstoUniformlyOn_tsum_nat (u := fun n => Real.sqrt B * (ρ / r) ^ n)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hρ_lt)).mul_left _) ?_
      intro n w hw
      have hw_le : ‖w - (x₀ : ℂ)‖ ≤ ρ :=
        le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      rw [norm_smul, norm_pow, div_pow]
      calc ‖w - (x₀ : ℂ)‖ ^ n * ‖c n‖
          ≤ ρ ^ n * (Real.sqrt B / r ^ n) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw_le n) (hc_norm n) (norm_nonneg _)
              (pow_nonneg (by positivity) n)
        _ = Real.sqrt B * (ρ ^ n / r ^ n) := by ring
    have h_ev_diff : ∀ᶠ N in atTop,
        DifferentiableOn ℂ (fun w => ∑ n ∈ Finset.range N, ((w - (x₀ : ℂ)) ^ n) • c n)
          (Metric.ball (x₀ : ℂ) ρ) :=
      Filter.Eventually.of_forall fun N =>
        (Differentiable.fun_sum fun n _ =>
          ((differentiable_id.sub (differentiable_const _)).pow n).smul (differentiable_const
            _)).differentiableOn
    have h_diffOn := h_unif.tendstoLocallyUniformlyOn.differentiableOn h_ev_diff Metric.isOpen_ball
    exact (h_diffOn w₀ hw₀_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hw₀_ball)
      |>.differentiableWithinAt
  have h_taylor : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f S2 → ∀ w ∈ Metric.ball (x₀ : ℂ) r,
      HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * (w - (x₀ : ℂ)) ^ n * iteratedDeriv n f (x₀ : ℂ))
        (f w) := fun hf w hw =>
    complex_taylor_hasSum hr (sub_pos.mpr hrR) (by simpa [add_sub_cancel] using hf) hw
  have h_inner_c_ext : ∀ (n : ℕ) (v : ℂ), v ∈ Metric.ball (x₀ : ℂ) r →
      ⟪c n, Φ_ext v⟫_ℂ = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun u => K u v) (x₀ : ℂ) := by
    intro n v hv
    have h_hs := ((h_summable v hv).hasSum).map (innerSL ℂ (c n)) (innerSL ℂ (c n)).continuous
    have h_sum_eq : ⟪c n, Φ_ext v⟫_ℂ = ∑' m : ℕ, ((v - (x₀ : ℂ)) ^ m) * ⟪c n, c m⟫_ℂ := by
      simpa [Φ_ext, innerSL_apply_apply, inner_smul_right] using h_hs.tsum_eq.symm
    have h_swap_iter : ∀ (a b : ℕ) (u₀ v₀ : ℂ), u₀ ∈ S2 → v₀ ∈ S2 →
        Kderiv a b u₀ v₀ =
          iteratedDeriv b (fun w => iteratedDeriv a (fun u => K u w) u₀) v₀ := by
      intro a b
      induction b with
      | zero => intro u₀ v₀ _ _; simp [Kderiv]
      | succ b ihb =>
        intro u₀ v₀ hu₀ hv₀
        have h_eq1 : iteratedDeriv (b + 1) (fun w => iteratedDeriv a (fun u => K u w) u₀) v₀ =
            deriv (fun w => iteratedDeriv b (fun w' => iteratedDeriv a (fun u => K u w') u₀) w) v₀
              := by
          simp [iteratedDeriv_succ]
        rw [h_eq1]
        have h_ev : (fun w => iteratedDeriv b (fun w' => iteratedDeriv a (fun u => K u w') u₀) w)
          =ᶠ[𝓝 v₀]
            fun w => Kderiv a b u₀ w := by
          filter_upwards [hS2_open.mem_nhds hv₀] with w hw
          exact (ihb u₀ w hu₀ hw).symm
        rw [h_ev.deriv_eq]
        have h_comm : ∀ (p : ℕ) (u' : ℂ), u' ∈ S2 →
            deriv (fun w => Kderiv p b u' w) v₀ = Kderiv p (b + 1) u' v₀ := by
          intro p
          induction p with
          | zero => intro u' _; simp [Kderiv, iteratedDeriv_succ]
          | succ p ihp =>
            intro u' hu'
            have h_s1 : (fun w => Kderiv (p + 1) b u' w) =
                fun w => deriv (fun u => Kderiv p b u w) u' := by
              ext w; simp [Kderiv, iteratedDeriv_succ]
            rw [h_s1, deriv_comm_of_holo_prod hS2_open hS2_open (hKderiv_holo p b) hu' hv₀]
            have h_ev2 : (fun u => deriv (fun w => Kderiv p b u w) v₀) =ᶠ[𝓝 u']
                fun u => Kderiv p (b + 1) u v₀ := by
              filter_upwards [hS2_open.mem_nhds hu'] with u hu
              exact ihp u hu
            rw [h_ev2.deriv_eq]
            simp [Kderiv, iteratedDeriv_succ]
        exact (h_comm a u₀ hu₀).symm
    have h_term : ∀ m : ℕ, ((v - (x₀ : ℂ)) ^ m) * ⟪c n, c m⟫_ℂ =
        ((n.factorial : ℂ)⁻¹) *
          (((m.factorial : ℂ)⁻¹) * (v - (x₀ : ℂ)) ^ m *
            iteratedDeriv m (fun w => iteratedDeriv n (fun u => K u w) (x₀ : ℂ)) (x₀ : ℂ)) := by
      intro m
      have h_cm : ⟪c n, c m⟫_ℂ = ((n.factorial : ℂ)⁻¹) * ((m.factorial : ℂ)⁻¹) *
          Kderiv n m (x₀ : ℂ) (x₀ : ℂ) := by
        dsimp only [c]
        rw [inner_smul_left, inner_smul_right,
          hΦ_d_inner n m x₀ x₀ (Metric.mem_ball_self (by positivity))
            (Metric.mem_ball_self (by positivity))]
        simp only [map_inv₀, map_natCast]
        ring
      rw [h_cm, h_swap_iter n m (x₀ : ℂ) (x₀ : ℂ) (Metric.mem_ball_self (by positivity))
        (Metric.mem_ball_self (by positivity))]
      ring
    have h_f_diff : DifferentiableOn ℂ (fun w => iteratedDeriv n (fun u => K u w) (x₀ : ℂ)) S2 :=
      (hKderiv_holo n 0).comp ((differentiable_const (x₀ : ℂ)).prodMk
        differentiable_id).differentiableOn
        fun w hw => ⟨Metric.mem_ball_self (by positivity), hw⟩
    have h_tay := (h_taylor h_f_diff v hv).mul_left ((n.factorial : ℂ)⁻¹)
    rw [h_sum_eq]
    simp_rw [h_term]
    exact h_tay.tsum_eq
  have hΦ_inner : ∀ u ∈ Metric.ball (x₀ : ℂ) r, ∀ v ∈ Metric.ball (x₀ : ℂ) r,
      ⟪Φ_ext u, Φ_ext v⟫_ℂ = K (star u) v := by
    intro u hu v hv
    have hu_star : star u ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have h_eq : star u - (x₀ : ℂ) = star (u - (x₀ : ℂ)) := by simp
      rw [h_eq, norm_star]
      exact hu
    have h_hs :=
      ((h_summable u hu).hasSum).map (innerSL ℂ (Φ_ext v)) (innerSL ℂ (Φ_ext v)).continuous
    have h_sum_eq : ⟪Φ_ext u, Φ_ext v⟫_ℂ =
        ∑' n : ℕ, ((star u - (x₀ : ℂ)) ^ n) * ⟪c n, Φ_ext v⟫_ℂ := by
      have h1 : ⟪Φ_ext v, Φ_ext u⟫_ℂ = ∑' n : ℕ, ((u - (x₀ : ℂ)) ^ n) * ⟪Φ_ext v, c n⟫_ℂ := by
        simpa [Φ_ext, innerSL_apply_apply, inner_smul_right] using h_hs.tsum_eq.symm
      have h2 := congrArg star h1
      rw [Complex.star_def, inner_conj_symm] at h2
      have h3 : (starRingEnd ℂ) (∑' n : ℕ, ((u - (x₀ : ℂ)) ^ n) * ⟪Φ_ext v, c n⟫_ℂ) =
          ∑' n : ℕ, (starRingEnd ℂ) (((u - (x₀ : ℂ)) ^ n) * ⟪Φ_ext v, c n⟫_ℂ) :=
        Complex.conj_tsum _
      rw [h2, h3]
      refine tsum_congr fun n => ?_
      simp [map_mul, inner_conj_symm]
    rw [h_sum_eq]
    simp_rw [fun n => h_inner_c_ext n v hv]
    have h_f_diff : DifferentiableOn ℂ (fun u' => K u' v) S2 :=
      hK_holo.comp (differentiable_id.prodMk (differentiable_const v)).differentiableOn
        fun u' hu' => ⟨hu', Metric.ball_subset_ball (by linarith) hv⟩
    have h_tay := h_taylor h_f_diff (star u) hu_star
    refine (h_tay.congr_fun fun n => by ring).tsum_eq
  have hΦ_real : ∀ t ∈ Metric.ball x₀ r, Φ_ext (t : ℂ) = Φ t := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_2r : t ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le ht
    have h_inner_t : ⟪Φ_ext (t : ℂ), Φ t⟫_ℂ = K (t : ℂ) (t : ℂ) := by
      have h_hs := ((h_summable (t : ℂ) ht_ball).hasSum).map
        (innerSL ℂ (Φ t)) (innerSL ℂ (Φ t)).continuous
      have h1 : ⟪Φ t, Φ_ext (t : ℂ)⟫_ℂ = ∑' n : ℕ, (((t : ℂ) - (x₀ : ℂ)) ^ n) * ⟪Φ t, c n⟫_ℂ := by
        simpa [Φ_ext, innerSL_apply_apply, inner_smul_right] using h_hs.tsum_eq.symm
      have h2 := congrArg star h1
      rw [Complex.star_def, inner_conj_symm] at h2
      have h3 : (starRingEnd ℂ) (∑' n : ℕ, (((t : ℂ) - (x₀ : ℂ)) ^ n) * ⟪Φ t, c n⟫_ℂ) =
          ∑' n : ℕ, (starRingEnd ℂ) ((((t : ℂ) - (x₀ : ℂ)) ^ n) * ⟪Φ t, c n⟫_ℂ) :=
        Complex.conj_tsum _
      rw [h2, h3]
      have h_term : ∀ n : ℕ, (starRingEnd ℂ) ((((t : ℂ) - (x₀ : ℂ)) ^ n) * ⟪Φ t, c n⟫_ℂ) =
          ((n.factorial : ℂ)⁻¹) * ((t : ℂ) - (x₀ : ℂ)) ^ n *
            iteratedDeriv n (fun u => K u (t : ℂ)) (x₀ : ℂ) := by
        intro n
        rw [map_mul, map_pow, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]
        dsimp only [c]
        rw [inner_smul_left]
        have h_eq_d0 : Φ t = Φ_d 0 t := by rw [hΦ_d0]
        rw [h_eq_d0, hΦ_d_inner n 0 x₀ t (Metric.mem_ball_self (by positivity))
          (Metric.ball_subset_ball (by linarith) ht_ball)]
        simp only [map_inv₀, map_natCast, iteratedDeriv_zero]
        ring
      simp_rw [h_term]
      have h_f_diff : DifferentiableOn ℂ (fun u => K u (t : ℂ)) S2 :=
        hK_holo.comp (differentiable_id.prodMk (differentiable_const (t : ℂ))).differentiableOn
          fun u hu => ⟨hu, Metric.ball_subset_ball (by linarith) ht_ball⟩
      exact (h_taylor h_f_diff (t : ℂ) ht_ball).tsum_eq
    have h_norm0 : ‖Φ_ext (t : ℂ) - Φ t‖ ^ 2 = 0 := by
      have h_nsq : ((‖Φ_ext (t : ℂ) - Φ t‖ ^ 2 : ℝ) : ℂ) =
          ⟪Φ_ext (t : ℂ) - Φ t, Φ_ext (t : ℂ) - Φ t⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h_zero : ⟪Φ_ext (t : ℂ) - Φ t, Φ_ext (t : ℂ) - Φ t⟫_ℂ = 0 := by
        have h_inner_t2 : ⟪Φ t, Φ_ext (t : ℂ)⟫_ℂ = star (K (t : ℂ) (t : ℂ)) := by
          rw [Complex.star_def, ← inner_conj_symm, h_inner_t]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hΦ_inner (t : ℂ) ht_ball (t : ℂ) ht_ball, h_inner_t, h_inner_t2, hK_real t ht_2r t ht_2r]
        have h_real_k : star (K (t : ℂ) (t : ℂ)) = K (t : ℂ) (t : ℂ) := by
          rw [← hK_real t ht_2r t ht_2r, Complex.star_def, inner_conj_symm]
        simp [h_real_k]
      rw [h_zero] at h_nsq
      exact_mod_cast h_nsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm0))
  exact ⟨Φ_ext, hΦ_holo, hΦ_real, hΦ_inner⟩

lemma hilbert_holomorphic_tube_of_kernel {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set (Fin k → ℝ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_symm : ∀ y ∈ U, -y ∈ U) (hU_zero : (0 : Fin k → ℝ) ∈ U)
    (Φ : (Fin k → ℝ) → H) (K : (Fin k → ℂ) → (Fin k → ℂ) → ℂ)
    (hK_holo : DifferentiableOn ℂ (fun p : (Fin k → ℂ) × (Fin k → ℂ) => K p.1 p.2)
      (TubeDomain U ×ˢ TubeDomain U))
    (hK_real : ∀ x₁ x₂ : Fin k → ℝ,
      ⟪Φ x₁, Φ x₂⟫_ℂ = K (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ))) :
    ∃ Φ_ext : (Fin k → ℂ) → H,
      ContinuousOn Φ_ext (TubeDomain U) ∧
      (∀ x : Fin k → ℝ, Φ_ext (fun j => (x j : ℂ)) = Φ x) ∧
      (∀ w₁ ∈ TubeDomain U, ∀ w₂ ∈ TubeDomain U,
        ⟪Φ_ext w₁, Φ_ext w₂⟫_ℂ = K (fun j => star (w₁ j)) w₂) ∧
      (∀ w₀ ∈ TubeDomain U, ∀ m : Fin k,
        DifferentiableAt ℂ (fun ζ => Φ_ext (Function.update w₀ m ζ)) (w₀ m)) ∧
      (∀ v : H, DifferentiableOn ℂ (fun w => ⟪v, Φ_ext w⟫_ℂ) (TubeDomain U)) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  have h_ray_ext : ∀ (x y : Fin k → ℝ), y ∈ U →
      ∃ r₁ > (1 : ℝ), ∃ ψ : ℂ → H,
        DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) r₁, ψ (t : ℂ) = Φ (x + t • y)) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) r₁, (fun j => (x j : ℂ) + ζ * (y j : ℂ)) ∈ TubeDomain U) := by
    intro x y hy
    have h_cont_smul : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    have h_open_pre : IsOpen ((fun t : ℝ => t • y) ⁻¹' U) := hU_open.preimage h_cont_smul
    rcases Metric.isOpen_iff.mp h_open_pre 1 (by simpa using hy) with ⟨ε, hε, hε_sub⟩
    let r : ℝ := 1 + ε / 2
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hr_mem : r • y ∈ U := hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [r]; linarith : 0 < r - 1)]
      dsimp [r]; linarith)
    have h_smul_in : ∀ t : ℝ, |t| ≤ r → t • y ∈ U := by
      intro t ht
      have h_eq : t • y = ((r + t) / (2 * r)) • (r • y) + ((r - t) / (2 * r)) • (-(r • y)) := by
        ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have hr_pos : 0 < r := zero_lt_one.trans hr1
        field_simp [hr_pos.ne']; ring
      rw [h_eq]
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      refine hU_conv hr_mem (hU_symm _ hr_mem)
        (div_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity))
        (div_nonneg (by linarith [(abs_le.mp ht).2]) (by positivity)) ?_
      field_simp [hr_pos.ne']; ring
    let r₁ : ℝ := (1 + r) / 2
    let R : ℝ := (r₁ + r) / 2
    have hr₁_gt1 : 1 < r₁ := by dsimp [r₁]; linarith
    have hr₁_ltR : r₁ < R := by dsimp [R, r₁]; linarith
    have hR_ltr : R < r := by dsimp [R, r₁]; linarith
    let line : ℂ → (Fin k → ℂ) := fun ζ j => (x j : ℂ) + ζ * (y j : ℂ)
    have hline_diff : Differentiable ℂ line :=
      differentiable_pi.mpr fun j => (differentiable_const _).add (differentiable_id.mul
        (differentiable_const _))
    have hline_in : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, line ζ ∈ TubeDomain U := by
      intro ζ hζ
      change (fun j => (line ζ j).im) ∈ U
      have h_eq : (fun j => (line ζ j).im) = ζ.im • y := by ext j; dsimp [line]; simp
      rw [h_eq]
      refine h_smul_in ζ.im ?_
      have h1 : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
      have h2 : ‖ζ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      linarith
    let K_line : ℂ → ℂ → ℂ := fun u v => K (line u) (line v)
    have hK_line_holo : DifferentiableOn ℂ (fun p : ℂ × ℂ => K_line p.1 p.2)
        (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) :=
      hK_holo.comp ((hline_diff.comp differentiable_fst).prodMk
        (hline_diff.comp differentiable_snd)).differentiableOn
        fun p hp => ⟨hline_in p.1 (Metric.ball_subset_closedBall hp.1),
          hline_in p.2 (Metric.ball_subset_closedBall hp.2)⟩
    have hK_cont_cb : ContinuousOn (fun p : ℂ × ℂ => K_line p.1 p.2)
        (Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R) :=
      hK_holo.continuousOn.comp ((hline_diff.continuous.comp continuous_fst).prodMk
        (hline_diff.continuous.comp continuous_snd)).continuousOn
        fun p hp => ⟨hline_in p.1 hp.1, hline_in p.2 hp.2⟩
    obtain ⟨B, hB⟩ :=
      ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ)
        R)).exists_bound_of_continuousOn
      hK_cont_cb
    have hK_real_line : ∀ s ∈ Metric.ball (0 : ℝ) R, ∀ t ∈ Metric.ball (0 : ℝ) R,
        ⟪Φ (x + s • y), Φ (x + t • y)⟫_ℂ = K_line (s : ℂ) (t : ℂ) := by
      intro s _ t _
      rw [hK_real]
      congr 1 <;> · ext j; simp [line]
    obtain ⟨ψ, hψ_holo, hψ_real, _⟩ := hilbert_holomorphic_ball_of_kernel
      (x₀ := 0) (r := r₁) (R := R) (B :=
        max B 0) (zero_lt_one.trans hr₁_gt1) hr₁_ltR (le_max_right _ _)
      (fun t => Φ (x + t • y)) K_line (by simpa using hK_line_holo)
      (fun u hu v hv => (hB (u, v) ⟨Metric.ball_subset_closedBall (by simpa using hu),
        Metric.ball_subset_closedBall (by simpa using hv)⟩).trans (le_max_left _ _))
      hK_real_line
    exact ⟨r₁, hr₁_gt1, ψ, by simpa using hψ_holo, hψ_real,
      fun ζ hζ => hline_in ζ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_ltR.le
        hζ))⟩
  classical
  let Φ_ext : (Fin k → ℂ) → H := fun w =>
    if h : w ∈ TubeDomain U then
      let x : Fin k → ℝ := fun j => (w j).re
      let y : Fin k → ℝ := fun j => (w j).im
      let ψ := Classical.choose (Classical.choose_spec (h_ray_ext x y h)).2
      ψ I
    else 0
  have h_inner_real_ext : ∀ (x' : Fin k → ℝ), ∀ w ∈ TubeDomain U,
      ⟪Φ x', Φ_ext w⟫_ℂ = K (fun j => (x' j : ℂ)) w := by
    intro x' w hw
    dsimp only [Φ_ext]
    rw [dite_eq_left hw]
    set x : Fin k → ℝ := fun j => (w j).re
    set y : Fin k → ℝ := fun j => (w j).im
    set r₁ := Classical.choose (h_ray_ext x y hw)
    set ψ := Classical.choose (Classical.choose_spec (h_ray_ext x y hw)).2
    have hr₁ : 1 < r₁ := (Classical.choose_spec (h_ray_ext x y hw)).1
    have hψ_spec := Classical.choose_spec (Classical.choose_spec (h_ray_ext x y hw)).2
    let f₁ : ℂ → ℂ := fun ζ => ⟪Φ x', ψ ζ⟫_ℂ
    let f₂ : ℂ → ℂ := fun ζ => K (fun j => (x' j : ℂ)) (fun j => (x j : ℂ) + ζ * (y j : ℂ))
    have hf₁_holo : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) r₁) :=
      (innerSL ℂ (Φ x')).differentiable.comp_differentiableOn hψ_spec.1
    have hf₂_holo : DifferentiableOn ℂ f₂ (Metric.ball (0 : ℂ) r₁) := by
      have h_line : Differentiable ℂ (fun ζ : ℂ => fun j : Fin k => (x j : ℂ) + ζ * (y j : ℂ)) :=
        differentiable_pi.mpr fun j =>
          (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
      exact hK_holo.comp ((differentiable_const _).prodMk h_line).differentiableOn
        fun ζ hζ => ⟨by
          change (fun j => ((x' j : ℂ)).im) ∈ U
          have hz : (fun j : Fin k => ((x' j : ℂ)).im) = 0 := by ext j; simp
          rw [hz]; exact hU_zero, hψ_spec.2.2 ζ hζ⟩
    have h_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), f₁ ζ = f₂ ζ := by
      rw [Filter.frequently_iff]
      intro W hW
      rw [mem_nhdsWithin] at hW
      rcases hW with ⟨V, hV_open, h0V, hV_sub⟩
      rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨η, hη, h_ball⟩
      let t₀ : ℝ := min (η / 2) (r₁ / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by linarith)
      have ht₀_V : (t₀ : ℂ) ∈ V := h_ball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith))
      have ht₀_r1 : t₀ ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact (min_le_right _ _).trans_lt (by linarith)
      refine ⟨(t₀ : ℂ), hV_sub ⟨ht₀_V, Complex.ofReal_ne_zero.mpr ht₀_pos.ne'⟩, ?_⟩
      have hψt : ψ (t₀ : ℂ) = Φ (x + t₀ • y) := hψ_spec.2.1 t₀ ht₀_r1
      dsimp only [f₁, f₂]
      rw [hψt, hK_real]
      congr 1; ext j; simp
    have h_eqOn := (hf₁_holo.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hf₂_holo.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r₁).isPreconnected
      (Metric.mem_ball_self (by linarith)) h_freq
    have hI_mem : (I : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; exact hr₁
    have h_atI := h_eqOn hI_mem
    have hw_eq : (fun j => (x j : ℂ) + I * (y j : ℂ)) = w := by
      ext j; dsimp [x, y]; rw [mul_comm I, Complex.re_add_im]
    simpa [f₁, f₂, hw_eq] using h_atI
  have hΦ_inner : ∀ w₁ ∈ TubeDomain U, ∀ w₂ ∈ TubeDomain U,
      ⟪Φ_ext w₁, Φ_ext w₂⟫_ℂ = K (fun j => star (w₁ j)) w₂ := by
    intro w₁ hw₁ w₂ hw₂
    dsimp only [Φ_ext]
    rw [dite_eq_left hw₁]
    set x₁ : Fin k → ℝ := fun j => (w₁ j).re
    set y₁ : Fin k → ℝ := fun j => (w₁ j).im
    set r₁ := Classical.choose (h_ray_ext x₁ y₁ hw₁)
    set ψ := Classical.choose (Classical.choose_spec (h_ray_ext x₁ y₁ hw₁)).2
    have hr₁ : 1 < r₁ := (Classical.choose_spec (h_ray_ext x₁ y₁ hw₁)).1
    have hψ_spec := Classical.choose_spec (Classical.choose_spec (h_ray_ext x₁ y₁ hw₁)).2
    let g₁ : ℂ → ℂ := fun ζ => ⟪ψ (star ζ), Φ_ext w₂⟫_ℂ
    let g₂ : ℂ → ℂ := fun ζ => K (fun j => (x₁ j : ℂ) + ζ * (y₁ j : ℂ)) w₂
    have hg₁_holo : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) r₁) := by
      intro ζ₀ hζ₀
      have hζ₀_s : star ζ₀ ∈ Metric.ball (0 : ℂ) r₁ := by
        simpa [Metric.mem_ball, dist_zero_right] using hζ₀
      have h_da := (hψ_spec.1 (star ζ₀) hζ₀_s).differentiableAt (Metric.isOpen_ball.mem_nhds hζ₀_s)
      have h_in_da : DifferentiableAt ℂ (fun ζ => ⟪Φ_ext w₂, ψ ζ⟫_ℂ) (star ζ₀) :=
        ((innerSL ℂ (Φ_ext w₂)).differentiableAt.comp (star ζ₀) h_da)
      have h_hd := h_in_da.hasDerivAt
      have h_hd_conj : HasDerivAt g₁ (star (deriv (fun ζ => ⟪Φ_ext w₂, ψ ζ⟫_ℂ) (star ζ₀))) ζ₀ := by
        rw [hasDerivAt_iff_tendsto_slope_zero] at h_hd ⊢
        have h_c := Complex.continuous_conj.continuousAt.tendsto.comp h_hd
        have h_s : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
              (by simp),
             eventually_nhdsWithin_of_forall fun z hz => star_ne_zero.mpr hz⟩
        have h_cs := h_c.comp h_s
        refine h_cs.congr fun h => ?_
        dsimp only [Function.comp_apply, g₁]
        simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, star_add, Complex.star_def,
          inner_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact h_hd_conj.differentiableAt.differentiableWithinAt
    have hg₂_holo : DifferentiableOn ℂ g₂ (Metric.ball (0 : ℂ) r₁) := by
      have h_line : Differentiable ℂ (fun ζ : ℂ => fun j : Fin k => (x₁ j : ℂ) + ζ * (y₁ j : ℂ)) :=
        differentiable_pi.mpr fun j =>
          (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
      exact hK_holo.comp (h_line.prodMk (differentiable_const w₂)).differentiableOn
        fun ζ hζ => ⟨hψ_spec.2.2 ζ hζ, hw₂⟩
    have h_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g₁ ζ = g₂ ζ := by
      rw [Filter.frequently_iff]
      intro W hW
      rw [mem_nhdsWithin] at hW
      rcases hW with ⟨V, hV_open, h0V, hV_sub⟩
      rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨η, hη, h_ball⟩
      let t₀ : ℝ := min (η / 2) (r₁ / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by linarith)
      have ht₀_V : (t₀ : ℂ) ∈ V := h_ball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith))
      have ht₀_r1 : t₀ ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact (min_le_right _ _).trans_lt (by linarith)
      refine ⟨(t₀ : ℂ), hV_sub ⟨ht₀_V, Complex.ofReal_ne_zero.mpr ht₀_pos.ne'⟩, ?_⟩
      have hψt : ψ (t₀ : ℂ) = Φ (x₁ + t₀ • y₁) := hψ_spec.2.1 t₀ ht₀_r1
      dsimp only [g₁, g₂]
      rw [Complex.star_def, Complex.conj_ofReal, hψt,
        h_inner_real_ext (x₁ + t₀ • y₁) w₂ hw₂]
      congr 1; ext j; simp
    have h_eqOn := (hg₁_holo.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hg₂_holo.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r₁).isPreconnected
      (Metric.mem_ball_self (by linarith)) h_freq
    have hnegI_mem : (-I : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_I]; exact hr₁
    have h_atnegI := h_eqOn hnegI_mem
    have hstar_negI : star (-I : ℂ) = I := by simp
    have hw1_star : (fun j => (x₁ j : ℂ) + (-I) * (y₁ j : ℂ)) = fun j => star (w₁ j) := by
      ext j
      apply Complex.ext <;> simp [x₁, y₁]
    dsimp only [g₁, g₂] at h_atnegI
    rw [hstar_negI, hw1_star] at h_atnegI
    simpa [Φ_ext, dite_eq_left hw₂] using h_atnegI
  have hΦ_real : ∀ x : Fin k → ℝ, Φ_ext (fun j => (x j : ℂ)) = Φ x := by
    intro x
    have hx_in : (fun j => (x j : ℂ)) ∈ TubeDomain U := by
      change (fun j => ((x j : ℂ)).im) ∈ U
      have hz : (fun j : Fin k => ((x j : ℂ)).im) = 0 := by ext j; simp
      rw [hz]; exact hU_zero
    have h_norm0 : ‖Φ_ext (fun j => (x j : ℂ)) - Φ x‖ ^ 2 = 0 := by
      have h_nsq : ((‖Φ_ext (fun j => (x j : ℂ)) - Φ x‖ ^ 2 : ℝ) : ℂ) =
          ⟪Φ_ext (fun j => (x j : ℂ)) - Φ x, Φ_ext (fun j => (x j : ℂ)) - Φ x⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have h_zero : ⟪Φ_ext (fun j => (x j : ℂ)) - Φ x, Φ_ext (fun j => (x j : ℂ)) - Φ x⟫_ℂ = 0 := by
        have h_star_x : (fun j => star (x j : ℂ)) = fun j => (x j : ℂ) := by ext j; simp
        have h_in1 := h_inner_real_ext x (fun j => (x j : ℂ)) hx_in
        have h_in2 : ⟪Φ_ext (fun j => (x j : ℂ)), Φ x⟫_ℂ =
            star (K (fun j => (x j : ℂ)) (fun j => (x j : ℂ))) := by
          rw [Complex.star_def, ← inner_conj_symm, h_in1]
        have h_real_k : star (K (fun j => (x j : ℂ)) (fun j => (x j : ℂ))) =
            K (fun j => (x j : ℂ)) (fun j => (x j : ℂ)) := by
          rw [← hK_real x x, Complex.star_def, inner_conj_symm]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hΦ_inner _ hx_in _ hx_in, h_star_x, h_in1, h_in2, h_real_k, hK_real x x]
        ring
      rw [h_zero] at h_nsq
      exact_mod_cast h_nsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm0))
  have hΦ_cont : ContinuousOn Φ_ext (TubeDomain U) := by
    intro w₀ hw₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hK_cont_pair : ContinuousOn
        (fun w : Fin k → ℂ => K (fun j => star (w j)) w - K (fun j => star (w j)) w₀ -
          K (fun j => star (w₀ j)) w + K (fun j => star (w₀ j)) w₀) (TubeDomain U) := by
      have h_star_cont : Continuous (fun w : Fin k → ℂ => fun j => star (w j)) :=
        continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)
      have h_star_in : ∀ w ∈ TubeDomain U, (fun j => star (w j)) ∈ TubeDomain U := fun w hw => by
        change (fun j => (star (w j)).im) ∈ U
        have h_eq : (fun j => (star (w j)).im) = -(fun j => (w j).im) := by ext j; simp
        rw [h_eq]; exact hU_symm _ hw
      have h1 : ContinuousOn (fun w => K (fun j => star (w j)) w) (TubeDomain U) :=
        hK_holo.continuousOn.comp (h_star_cont.prodMk continuous_id).continuousOn
          fun w hw => ⟨h_star_in w hw, hw⟩
      have h2 : ContinuousOn (fun w => K (fun j => star (w j)) w₀) (TubeDomain U) :=
        hK_holo.continuousOn.comp (h_star_cont.prodMk continuous_const).continuousOn
          fun w hw => ⟨h_star_in w hw, hw₀⟩
      have h3 : ContinuousOn (fun w => K (fun j => star (w₀ j)) w) (TubeDomain U) :=
        hK_holo.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun w hw => ⟨h_star_in w₀ hw₀, hw⟩
      exact ((h1.sub h2).sub h3).add continuousOn_const
    have h_at0 := Metric.continuousWithinAt_iff.mp (hK_cont_pair w₀ hw₀) (ε ^ 2) (by positivity)
    rcases h_at0 with ⟨δ, hδ, h_imp⟩
    refine ⟨δ, hδ, fun w hw hdw => ?_⟩
    have hlt := h_imp hw hdw
    have h_val0 : K (fun j => star (w₀ j)) w₀ - K (fun j => star (w₀ j)) w₀ -
        K (fun j => star (w₀ j)) w₀ + K (fun j => star (w₀ j)) w₀ = 0 := by ring
    rw [h_val0, dist_zero_right] at hlt
    have h_nsq : ‖Φ_ext w - Φ_ext w₀‖ ^ 2 =
        ‖K (fun j => star (w j)) w - K (fun j => star (w j)) w₀ -
          K (fun j => star (w₀ j)) w + K (fun j => star (w₀ j)) w₀‖ := by
      have h_eq : ⟪Φ_ext w - Φ_ext w₀, Φ_ext w - Φ_ext w₀⟫_ℂ =
          K (fun j => star (w j)) w - K (fun j => star (w j)) w₀ -
            K (fun j => star (w₀ j)) w + K (fun j => star (w₀ j)) w₀ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hΦ_inner w hw w hw, hΦ_inner w hw w₀ hw₀, hΦ_inner w₀ hw₀ w hw, hΦ_inner w₀ hw₀ w₀ hw₀]
        ring
      rw [← h_eq, inner_self_eq_norm_sq_to_K]; simp
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (Φ_ext w - Φ_ext w₀), h_nsq]
  have hΦ_coord_diff : ∀ w₀ ∈ TubeDomain U, ∀ m : Fin k,
      DifferentiableAt ℂ (fun ζ => Φ_ext (Function.update w₀ m ζ)) (w₀ m) := by
    intro w₀ hw₀ m
    let S_m : Set ℂ := {ζ : ℂ | Function.update w₀ m ζ ∈ TubeDomain U}
    have h_upd_cont : Continuous (fun ζ : ℂ => Function.update w₀ m ζ) :=
      continuous_pi fun j => by
        by_cases hjm : j = m
        · subst hjm; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hjm]; exact continuous_const
    have hSm_open : IsOpen S_m := hTU_open.preimage h_upd_cont
    have h_upd_diff : Differentiable ℂ (fun ζ : ℂ => Function.update w₀ m ζ) :=
      differentiable_pi.mpr fun j => by
        by_cases hjm : j = m
        · subst hjm; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne hjm]; exact differentiable_const _
    have h_upd_star_diff : Differentiable ℂ (fun ζ : ℂ => Function.update (fun j => star (w₀ j)) m
      ζ) :=
      differentiable_pi.mpr fun j => by
        by_cases hjm : j = m
        · subst hjm; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne hjm]; exact differentiable_const _
    have hF_holo : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => K (Function.update (fun j => star (w₀ j)) m p.1) (Function.update w₀ m
          p.2))
        ((star ⁻¹' S_m) ×ˢ S_m) :=
      hK_holo.comp ((h_upd_star_diff.comp differentiable_fst).prodMk
        (h_upd_diff.comp differentiable_snd)).differentiableOn fun p hp => by
        refine ⟨?_, hp.2⟩
        change (fun j => (Function.update (fun j => star (w₀ j)) m p.1 j).im) ∈ U
        have h_eq : (fun j => (Function.update (fun j => star (w₀ j)) m p.1 j).im) =
            -(fun j => (Function.update w₀ m (star p.1) j).im) := by
          ext j
          by_cases hjm : j = m
          · subst hjm; simp
          · simp [Function.update_of_ne hjm]
        rw [h_eq]
        exact hU_symm _ hp.1
    have hw₀m_mem : w₀ m ∈ S_m := by
      change Function.update w₀ m (w₀ m) ∈ TubeDomain U
      rwa [Function.update_eq_self]
    exact hilbert_differentiableAt_of_kernel
      (F := fun u v => K (Function.update (fun j => star (w₀ j)) m u) (Function.update w₀ m v))
      hSm_open hF_holo
      (fun u v hu hv => by
        rw [hΦ_inner _ hu _ hv]
        have h_arg : (fun j => star (Function.update w₀ m u j)) =
            Function.update (fun j => star (w₀ j)) m (star u) := by
          ext j
          by_cases hjm : j = m
          · subst hjm; simp
          · simp [Function.update_of_ne hjm]
        rw [h_arg])
      hw₀m_mem
  have hΦ_weak_holo : ∀ v : H, DifferentiableOn ℂ (fun w => ⟪v, Φ_ext w⟫_ℂ) (TubeDomain U) := by
    intro v
    refine osgood_nd k hTU_open (fun w => ⟪v, Φ_ext w⟫_ℂ)
      ((innerSL ℂ v).continuous.comp_continuousOn hΦ_cont) fun w₀ hw₀ m => ?_
    exact (innerSL ℂ v).differentiableAt.comp (w₀ m) (hΦ_coord_diff w₀ hw₀ m)
  exact ⟨Φ_ext, hΦ_cont, hΦ_real, hΦ_inner, hΦ_coord_diff, hΦ_weak_holo⟩

end Phase2HilbertAnalytic


end Phase2Theme6

end QFT
