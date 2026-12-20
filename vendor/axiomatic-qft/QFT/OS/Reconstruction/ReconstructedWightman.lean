import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.PreHilbert

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigSpatialShift_zero :
    osConfigSpatialShift (ι := ι) 0 = id := by
  ext A : 1
  rcases A with ⟨m, α, ⟨y, hy⟩⟩
  dsimp [osConfigSpatialShift]
  congr 2
  ext i μ
  simp [euclidSpatialVec_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigSpatialShift_add (a b : Fin 3 → ℝ) :
    osConfigSpatialShift (ι := ι) (a + b) =
      osConfigSpatialShift a ∘ osConfigSpatialShift b := by
  ext A : 1
  rcases A with ⟨m, α, ⟨y, hy⟩⟩
  dsimp [osConfigSpatialShift]
  congr 2
  ext i μ
  change (y i + euclidSpatialVec (a + b)) μ = (y i + euclidSpatialVec b + euclidSpatialVec a) μ
  rw [euclidSpatialVec_add]
  simp only [Pi.add_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSpatialShift_vacuum (a : Fin 3 → ℝ) :
    osConfigSpatialShift a (osVacuumConfig ι) = osVacuumConfig ι := by
  dsimp [osConfigSpatialShift, osVacuumConfig]
  congr 2
  ext i
  exact Fin.elim0 i

@[simp]
theorem osSpatialTranslateLM_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osSpatialTranslateLM D 0 = LinearMap.id := by
  unfold osSpatialTranslateLM
  rw [osConfigSpatialShift_zero, osLiftConfigMap_id]

theorem osSpatialTranslateLM_add {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (a b : Fin 3 → ℝ) :
    osSpatialTranslateLM D (a + b) =
      (osSpatialTranslateLM D a).comp (osSpatialTranslateLM D b) := by
  unfold osSpatialTranslateLM
  rw [osConfigSpatialShift_add, osLiftConfigMap_comp]

@[simp]
theorem osSpatialTranslateLM_vacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (a : Fin 3 → ℝ) :
    osSpatialTranslateLM D a (osVacuumPre D) = osVacuumPre D := by
  dsimp [osSpatialTranslateLM, osVacuumPre]
  rw [osLiftConfigMap_osBasisPre, osConfigSpatialShift_vacuum]

@[simp]
theorem osSpatialTranslate_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮) :
    osSpatialTranslate D htrans 0 = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialTranslate D htrans 0 (toOSHilbert D Ψ) = toOSHilbert D Ψ
    rw [osSpatialTranslate_toOSHilbert, osSpatialTranslateLM_zero, LinearMap.id_apply]

theorem osSpatialTranslate_add {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a b : Fin 3 → ℝ) :
    osSpatialTranslate D htrans (a + b) =
      (osSpatialTranslate D htrans a).comp (osSpatialTranslate D htrans b) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialTranslate D htrans (a + b) (toOSHilbert D Ψ) =
      osSpatialTranslate D htrans a (osSpatialTranslate D htrans b (toOSHilbert D Ψ))
    rw [osSpatialTranslate_toOSHilbert, osSpatialTranslate_toOSHilbert,
        osSpatialTranslate_toOSHilbert, osSpatialTranslateLM_add, LinearMap.comp_apply]

@[simp]
theorem osSpatialTranslate_vacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) :
    osSpatialTranslate D htrans a (osVacuum D) = osVacuum D := by
  dsimp [osVacuum]
  rw [osSpatialTranslate_toOSHilbert, osSpatialTranslateLM_vacuumPre]

namespace OSHolomorphicSemigroup

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}

theorem comm_realTimeUnitary_spatial (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ) (t : ℝ) :
    (osSpatialTranslate D htrans a).comp (ℰ.realTimeUnitary t) =
      (ℰ.realTimeUnitary t).comp (osSpatialTranslate D htrans a) :=
  ℰ.comm_spatial htrans a (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t)

def spacetimeTranslate (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 4 → ℝ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (ℰ.realTimeUnitary (a 0)).comp (osSpatialTranslate D htrans (spatialPart a))

@[simp]
theorem spacetimeTranslate_zero (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) :
    ℰ.spacetimeTranslate htrans 0 = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  unfold spacetimeTranslate
  simp [spatialPart_zero, ℰ.realTimeUnitary_zero, osSpatialTranslate_zero]

theorem spacetimeTranslate_add (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a b : Fin 4 → ℝ) :
    ℰ.spacetimeTranslate htrans (a + b) =
      (ℰ.spacetimeTranslate htrans a).comp (ℰ.spacetimeTranslate htrans b) := by
  unfold spacetimeTranslate
  rw [Pi.add_apply, spatialPart_add, ℰ.realTimeUnitary_add, osSpatialTranslate_add]
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h_comm := ℰ.comm_realTimeUnitary_spatial htrans (spatialPart a) (b 0)
  have h_comm_x := congrArg (fun L => L (osSpatialTranslate D htrans (spatialPart b) x)) h_comm
  dsimp at h_comm_x
  rw [← h_comm_x]

@[simp]
theorem spacetimeTranslate_vacuum (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 4 → ℝ) :
    ℰ.spacetimeTranslate htrans a (osVacuum D) = osVacuum D := by
  unfold spacetimeTranslate
  simp [osSpatialTranslate_vacuum, ℰ.realTimeUnitary_vacuum]

theorem inner_spacetimeTranslate (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 4 → ℝ) (x y : OSHilbert D) :
    ⟪ℰ.spacetimeTranslate htrans a x, ℰ.spacetimeTranslate htrans a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  unfold spacetimeTranslate
  simp only [ContinuousLinearMap.comp_apply]
  rw [ℰ.inner_realTimeUnitary, inner_osSpatialTranslate]

@[simp]
theorem norm_spacetimeTranslate (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 4 → ℝ) (x : OSHilbert D) :
    ‖ℰ.spacetimeTranslate htrans a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ℰ.inner_spacetimeTranslate htrans a x x]

def complexSpacetimeStep (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (ℰ.Z z hz).comp (osSpatialTranslate D htrans a)

theorem norm_complexSpacetimeStep_le (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (z : ℂ) (hz : z ∈ rightHalfPlane)
    (a : Fin 3 → ℝ) (x : OSHilbert D) :
    ‖ℰ.complexSpacetimeStep htrans z hz a x‖ ≤ ‖x‖ := by
  unfold complexSpacetimeStep
  simp only [ContinuousLinearMap.comp_apply]
  have h1 := ℰ.contraction z hz (osSpatialTranslate D htrans a x)
  have h2 : ‖osSpatialTranslate D htrans a x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
        inner_osSpatialTranslate D htrans a x x]
  exact h1.trans_eq h2

theorem complexSpacetimeStep_real_zero_eq_contraction (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (τ : ℝ) (hτ : 0 ≤ τ) :
    ℰ.complexSpacetimeStep htrans (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) 0 =
      osContractionSemigroup D hcontr τ hτ := by
  unfold complexSpacetimeStep
  rw [ℰ.real_eq, osSpatialTranslate_zero, ContinuousLinearMap.comp_id]

theorem complexSpacetimeStep_imag_eq_spacetimeTranslate (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 4 → ℝ) :
    ℰ.complexSpacetimeStep htrans (Complex.I * (a 0 : ℂ))
      (mul_I_mem_rightHalfPlane (a 0)) (spatialPart a) =
      ℰ.spacetimeTranslate htrans a := rfl

end OSHolomorphicSemigroup

section CanonicalOSHolomorphicSemigroup

open scoped NNReal

theorem osContractionSemigroup_nonneg {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D) (τ : ℝ) (hτ : 0 ≤ τ) :
    0 ≤ osContractionSemigroup D hcontr τ hτ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
      (osContractionSemigroup_isPositive D htrans hcontr τ hτ))

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_osConcatPoint_timeShift_right (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) :
    Continuous (fun τ : ℝ => osConcatPoint j k x (fun i => y i + euclidTimeVec τ)) := by
  refine continuous_pi (fun m => continuous_pi (fun μ => ?_))
  by_cases hm : m.val < j
  · have h_eq : m = Fin.castAdd k ⟨m.val, hm⟩ := by ext; rfl
    have h_fn : (fun τ : ℝ => osConcatPoint j k x (fun i => y i + euclidTimeVec τ) m μ) =
        fun _ : ℝ => euclidTimeReflect (x (Fin.rev ⟨m.val, hm⟩)) μ := by
      ext τ
      conv_lhs => rw [h_eq]
      rw [osConcatPoint_castAdd]
    rw [h_fn]
    exact continuous_const
  · have h_ge : j ≤ m.val := by omega
    have h_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext; dsimp; omega
    have h_fn : (fun τ : ℝ => osConcatPoint j k x (fun i => y i + euclidTimeVec τ) m μ) =
        fun τ : ℝ => y ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ μ +
          euclidTimeVec τ μ := by
      ext τ
      conv_lhs => rw [h_eq]
      rw [osConcatPoint_natAdd, Pi.add_apply]
    rw [h_fn]
    have h_vec : Continuous (fun τ : ℝ => euclidTimeVec τ μ) := by
      by_cases hμ : μ = 0
      · subst hμ
        have h_id : (fun τ : ℝ => euclidTimeVec τ 0) = fun τ : ℝ => τ := by
          ext τ; simp [euclidTimeVec]
        rw [h_id]
        exact continuous_id'
      · have h_z : (fun τ : ℝ => euclidTimeVec τ μ) = fun _ : ℝ => (0 : ℝ) := by
          ext τ; simp [euclidTimeVec, hμ]
        rw [h_z]
        exact continuous_const
    exact continuous_const.add h_vec

lemma continuousAt_osKernel_timeShift_zero {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (𝒮 n α) (orderedEuclidN n))
    (A B : OSConfig ι) :
    ContinuousAt (fun t : ℝ≥0 => osKernel S 𝒮 A (osConfigTimeShift (t : ℝ) t.2 B)) 0 := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  rw [ContinuousAt]
  dsimp [osKernel, osConfigTimeShift]
  refine tendsto_finsetSum _ (fun β _ => ?_)
  refine Tendsto.mul tendsto_const_nhds ?_
  let φ : ℝ≥0 → (Fin (j + k) → Fin 4 → ℝ) :=
    fun t => osConcatPoint j k x (fun i => y i + euclidTimeVec (t : ℝ))
  have hφ_cont : Continuous φ :=
    (continuous_osConcatPoint_timeShift_right j k x y).comp NNReal.continuous_coe
  have hφ0 : φ 0 = osConcatPoint j k x y := by
    dsimp [φ]
    congr 1
    ext i μ
    simp
  have h_mem : φ 0 ∈ orderedEuclidN (j + k) := by
    rw [hφ0]
    exact osConcatPoint_mem_orderedEuclidN j k hx hy
  have h_schw_at : ContinuousAt (𝒮 (j + k) (osConcatIdx j k β α')) (φ 0) :=
    (hcont (j + k) (osConcatIdx j k β α')).continuousAt
      ((isOpen_orderedEuclidN (j + k)).mem_nhds h_mem)
  exact (ContinuousAt.comp (g := 𝒮 (j + k) (osConcatIdx j k β α')) (f := φ)
    h_schw_at hφ_cont.continuousAt).tendsto

lemma tendsto_osContractionSemigroup_osBasis_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (A : OSConfig ι) :
    Tendsto (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A))
      (𝓝 0) (𝓝 (osBasis D A)) := by
  have h_basis_shift : ∀ t : ℝ≥0,
      osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A) =
        osBasis D (osConfigTimeShift (t : ℝ) t.2 A) := by
    intro t
    change osContractionSemigroup D hcontr (t : ℝ) t.2 (toOSHilbert D (osBasisPre D A)) =
      toOSHilbert D (osBasisPre D (osConfigTimeShift (t : ℝ) t.2 A))
    rw [osContractionSemigroup_toOSHilbert D hcontr (t : ℝ) t.2 (osBasisPre D A)]
    dsimp [osTimeShiftLM]
    rw [osLiftConfigMap_osBasisPre]
  have h_z0 : osConfigTimeShift ((0 : ℝ≥0) : ℝ) (0 : ℝ≥0).2 A = A :=
    osConfigTimeShift_zero A
  have h_k1 : Tendsto
      (fun t : ℝ≥0 => RCLike.re (osKernel S D.𝒮 A (osConfigTimeShift (t : ℝ) t.2 A)))
      (𝓝 0) (𝓝 (RCLike.re (osKernel S D.𝒮 A A))) := by
    have h0 : Tendsto
        (fun t : ℝ≥0 => osKernel S D.𝒮 A (osConfigTimeShift (t : ℝ) t.2 A))
        (𝓝 0) (𝓝 (osKernel S D.𝒮 A A)) := by
      have hc := (continuousAt_osKernel_timeShift_zero S D.𝒮 hcont A A).tendsto
      rwa [h_z0] at hc
    exact ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp h0
  have h_k2 : Tendsto
      (fun t : ℝ≥0 => RCLike.re
        (osKernel S D.𝒮 A (osConfigTimeShift (((2 * t : ℝ≥0) : ℝ)) (2 * t).2 A)))
      (𝓝 0) (𝓝 (RCLike.re (osKernel S D.𝒮 A A))) := by
    have h_mul : Tendsto (fun t : ℝ≥0 => (2 : ℝ≥0) * t) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 => (2 : ℝ≥0) * t) :=
        (continuous_const (y := (2 : ℝ≥0))).mul continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ≥0))).tendsto
    have h0 : Tendsto
        (fun t : ℝ≥0 => osKernel S D.𝒮 A (osConfigTimeShift (((2 * t : ℝ≥0) : ℝ)) (2 * t).2 A))
        (𝓝 0) (𝓝 (osKernel S D.𝒮 A A)) := by
      have hc := (continuousAt_osKernel_timeShift_zero S D.𝒮 hcont A A).tendsto.comp h_mul
      rwa [h_z0] at hc
    exact ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp h0
  have h_sq : Tendsto
      (fun t : ℝ≥0 =>
        ‖osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A) - osBasis D A‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    have h_eq : (fun t : ℝ≥0 =>
        ‖osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A) - osBasis D A‖ ^ 2) =
        fun t : ℝ≥0 =>
          RCLike.re (osKernel S D.𝒮 A (osConfigTimeShift (((2 * t : ℝ≥0) : ℝ)) (2 * t).2 A)) -
            2 * RCLike.re (osKernel S D.𝒮 A (osConfigTimeShift (t : ℝ) t.2 A)) +
            RCLike.re (osKernel S D.𝒮 A A) := by
      ext t
      rw [h_basis_shift t, norm_sub_sq (𝕜 := ℂ),
          @norm_sq_eq_re_inner ℂ (OSHilbert D) _ _ _
            (osBasis D (osConfigTimeShift (t : ℝ) t.2 A)),
          @norm_sq_eq_re_inner ℂ (OSHilbert D) _ _ _ (osBasis D A),
          inner_osBasis, inner_osBasis, inner_osBasis,
          osKernel_timeShift_symm S D.𝒮 htrans (t : ℝ) t.2 A (osConfigTimeShift (t : ℝ) t.2 A),
          osKernel_timeShift_symm S D.𝒮 htrans (t : ℝ) t.2 A A,
          ← osConfigTimeShift_add (t : ℝ) (t : ℝ) t.2 t.2 A]
      have h_two : osConfigTimeShift ((t : ℝ) + (t : ℝ)) (add_nonneg t.2 t.2) A =
          osConfigTimeShift (((2 * t : ℝ≥0) : ℝ)) (2 * t).2 A := by
        congr 1
        push_cast
        ring
      rw [h_two]
    rw [h_eq]
    have h_z : RCLike.re (osKernel S D.𝒮 A A) - 2 * RCLike.re (osKernel S D.𝒮 A A) +
        RCLike.re (osKernel S D.𝒮 A A) = 0 := by ring
    have h_lim := (h_k2.sub (h_k1.const_mul 2)).add
      (tendsto_const_nhds (x := RCLike.re (osKernel S D.𝒮 A A)))
    rwa [h_z] at h_lim
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp h_sq (ε ^ 2) (by positivity) with ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm]
  have h_lt_sq : ‖osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A) - osBasis D A‖ ^ 2 <
      ε ^ 2 := by
    have hd := h_δ ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h_lt_sq

lemma osPreHilbert_eq_sum_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ : OSPreHilbertSpace D) :
    Ψ = ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasisPre D A := by
  apply OSPreHilbertSpace.ext
  have h_map : (∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasisPre D A).toFinsupp =
      ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • Finsupp.single A (1 : ℂ) :=
    map_sum (OSPreHilbertSpace.equivFinsupp D) _ _
  rw [h_map]
  simpa [Finsupp.sum] using (Finsupp.sum_single Ψ.toFinsupp).symm

lemma tendsto_osContractionSemigroup_toOSHilbert_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (Ψ : OSPreHilbertSpace D) :
    Tendsto (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 (toOSHilbert D Ψ))
      (𝓝 0) (𝓝 (toOSHilbert D Ψ)) := by
  have h_exp : toOSHilbert D Ψ =
      ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis D A := by
    conv_lhs => rw [osPreHilbert_eq_sum_osBasisPre D Ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun A _ => map_smul (toOSHilbert D) _ _)
  have h_fn : (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 (toOSHilbert D Ψ)) =
      fun t : ℝ≥0 => ∑ A ∈ Ψ.toFinsupp.support,
        Ψ.toFinsupp A • osContractionSemigroup D hcontr (t : ℝ) t.2 (osBasis D A) := by
    ext t
    rw [h_exp, map_sum]
    refine Finset.sum_congr rfl (fun A _ => map_smul _ _ _)
  rw [h_fn, h_exp]
  exact tendsto_finsetSum _ (fun A _ =>
    (tendsto_osContractionSemigroup_osBasis_zero D htrans hcontr hcont A).const_smul _)

lemma tendsto_osContractionSemigroup_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    Tendsto (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 x) (𝓝 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.denseRange_iff.mp
      (UniformSpace.Completion.denseRange_coe (α := OSPreHilbertSpace D))
      x (ε / 3) (by positivity) with ⟨Ψ, hΨ_dist⟩
  let y : OSHilbert D := toOSHilbert D Ψ
  have hy_lt : ‖y - x‖ < ε / 3 := by
    rw [dist_comm, dist_eq_norm] at hΨ_dist
    exact hΨ_dist
  rcases Metric.tendsto_nhds_nhds.mp
      (tendsto_osContractionSemigroup_toOSHilbert_zero D htrans hcontr hcont Ψ)
      (ε / 3) (by positivity) with ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm]
  let Tt := osContractionSemigroup D hcontr (t : ℝ) t.2
  have h_split : Tt x - x = Tt (x - y) + (Tt y - y) + (y - x) := by
    rw [map_sub]
    abel
  rw [h_split]
  have h1 : ‖Tt (x - y)‖ ≤ ‖y - x‖ :=
    (norm_osContractionSemigroup_le D hcontr (t : ℝ) t.2 (x - y)).trans_eq (norm_sub_rev x y)
  have h2 : ‖Tt y - y‖ < ε / 3 := by
    simpa [Tt, y, dist_eq_norm] using h_δ ht
  calc ‖Tt (x - y) + (Tt y - y) + (y - x)‖
      ≤ ‖Tt (x - y)‖ + ‖Tt y - y‖ + ‖y - x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem continuous_osContractionSemigroup_of_continuousOn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    Continuous (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 x) :=
  continuous_semigroup_of_tendsto_zero
    (fun s t => osContractionSemigroup_add D hcontr (s : ℝ) (t : ℝ) s.2 t.2)
    (fun t y => norm_osContractionSemigroup_le D hcontr (t : ℝ) t.2 y)
    (tendsto_osContractionSemigroup_zero D htrans hcontr hcont) x

theorem continuous_osContractionSemigroup_of_smooth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    Continuous (fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2 x) :=
  continuous_osContractionSemigroup_of_continuousOn D htrans hcontr
    (fun n α => (hsmooth n α).continuousOn) x

def canonicalOSHolomorphicSemigroupOfContinuousOn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n)) :
    OSHolomorphicSemigroup D hcontr where
  Z z hz := semigroupRightHalfPlane
    (T := fun t : ℝ≥0 => osContractionSemigroup D hcontr (t : ℝ) t.2)
    (fun s t => osContractionSemigroup_add D hcontr (s : ℝ) (t : ℝ) s.2 t.2)
    (fun t => osContractionSemigroup_nonneg D htrans hcontr (t : ℝ) t.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    z hz
  real_eq τ hτ := by
    let t : ℝ≥0 := ⟨τ, hτ⟩
    exact semigroupRightHalfPlane_real_eq
      (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
      (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
      (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
      (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
      (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
      t
  map_add z₁ z₂ hz₁ hz₂ := semigroupRightHalfPlane_add
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    hz₁ hz₂
  vacuum z hz := semigroupRightHalfPlane_fix
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    (fun s => osContractionSemigroup_vacuum D hcontr (s : ℝ) s.2) hz
  contraction z hz x := norm_semigroupRightHalfPlane_apply_le
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    hz x
  adjoint_symm z hz x y := inner_semigroupRightHalfPlane_adjoint
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    hz x y
  comm_spatial htrans' a z hz := commute_semigroupRightHalfPlane
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr hcont)
    (osSpatialTranslate_comm_osContractionSemigroup D htrans' hcontr a 1 zero_le_one) hz

def canonicalOSHolomorphicSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n)) :
    OSHolomorphicSemigroup D hcontr :=
  canonicalOSHolomorphicSemigroupOfContinuousOn D htrans hcontr
    (fun n α => (hsmooth n α).continuousOn)

def canonicalOSHolomorphicSemigroupTotal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (z : ℂ) : OSHilbert D →L[ℂ] OSHilbert D :=
  semigroupRightHalfPlaneTotal
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr
      (fun n α => (hsmooth n α).continuousOn))
    z

theorem canonicalOSHolomorphicSemigroupTotal_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z =
      (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).Z z hz := by
  unfold canonicalOSHolomorphicSemigroupTotal semigroupRightHalfPlaneTotal
  exact dite_eq_left hz

theorem differentiableOn_canonicalOSHolomorphicSemigroupTotal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n)) :
    DifferentiableOn ℂ (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth)
      {z : ℂ | 0 < z.re} :=
  differentiableOn_semigroupRightHalfPlaneTotal
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr
      (fun n α => (hsmooth n α).continuousOn))

theorem continuousOn_canonicalOSHolomorphicSemigroupTotal_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    ContinuousOn (fun z : ℂ => canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z x)
      rightHalfPlane :=
  continuousOn_semigroupRightHalfPlaneTotal_apply
    (T := fun s : ℝ≥0 => osContractionSemigroup D hcontr (s : ℝ) s.2)
    (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
    (osContractionSemigroup_zero D hcontr)
    (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
    (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
    (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr
      (fun n α => (hsmooth n α).continuousOn))
    x

def OSAxioms.canonicalHolomorphicSemigroup_of_contraction
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData) :
    OSHolomorphicSemigroup hOS.toReflectionPositiveData hcontr :=
  canonicalOSHolomorphicSemigroup hOS.toReflectionPositiveData
    hOS.os1_translation hcontr hOS.os0_smooth

end CanonicalOSHolomorphicSemigroup

lemma timeUnitVec_mem_forward_light_cone :
    euclidTimeVec 1 ∈ forward_light_cone := by
  dsimp [forward_light_cone]
  rw [minkowskiInner_explicit]
  simp [euclidTimeVec]

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_eq_of_tubeExtension_eq {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hH : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → E₁.H n α z = E₂.H n α z) :
    W₁ = W₂ := by
  ext n α f
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have hb₁ := E₁.boundary n α f (euclidTimeVec 1) hv
  have hb₂ := E₂.boundary n α f (euclidTimeVec 1) hv
  have h_ev : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      E₁.H n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) *
        f x) =ᶠ[𝓝[>] (0 : ℝ)]
    (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      E₂.H n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) *
        f x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    congr 1
    ext x
    congr 1
    apply hH n α
    intro i hi
    change (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
        Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
      (fun j m => (x j m : ℂ) +
        Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) ⟨i.val + 1, hi⟩) k).im)) ∈
      forward_light_cone
    have h_im : (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
          Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
        (fun j m => (x j m : ℂ) +
          Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) ⟨i.val + 1, hi⟩) k).im)) =
        fun k : Fin 4 => if k = 0 then t else 0 := by
      ext k
      fin_cases k
      · simp [euclidTimeVec, Complex.sub_im, Complex.add_im]; ring
      all_goals simp [euclidTimeVec, Complex.sub_im]
    rw [h_im]
    dsimp [forward_light_cone]
    rw [minkowskiInner_explicit]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
    exact ⟨ht, mul_pos ht ht⟩
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb₁.congr' h_ev) hb₂

omit [Fintype ι] [DecidableEq ι] in
def ForwardTubeRigidFromEuclid {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂) : Prop :=
  (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x) →
  ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n → E₁.H n α z = E₂.H n α z

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_eq_of_schwingerFromTube_eq {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hrigid : ForwardTubeRigidFromEuclid E₁ E₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x) :
    W₁ = W₂ :=
  wightman_eq_of_tubeExtension_eq E₁ E₂ (hrigid hS)

structure OSReconstructedWightman (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) where
  osAxioms : OSAxioms R S η 𝒮
  contraction : OSContractionCondition osAxioms.toReflectionPositiveData
  semigroup : OSHolomorphicSemigroup osAxioms.toReflectionPositiveData contraction
  W : WightmanFamily ι
  E : TubeExtension W
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x
  tube_covariant : TubeCovariant R E
  tube_pct : TubePCT η R E
  spectrum : ZeroMomentumSpectrumCondition W
  poincare : PoincareCovariant R W
  weakLocality : WeakLocality η W
  positivity : Positivity S W

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightman_unique (P₁ P₂ : OSReconstructedWightman R S η 𝒮)
    (hrigid : ForwardTubeRigidFromEuclid P₁.E P₂.E) :
    P₁.W = P₂.W := by
  apply wightman_eq_of_schwingerFromTube_eq P₁.E P₂.E hrigid
  intro n α x hx
  rw [← P₁.schwinger_eq n α x hx, ← P₂.schwinger_eq n α x hx]

theorem complexCovariant (P : OSReconstructedWightman R S η 𝒮) :
    ComplexCovariant R P.E :=
  complex_covariance_of_real R P.W P.E P.tube_covariant

theorem wightman_pct (P : OSReconstructedWightman R S η 𝒮) :
    WightmanPCT η R P.W :=
  wightman_pct_theorem R P.W P.spectrum P.poincare P.weakLocality

theorem schwinger_spin_parity_selection (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) (α : Fin n → ι) :
    𝒮 n α x = ε ^ n * 𝒮 n α x := by
  rw [P.schwinger_eq n α x hx]
  exact schwingerFromTube_spin_parity_selection R P.W P.E P.tube_covariant hε n x hx α

theorem schwinger_eq_zero_of_odd_fermion (P : OSReconstructedWightman R S η 𝒮)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → ι) :
    𝒮 n α x = 0 := by
  rw [P.schwinger_eq n α x hx]
  exact schwingerFromTube_eq_zero_of_odd_fermion R P.W P.E P.tube_covariant hε n hn x hx α

end OSReconstructedWightman

def vladimirovOSReconstruction (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) (hpos : Positivity S W)
    (hherm : TubeWickHermiticity S (vladimirovTubeExtension R W hspec hP))
    (hrp : OSReflectionPositive S (vladimirovSchwinger W))
    (hcontr : OSContractionCondition
      { 𝒮 := vladimirovSchwinger W
        hermiticity := schwingerFromTube_os_hermiticity S _ hherm
        positivity := hrp })
    (ℰ : OSHolomorphicSemigroup
      { 𝒮 := vladimirovSchwinger W
        hermiticity := schwingerFromTube_os_hermiticity S _ hherm
        positivity := hrp }
      hcontr) :
    OSReconstructedWightman R S η (vladimirovSchwinger W) where
  osAxioms := schwingerFromTube_osAxioms R S W (vladimirovTubeExtension R W hspec hP)
    (vladimirov_tubeTranslationInvariant R W hspec hP)
    (vladimirov_tubeCovariant R W hspec hP)
    hherm
    (fun n α z hz => vladimirov_tube_pct_theorem R W hspec hP hloc n z hz α) hrp
  contraction := hcontr
  semigroup := ℰ
  W := W
  E := vladimirovTubeExtension R W hspec hP
  schwinger_eq := fun _ _ _ _ => rfl
  tube_covariant := vladimirov_tubeCovariant R W hspec hP
  tube_pct := fun n α z hz => vladimirov_tube_pct_theorem R W hspec hP hloc n z hz α
  spectrum := hspec
  poincare := hP
  weakLocality := hloc
  positivity := hpos

theorem osterwalder_schrader_master_theorem
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (P : OSReconstructedWightman R S η 𝒮) :
    (∀ a b : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (a + b) =
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a).comp
          (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation b)) ∧
    (∀ a : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a
        (osVacuum P.osAxioms.toReflectionPositiveData) =
        osVacuum P.osAxioms.toReflectionPositiveData) ∧
    ComplexCovariant R P.E ∧
    WightmanPCT η R P.W :=
  ⟨P.semigroup.spacetimeTranslate_add P.osAxioms.os1_translation,
   P.semigroup.spacetimeTranslate_vacuum P.osAxioms.os1_translation,
   P.complexCovariant,
   P.wightman_pct⟩

def wickFlatLinearEquiv (n : ℕ) : (Fin n × Fin 4 → ℂ) ≃ₗ[ℂ] (Fin n → Fin 4 → ℂ) where
  toFun w i μ := if μ = 0 then w (i, 0) * Complex.I else w (i, μ)
  map_add' w₁ w₂ := by
    ext i μ
    dsimp
    split_ifs <;> ring
  map_smul' c w := by
    ext i μ
    dsimp
    split_ifs <;> ring
  invFun z p := if p.2 = 0 then -Complex.I * z p.1 0 else z p.1 p.2
  left_inv w := by
    ext ⟨i, μ⟩
    dsimp
    split_ifs with h
    · subst h
      calc -Complex.I * (w (i, 0) * Complex.I)
          = -(Complex.I * Complex.I) * w (i, 0) := by ring
        _ = w (i, 0) := by rw [Complex.I_mul_I]; ring
    · rfl
  right_inv z := by
    ext i μ
    dsimp
    split_ifs with h
    · subst h
      calc (-Complex.I * z i 0) * Complex.I
          = -(Complex.I * Complex.I) * z i 0 := by ring
        _ = z i 0 := by rw [Complex.I_mul_I]; ring
    · rfl

def wickFlatCLE (n : ℕ) : (Fin n × Fin 4 → ℂ) ≃L[ℂ] (Fin n → Fin 4 → ℂ) :=
  (wickFlatLinearEquiv n).toContinuousLinearEquiv

def ofRealFlat (n : ℕ) : (Fin n × Fin 4 → ℝ) →L[ℝ] (Fin n × Fin 4 → ℂ) :=
  ContinuousLinearMap.pi
    (fun p => ContinuousLinearMap.comp Complex.ofRealCLM (ContinuousLinearMap.proj p))

lemma ofRealFlat_apply (n : ℕ) (t : Fin n × Fin 4 → ℝ) :
    ofRealFlat n t = fun p => (t p : ℂ) := rfl

lemma wickFlatCLE_ofRealFlat (n : ℕ) (t : Fin n × Fin 4 → ℝ) :
    wickFlatCLE n (ofRealFlat n t) = wickEmbedN n (fun i μ => t (i, μ)) := by
  ext i μ
  change (if μ = 0 then (t (i, 0) : ℂ) * Complex.I else (t (i, μ) : ℂ)) =
    wickEmbed (fun m => t (i, m)) μ
  fin_cases μ <;> simp [wickEmbed]

lemma wickFlatCLE_ofRealFlat_uncurry (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickFlatCLE n (ofRealFlat n (fun p => x p.1 p.2)) = wickEmbedN n x := by
  rw [wickFlatCLE_ofRealFlat]

lemma wickFlatCLE_symm_wickEmbedN (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    (wickFlatCLE n).symm (wickEmbedN n x) = ofRealFlat n (fun p => x p.1 p.2) := by
  rw [← wickFlatCLE_ofRealFlat_uncurry n x]
  exact (wickFlatCLE n).symm_apply_apply _

theorem analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN (n : ℕ)
    {f g : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n))
    (hg : AnalyticOn ℂ g (forward_tube_n n))
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : x₀ ∈ orderedEuclidN n)
    (h_ev : ∀ᶠ x in 𝓝 x₀, f (wickEmbedN n x) = g (wickEmbedN n x)) :
    Set.EqOn f g (forward_tube_n n) := by
  let a₀ : Fin n × Fin 4 → ℝ := fun p => x₀ p.1 p.2
  let z₀ : Fin n → Fin 4 → ℂ := wickEmbedN n x₀
  have hz₀ : z₀ ∈ forward_tube_n n := wickEmbedN_mem_forward_tube_n n hx₀
  have hw₀ : wickFlatCLE n (ofRealFlat n a₀) = z₀ :=
    wickFlatCLE_ofRealFlat_uncurry n x₀
  have hf_z₀ : AnalyticAt ℂ f z₀ :=
    hf.analyticAt ((forward_tube_n_isOpen n).mem_nhds hz₀)
  have hg_z₀ : AnalyticAt ℂ g z₀ :=
    hg.analyticAt ((forward_tube_n_isOpen n).mem_nhds hz₀)
  have hf_comp : AnalyticAt ℂ (fun w => f (wickFlatCLE n w)) (ofRealFlat n a₀) := by
    have hf' : AnalyticAt ℂ f (wickFlatCLE n (ofRealFlat n a₀)) := hw₀.symm ▸ hf_z₀
    exact hf'.comp ((wickFlatCLE n).toContinuousLinearMap.analyticAt (ofRealFlat n a₀))
  have hg_comp : AnalyticAt ℂ (fun w => g (wickFlatCLE n w)) (ofRealFlat n a₀) := by
    have hg' : AnalyticAt ℂ g (wickFlatCLE n (ofRealFlat n a₀)) := hw₀.symm ▸ hg_z₀
    exact hg'.comp ((wickFlatCLE n).toContinuousLinearMap.analyticAt (ofRealFlat n a₀))
  have h_uncurry_cont :
      Continuous (fun (t : Fin n × Fin 4 → ℝ) (i : Fin n) (μ : Fin 4) => t (i, μ)) :=
    continuous_pi (fun i => continuous_pi (fun μ => continuous_apply (i, μ)))
  have h_tendsto_uncurry :
      Tendsto (fun (t : Fin n × Fin 4 → ℝ) (i : Fin n) (μ : Fin 4) => t (i, μ))
        (𝓝 a₀) (𝓝 x₀) :=
    h_uncurry_cont.tendsto a₀
  have h_real_ev : ∀ᶠ t : Fin n × Fin 4 → ℝ in 𝓝 a₀,
      f (wickFlatCLE n (ofRealFlat n t)) = g (wickFlatCLE n (ofRealFlat n t)) := by
    filter_upwards [h_tendsto_uncurry.eventually h_ev] with t ht
    rw [wickFlatCLE_ofRealFlat]
    exact ht
  have h_nhds_flat := Analysis.analytic_nhds_eq_of_real_eq_N
    (fun w => f (wickFlatCLE n w)) (fun w => g (wickFlatCLE n w))
    a₀ (ofRealFlat n) (ofRealFlat_apply n) hf_comp hg_comp h_real_ev
  have h_tendsto : Tendsto (wickFlatCLE n).symm (𝓝 z₀) (𝓝 (ofRealFlat n a₀)) := by
    rw [← wickFlatCLE_symm_wickEmbedN n x₀]
    exact (wickFlatCLE n).symm.continuous.tendsto z₀
  have h_nhds_z₀ : f =ᶠ[𝓝 z₀] g := by
    filter_upwards [h_tendsto.eventually h_nhds_flat] with z hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  have hf_nhd : AnalyticOnNhd ℂ f (forward_tube_n n) :=
    (forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd.mp hf
  have hg_nhd : AnalyticOnNhd ℂ g (forward_tube_n n) :=
    (forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd.mp hg
  exact hf_nhd.eqOn_of_preconnected_of_eventuallyEq hg_nhd
    (forward_tube_is_connected n).isPreconnected hz₀ h_nhds_z₀

theorem analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq (n : ℕ)
    {f g : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n))
    (hg : AnalyticOn ℂ g (forward_tube_n n))
    (h_eq : ∀ x ∈ posOrderedEuclidN n, f (wickEmbedN n x) = g (wickEmbedN n x)) :
    Set.EqOn f g (forward_tube_n n) := by
  have hx₀_pos : euclidOrderedBasePoint n ∈ posOrderedEuclidN n :=
    euclidOrderedBasePoint_mem_posOrderedEuclidN n
  apply analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN n hf hg hx₀_pos.2
  filter_upwards [(isOpen_posOrderedEuclidN n).mem_nhds hx₀_pos] with x hx
  exact h_eq x hx

theorem analyticOn_forward_tube_eq_of_wickEmbedN_eq (n : ℕ)
    {f g : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n))
    (hg : AnalyticOn ℂ g (forward_tube_n n))
    (h_eq : ∀ x ∈ orderedEuclidN n, f (wickEmbedN n x) = g (wickEmbedN n x)) :
    Set.EqOn f g (forward_tube_n n) :=
  analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n hf hg
    (fun x hx => h_eq x (posOrderedEuclidN_subset_orderedEuclidN n hx))

theorem analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero (n : ℕ)
    {f : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n))
    (h_zero : ∀ x ∈ posOrderedEuclidN n, f (wickEmbedN n x) = 0) :
    ∀ z ∈ forward_tube_n n, f z = 0 :=
  analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n hf
    (analyticOn_const (v := (0 : ℂ))) h_zero

omit [Fintype ι] [DecidableEq ι] in
theorem forwardTubeRigidFromEuclid_holds {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂) :
    ForwardTubeRigidFromEuclid E₁ E₂ := by
  intro hS n α z hz
  exact analyticOn_forward_tube_eq_of_wickEmbedN_eq n
    (E₁.analytic n α) (E₂.analytic n α) (hS n α) hz

omit [Fintype ι] [DecidableEq ι] in
theorem tubeExtension_eq_of_posOrdered_schwingerFromTube_eq {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    E₁.H n α z = E₂.H n α z :=
  analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (E₁.analytic n α) (E₂.analytic n α) (hS n α) hz

omit [Fintype ι] [DecidableEq ι] in
theorem tubeExtension_eq_of_schwingerFromTube_eq {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    E₁.H n α z = E₂.H n α z :=
  forwardTubeRigidFromEuclid_holds E₁ E₂ hS n α z hz

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_eq_of_schwingerFromTube_eq_unconditional {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x) :
    W₁ = W₂ :=
  wightman_eq_of_schwingerFromTube_eq E₁ E₂ (forwardTubeRigidFromEuclid_holds E₁ E₂) hS

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_eq_of_posOrdered_schwingerFromTube_eq {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → schwingerFromTube E₁ n α x = schwingerFromTube E₂ n α x) :
    W₁ = W₂ :=
  wightman_eq_of_tubeExtension_eq E₁ E₂
    (tubeExtension_eq_of_posOrdered_schwingerFromTube_eq E₁ E₂ hS)

omit [Fintype ι] [DecidableEq ι] in
lemma wightman_eq_zero_of_tube_eq_zero {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι)
    (hH : ∀ z ∈ forward_tube_n n, E.H n α z = 0)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = 0 := by
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have hb := E.boundary n α f (euclidTimeVec 1) hv
  have h_ev : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      E.H n α (fun i k => (x i k : ℂ) +
        Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) *
        f x) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h_int : (fun x : Fin n → Fin 4 → ℝ =>
        E.H n α (fun i k => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) * f x) =
        fun _ => 0 := by
      ext x
      have hz : (fun i k => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) ∈ forward_tube_n n := by
        intro i hi
        change (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
            Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
          (fun j m => (x j m : ℂ) +
            Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ))
              ⟨i.val + 1, hi⟩) k).im)) ∈
          forward_light_cone
        have h_im : (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
              Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
            (fun j m => (x j m : ℂ) +
              Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ))
                ⟨i.val + 1, hi⟩) k).im)) =
            fun k : Fin 4 => if k = 0 then t else 0 := by
          ext k
          fin_cases k
          · simp [euclidTimeVec, Complex.sub_im, Complex.add_im]; ring
          all_goals simp [euclidTimeVec, Complex.sub_im]
        rw [h_im]
        dsimp [forward_light_cone]
        rw [minkowskiInner_explicit]
        simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
        exact ⟨ht, mul_pos ht ht⟩
      rw [hH _ hz, zero_mul]
    rw [h_int, MeasureTheory.integral_zero]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb.congr' h_ev) tendsto_const_nhds

omit [Fintype ι] [DecidableEq ι] in
theorem exists_posOrderedEuclidN_ne_zero_of_wightman_ne_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (n : ℕ) (α : Fin n → ι)
    {f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ} (hf : W n α f ≠ 0) :
    ∃ x ∈ posOrderedEuclidN n, schwingerFromTube E n α x ≠ 0 := by
  by_contra! h_zero
  have hH_zero : ∀ z ∈ forward_tube_n n, E.H n α z = 0 :=
    analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero n (E.analytic n α) h_zero
  exact hf (wightman_eq_zero_of_tube_eq_zero E n α hH_zero f)

theorem vladimirovSchwinger_eq_imp_wightman_eq (R : HolomorphicLorentzRep ι)
    {W₁ W₂ : WightmanFamily ι}
    (hspec₁ : ZeroMomentumSpectrumCondition W₁) (hP₁ : PoincareCovariant R W₁)
    (hspec₂ : ZeroMomentumSpectrumCondition W₂) (hP₂ : PoincareCovariant R W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → vladimirovSchwinger W₁ n α x = vladimirovSchwinger W₂ n α x) :
    W₁ = W₂ :=
  wightman_eq_of_schwingerFromTube_eq_unconditional
    (vladimirovTubeExtension R W₁ hspec₁ hP₁)
    (vladimirovTubeExtension R W₂ hspec₂ hP₂) hS

theorem vladimirovSchwinger_posOrdered_eq_imp_wightman_eq (R : HolomorphicLorentzRep ι)
    {W₁ W₂ : WightmanFamily ι}
    (hspec₁ : ZeroMomentumSpectrumCondition W₁) (hP₁ : PoincareCovariant R W₁)
    (hspec₂ : ZeroMomentumSpectrumCondition W₂) (hP₂ : PoincareCovariant R W₂)
    (hS : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → vladimirovSchwinger W₁ n α x = vladimirovSchwinger W₂ n α x) :
    W₁ = W₂ :=
  wightman_eq_of_posOrdered_schwingerFromTube_eq
    (vladimirovTubeExtension R W₁ hspec₁ hP₁)
    (vladimirovTubeExtension R W₂ hspec₂ hP₂) hS

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem tube_H_unique (P₁ P₂ : OSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    P₁.E.H n α z = P₂.E.H n α z := by
  apply tubeExtension_eq_of_schwingerFromTube_eq P₁.E P₂.E _ n α z hz
  intro m β x hx
  rw [← P₁.schwinger_eq m β x hx, ← P₂.schwinger_eq m β x hx]

theorem wightman_unique_unconditional (P₁ P₂ : OSReconstructedWightman R S η 𝒮) :
    P₁.W = P₂.W :=
  P₁.wightman_unique P₂ (forwardTubeRigidFromEuclid_holds P₁.E P₂.E)

end OSReconstructedWightman

theorem osterwalder_schrader_complete_master_theorem
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (P : OSReconstructedWightman R S η 𝒮) :
    (∀ a b : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (a + b) =
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a).comp
          (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation b)) ∧
    (∀ a : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a
        (osVacuum P.osAxioms.toReflectionPositiveData) =
        osVacuum P.osAxioms.toReflectionPositiveData) ∧
    ComplexCovariant R P.E ∧
    WightmanPCT η R P.W ∧
    (∀ P' : OSReconstructedWightman R S η 𝒮,
      P'.W = P.W ∧
      ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
        z ∈ forward_tube_n n → P'.E.H n α z = P.E.H n α z) :=
  ⟨P.semigroup.spacetimeTranslate_add P.osAxioms.os1_translation,
   P.semigroup.spacetimeTranslate_vacuum P.osAxioms.os1_translation,
   P.complexCovariant,
   P.wightman_pct,
   fun P' => ⟨P'.wightman_unique_unconditional P, P'.tube_H_unique P⟩⟩

namespace IsPoly

lemma prod {κ : Type*} (s : Finset κ) (f : κ → SL2C × SL2C → ℂ)
    (h : ∀ i ∈ s, IsPoly (f i)) : IsPoly fun p => ∏ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

lemma swap {f : SL2C × SL2C → ℂ} (hf : IsPoly f) :
    IsPoly fun p => f (p.2, p.1) := by
  rcases hf with ⟨P, hP⟩
  refine ⟨MvPolynomial.rename Sum.swap P, fun p => ?_⟩
  have h_pt : polyPt (p.2, p.1) = polyPt p ∘ Sum.swap := by
    ext (a | a) <;> rfl
  dsimp
  rw [hP (p.2, p.1), MvPolynomial.eval_rename, h_pt]

end IsPoly

def rightWeylRep : HolomorphicLorentzRep (Fin 2) where
  σ :=
    { toFun := fun p => (p.2 : Matrix (Fin 2) (Fin 2) ℂ)
      map_one' := by simp
      map_mul' := fun p q => by simp }
  polynomial i j := IsPoly.coordB i j

lemma rightWeylRep_spinParity : rightWeylRep.HasSpinParity (-1) := by
  refine ⟨?_, Or.inr rfl⟩
  change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp [Matrix.SpecialLinearGroup.coe_neg]

def chiralSwapRep (R : HolomorphicLorentzRep ι) : HolomorphicLorentzRep ι where
  σ :=
    { toFun := fun p => R.σ (p.2, p.1)
      map_one' := R.σ.map_one
      map_mul' := fun p q => R.σ.map_mul (p.2, p.1) (q.2, q.1) }
  polynomial i j := IsPoly.swap (R.polynomial i j)

lemma chiralSwapRep_spinParity {R : HolomorphicLorentzRep ι} {ε : ℂ}
    (hε : R.HasSpinParity ε) :
    (chiralSwapRep R).HasSpinParity ε :=
  hε

@[simp]
lemma chiralSwapRep_leftWeylRep : chiralSwapRep leftWeylRep = rightWeylRep := rfl

@[simp]
lemma chiralSwapRep_rightWeylRep : chiralSwapRep rightWeylRep = leftWeylRep := rfl

def directSumRep {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂) :
    HolomorphicLorentzRep (ι₁ ⊕ ι₂) where
  σ :=
    { toFun := fun p => Matrix.fromBlocks (R₁.σ p) 0 0 (R₂.σ p)
      map_one' := by simp [Matrix.fromBlocks_one]
      map_mul' := fun p q => by simp [Matrix.fromBlocks_multiply] }
  polynomial i j := by
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · exact R₁.polynomial i₁ j₁
    · exact IsPoly.const 0
    · exact IsPoly.const 0
    · exact R₂.polynomial i₂ j₂

lemma directSumRep_spinParity {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂} {ε : ℂ}
    (h₁ : R₁.HasSpinParity ε) (h₂ : R₂.HasSpinParity ε) :
    (directSumRep R₁ R₂).HasSpinParity ε := by
  refine ⟨?_, h₁.2⟩
  change Matrix.fromBlocks (R₁.σ (-1, -1)) 0 0 (R₂.σ (-1, -1)) =
    ε • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ)
  rw [h₁.1, h₂.1, ← Matrix.fromBlocks_one]
  ext (i₁ | i₂) (j₁ | j₂) <;> simp [Matrix.one_apply]

def diracRep : HolomorphicLorentzRep (Fin 2 ⊕ Fin 2) :=
  directSumRep leftWeylRep rightWeylRep

lemma diracRep_spinParity : diracRep.HasSpinParity (-1) :=
  directSumRep_spinParity leftWeylRep_spinParity rightWeylRep_spinParity

def tensorProdRep {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂) :
    HolomorphicLorentzRep (ι₁ × ι₂) where
  σ :=
    { toFun := fun p i j => R₁.σ p i.1 j.1 * R₂.σ p i.2 j.2
      map_one' := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
          simp [h1, h2, Matrix.one_apply, Prod.ext_iff]
      map_mul' := fun p q => by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        change (R₁.σ (p * q) i₁ j₁ * R₂.σ (p * q) i₂ j₂ : ℂ) =
          ∑ k : ι₁ × ι₂, (R₁.σ p i₁ k.1 * R₂.σ p i₂ k.2) * (R₁.σ q k.1 j₁ * R₂.σ q k.2 j₂)
        rw [R₁.σ.map_mul, R₂.σ.map_mul, Matrix.mul_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
        ring }
  polynomial i j := IsPoly.mul (R₁.polynomial i.1 j.1) (R₂.polynomial i.2 j.2)

lemma tensorProdRep_spinParity {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂} {ε₁ ε₂ : ℂ}
    (h₁ : R₁.HasSpinParity ε₁) (h₂ : R₂.HasSpinParity ε₂) :
    (tensorProdRep R₁ R₂).HasSpinParity (ε₁ * ε₂) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change R₁.σ (-1, -1) i₁ j₁ * R₂.σ (-1, -1) i₂ j₂ =
      ((ε₁ * ε₂) • (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)) (i₁, i₂) (j₁, j₂)
    rw [h₁.1, h₂.1]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  · rcases h₁.2 with rfl | rfl <;> rcases h₂.2 with rfl | rfl <;> simp

def multiSpinorRep (m : ℕ) (R : HolomorphicLorentzRep ι) :
    HolomorphicLorentzRep (Fin m → ι) where
  σ :=
    { toFun := fun p α β => ∏ k : Fin m, R.σ p (α k) (β k)
      map_one' := by
        ext α β
        rw [R.σ.map_one]
        by_cases h : α = β
        · subst h
          simp
        · rw [Matrix.one_apply_ne h]
          obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
            by_contra hc
            push Not at hc
            exact h (funext hc)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
      map_mul' := fun p q => by
        ext α β
        change (∏ k : Fin m, R.σ (p * q) (α k) (β k) : ℂ) =
          ∑ γ : Fin m → ι, (∏ k : Fin m, R.σ p (α k) (γ k)) * (∏ k : Fin m, R.σ q (γ k) (β k))
        simp_rw [R.σ.map_mul, Matrix.mul_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.prod_mul_distrib] }
  polynomial α β :=
    IsPoly.prod Finset.univ (fun k p => R.σ p (α k) (β k)) (fun k _ => R.polynomial (α k) (β k))

lemma neg_one_pow_eq_one_or_neg_one (m : ℕ) :
    (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
  rcases Nat.even_or_odd m with hm | hm
  · exact Or.inl (Even.neg_one_pow hm)
  · exact Or.inr (Odd.neg_one_pow hm)

lemma spinParity_pow {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (m : ℕ) :
    ε ^ m = 1 ∨ ε ^ m = -1 := by
  rcases hε with rfl | rfl
  · exact Or.inl (one_pow m)
  · exact neg_one_pow_eq_one_or_neg_one m

lemma multiSpinorRep_spinParity (m : ℕ) {R : HolomorphicLorentzRep ι} {ε : ℂ}
    (hε : R.HasSpinParity ε) :
    (multiSpinorRep m R).HasSpinParity (ε ^ m) := by
  refine ⟨?_, spinParity_pow hε.2 m⟩
  ext α β
  change (∏ k : Fin m, R.σ (-1, -1) (α k) (β k)) =
    (ε ^ m) * (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) α β
  rw [prod_spinParity R ε hε m α β]
  by_cases h : α = β <;> simp [h, Matrix.one_apply]

def spinorTensorRep (m₁ m₂ : ℕ) :
    HolomorphicLorentzRep ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :=
  tensorProdRep (multiSpinorRep m₁ leftWeylRep) (multiSpinorRep m₂ rightWeylRep)

lemma spinorTensorRep_spinParity (m₁ m₂ : ℕ) :
    (spinorTensorRep m₁ m₂).HasSpinParity ((-1 : ℂ) ^ (m₁ + m₂)) := by
  rw [pow_add]
  exact tensorProdRep_spinParity
    (multiSpinorRep_spinParity m₁ leftWeylRep_spinParity)
    (multiSpinorRep_spinParity m₂ rightWeylRep_spinParity)

lemma rightWeylRep_hasPTScalar : rightWeylRep.HasPTScalar 1 := by
  change ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • 1
  simp

lemma directSumRep_hasDiagInvolutivePT {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    (h₁ : R₁.HasDiagInvolutivePT) (h₂ : R₂.HasDiagInvolutivePT) :
    (directSumRep R₁ R₂).HasDiagInvolutivePT := by
  obtain ⟨δ₁, h1_sq, h1_entry⟩ := h₁
  obtain ⟨δ₂, h2_sq, h2_entry⟩ := h₂
  refine ⟨Sum.elim δ₁ δ₂, fun c => by rcases c with c₁ | c₂ <;> simp [h1_sq, h2_sq], ?_⟩
  intro a b
  rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
  · change Matrix.fromBlocks (R₁.σ (-1, 1)) 0 0 (R₂.σ (-1, 1))
      (Sum.inl a₁) (Sum.inl b₁) = _
    simp [h1_entry]
  · change Matrix.fromBlocks (R₁.σ (-1, 1)) 0 0 (R₂.σ (-1, 1))
      (Sum.inl a₁) (Sum.inr b₂) = _
    simp
  · change Matrix.fromBlocks (R₁.σ (-1, 1)) 0 0 (R₂.σ (-1, 1))
      (Sum.inr a₂) (Sum.inl b₁) = _
    simp
  · change Matrix.fromBlocks (R₁.σ (-1, 1)) 0 0 (R₂.σ (-1, 1))
      (Sum.inr a₂) (Sum.inr b₂) = _
    simp [h2_entry]

lemma diracRep_hasDiagInvolutivePT : diracRep.HasDiagInvolutivePT :=
  directSumRep_hasDiagInvolutivePT leftWeylRep_hasPTScalar.toHasDiagInvolutivePT
    rightWeylRep_hasPTScalar.toHasDiagInvolutivePT

lemma tensorProdRep_hasPTScalar {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂} {δ₁ δ₂ : ℂ}
    (h₁ : R₁.HasPTScalar δ₁) (h₂ : R₂.HasPTScalar δ₂) :
    (tensorProdRep R₁ R₂).HasPTScalar (δ₁ * δ₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change R₁.σ (-1, 1) i₁ j₁ * R₂.σ (-1, 1) i₂ j₂ =
    ((δ₁ * δ₂) • (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)) (i₁, i₂) (j₁, j₂)
  rw [h₁, h₂]
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

lemma multiSpinorRep_hasPTScalar (m : ℕ) {R : HolomorphicLorentzRep ι} {δ : ℂ}
    (h : R.HasPTScalar δ) :
    (multiSpinorRep m R).HasPTScalar (δ ^ m) := by
  ext α β
  change (∏ k : Fin m, R.σ (-1, 1) (α k) (β k)) =
    ((δ ^ m) • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ)) α β
  rw [h]
  by_cases hab : α = β
  · subst hab
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero]
    obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
      by_contra hc
      push Not at hc
      exact hab (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Matrix.smul_apply, Matrix.one_apply_ne hk, smul_zero]

lemma spinorTensorRep_hasPTScalar (m₁ m₂ : ℕ) :
    (spinorTensorRep m₁ m₂).HasPTScalar ((-1 : ℂ) ^ m₁) := by
  have h1 : ((-1 : ℂ) ^ m₁) = (-1 : ℂ) ^ m₁ * (1 : ℂ) ^ m₂ := by simp
  rw [h1]
  exact tensorProdRep_hasPTScalar
    (multiSpinorRep_hasPTScalar m₁ leftWeylRep_hasPTScalar)
    (multiSpinorRep_hasPTScalar m₂ rightWeylRep_hasPTScalar)

open Geometry.MatrixAnalysis

def HolomorphicLorentzRep.HasRealConj (R : HolomorphicLorentzRep ι) : Prop :=
  ∀ A B : SL2C, (R.σ (sl2c_conj A, sl2c_conj B)).map star = R.σ (A, B)

lemma leftWeylRep_hasRealConj : leftWeylRep.HasRealConj := by
  intro A B
  ext i j
  change star (star (A.1 i j)) = A.1 i j
  exact star_star _

lemma rightWeylRep_hasRealConj : rightWeylRep.HasRealConj := by
  intro A B
  ext i j
  change star (star (B.1 i j)) = B.1 i j
  exact star_star _

lemma chiralSwapRep_hasRealConj {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj) :
    (chiralSwapRep R).HasRealConj :=
  fun A B => hR B A

lemma tensorProdRep_hasRealConj {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    (h₁ : R₁.HasRealConj) (h₂ : R₂.HasRealConj) :
    (tensorProdRep R₁ R₂).HasRealConj := by
  intro A B
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change star (R₁.σ (sl2c_conj A, sl2c_conj B) i₁ j₁ *
    R₂.σ (sl2c_conj A, sl2c_conj B) i₂ j₂) =
    R₁.σ (A, B) i₁ j₁ * R₂.σ (A, B) i₂ j₂
  have h1' : star (R₁.σ (sl2c_conj A, sl2c_conj B) i₁ j₁) = R₁.σ (A, B) i₁ j₁ :=
    congrFun (congrFun (h₁ A B) i₁) j₁
  have h2' : star (R₂.σ (sl2c_conj A, sl2c_conj B) i₂ j₂) = R₂.σ (A, B) i₂ j₂ :=
    congrFun (congrFun (h₂ A B) i₂) j₂
  rw [star_mul', h1', h2']

lemma multiSpinorRep_hasRealConj (m : ℕ) {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj) :
    (multiSpinorRep m R).HasRealConj := by
  intro A B
  ext α β
  change (starRingEnd ℂ) (∏ k : Fin m, R.σ (sl2c_conj A, sl2c_conj B) (α k) (β k)) =
    ∏ k : Fin m, R.σ (A, B) (α k) (β k)
  rw [map_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  exact congrFun (congrFun (hR A B) (α k)) (β k)

lemma spinorTensorRep_hasRealConj (m₁ m₂ : ℕ) :
    (spinorTensorRep m₁ m₂).HasRealConj :=
  tensorProdRep_hasRealConj
    (multiSpinorRep_hasRealConj m₁ leftWeylRep_hasRealConj)
    (multiSpinorRep_hasRealConj m₂ rightWeylRep_hasRealConj)

def trivialStarStructure : StarStructure trivialRep where
  C := 1
  involutive := by ext i j; simp
  intertwine A B := by ext i j; simp [trivialRep]

def stdStarStructure : StarStructure stdRep where
  C := 1
  involutive := by
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ).map star = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1, mul_one]
  intertwine A B := by
    have h_conj : (stdRep.σ (sl2c_conj B, sl2c_conj A)).map star = stdRep.σ (A, B) := by
      change Matrix.map (spinorPhi (sl2c_conj B, sl2c_conj A)).val.val star =
        (spinorPhi (A, B)).val.val
      rw [← spinorPhi_conj A B]
      ext i j
      simp [Matrix.map_apply]
    rw [one_mul, h_conj, mul_one]

def directSumStarStructure {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    (S₁ : StarStructure R₁) (S₂ : StarStructure R₂) :
    StarStructure (directSumRep R₁ R₂) where
  C := Matrix.fromBlocks S₁.C 0 0 S₂.C
  involutive := by
    have h_star : (Matrix.fromBlocks S₁.C (0 : Matrix ι₁ ι₂ ℂ) 0 S₂.C).map star =
        Matrix.fromBlocks (S₁.C.map star) 0 0 (S₂.C.map star) := by
      ext (i₁ | i₂) (j₁ | j₂) <;> simp [Matrix.fromBlocks]
    rw [h_star, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      S₁.involutive, S₂.involutive, Matrix.fromBlocks_one]
  intertwine A B := by
    change Matrix.fromBlocks S₁.C 0 0 S₂.C *
        Matrix.fromBlocks (R₁.σ (A, B)) 0 0 (R₂.σ (A, B)) =
      (Matrix.fromBlocks (R₁.σ (sl2c_conj B, sl2c_conj A)) 0 0
        (R₂.σ (sl2c_conj B, sl2c_conj A))).map star *
        Matrix.fromBlocks S₁.C 0 0 S₂.C
    have h_star : (Matrix.fromBlocks (R₁.σ (sl2c_conj B, sl2c_conj A)) (0 : Matrix ι₁ ι₂ ℂ) 0
        (R₂.σ (sl2c_conj B, sl2c_conj A))).map star =
        Matrix.fromBlocks ((R₁.σ (sl2c_conj B, sl2c_conj A)).map star) 0 0
          ((R₂.σ (sl2c_conj B, sl2c_conj A)).map star) := by
      ext (i₁ | i₂) (j₁ | j₂) <;> simp [Matrix.fromBlocks]
    rw [h_star, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      S₁.intertwine A B, S₂.intertwine A B]

def tensorProdStarStructure {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    (S₁ : StarStructure R₁) (S₂ : StarStructure R₂) :
    StarStructure (tensorProdRep R₁ R₂) where
  C i j := S₁.C i.1 j.1 * S₂.C i.2 j.2
  involutive := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (∑ x : ι₁ × ι₂, (S₁.C i₁ x.1 * S₂.C i₂ x.2) *
        star (S₁.C x.1 j₁ * S₂.C x.2 j₂)) =
      (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) (i₁, i₂) (j₁, j₂)
    simp only [Fintype.sum_prod_type, star_mul']
    have h_Prod :
        (∑ x : ι₁, ∑ x_1 : ι₂,
          S₁.C i₁ x * S₂.C i₂ x_1 * (star (S₁.C x j₁) * star (S₂.C x_1 j₂))) =
        (∑ x : ι₁, S₁.C i₁ x * star (S₁.C x j₁)) *
          (∑ x_1 : ι₂, S₂.C i₂ x_1 * star (S₂.C x_1 j₂)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
      ring
    rw [h_Prod]
    have h1 := congrFun (congrFun S₁.involutive i₁) j₁
    have h2 := congrFun (congrFun S₂.involutive i₂) j₂
    simp only [Matrix.mul_apply, Matrix.map_apply] at h1 h2
    rw [h1, h2]
    by_cases h1' : i₁ = j₁ <;> by_cases h2' : i₂ = j₂ <;>
      simp [h1', h2', Matrix.one_apply, Prod.ext_iff]
  intertwine A B := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (∑ x : ι₁ × ι₂, (S₁.C i₁ x.1 * S₂.C i₂ x.2) *
        (tensorProdRep R₁ R₂).σ (A, B) x (j₁, j₂)) =
      ∑ x : ι₁ × ι₂, star ((tensorProdRep R₁ R₂).σ (sl2c_conj B, sl2c_conj A) (i₁, i₂) x) *
        (S₁.C x.1 j₁ * S₂.C x.2 j₂)
    simp only [Fintype.sum_prod_type]
    have h_lhs :
        (∑ x : ι₁, ∑ y : ι₂, S₁.C i₁ x * S₂.C i₂ y *
          ((tensorProdRep R₁ R₂).σ (A, B) (x, y) (j₁, j₂))) =
        (∑ x : ι₁, S₁.C i₁ x * R₁.σ (A, B) x j₁) *
          (∑ y : ι₂, S₂.C i₂ y * R₂.σ (A, B) y j₂) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      change S₁.C i₁ x * S₂.C i₂ y * (R₁.σ (A, B) x j₁ * R₂.σ (A, B) y j₂) = _
      ring
    have h_rhs :
        (∑ x : ι₁, ∑ y : ι₂,
          star ((tensorProdRep R₁ R₂).σ (sl2c_conj B, sl2c_conj A) (i₁, i₂) (x, y)) *
            (S₁.C x j₁ * S₂.C y j₂)) =
        (∑ x : ι₁, star (R₁.σ (sl2c_conj B, sl2c_conj A) i₁ x) * S₁.C x j₁) *
          (∑ y : ι₂, star (R₂.σ (sl2c_conj B, sl2c_conj A) i₂ y) * S₂.C y j₂) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      change star (R₁.σ (sl2c_conj B, sl2c_conj A) i₁ x *
        R₂.σ (sl2c_conj B, sl2c_conj A) i₂ y) * (S₁.C x j₁ * S₂.C y j₂) = _
      rw [star_mul']
      ring
    rw [h_lhs, h_rhs]
    have h1 := congrFun (congrFun (S₁.intertwine A B) i₁) j₁
    have h2 := congrFun (congrFun (S₂.intertwine A B) i₂) j₂
    simp only [Matrix.mul_apply, Matrix.map_apply] at h1 h2
    rw [h1, h2]

def chiralDoubleStarStructure (R : HolomorphicLorentzRep ι) (hR : R.HasRealConj) :
    StarStructure (directSumRep R (chiralSwapRep R)) where
  C := Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
    (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
  involutive := by
    have h_star : (Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
        (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).map star =
        Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
          (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) := by
      ext (i₁ | i₂) (j₁ | j₂)
      · simp
      · by_cases hij : i₁ = j₂ <;> simp [hij]
      · by_cases hij : i₂ = j₁ <;> simp [hij]
      · simp
    rw [h_star, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  intertwine A B := by
    change Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
        (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) *
        Matrix.fromBlocks (R.σ (A, B)) 0 0 (R.σ (B, A)) =
      (Matrix.fromBlocks (R.σ (sl2c_conj B, sl2c_conj A)) 0 0
        (R.σ (sl2c_conj A, sl2c_conj B))).map star *
        Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
          (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
    have h_star : (Matrix.fromBlocks (R.σ (sl2c_conj B, sl2c_conj A)) (0 : Matrix ι ι ℂ) 0
        (R.σ (sl2c_conj A, sl2c_conj B))).map star =
        Matrix.fromBlocks (R.σ (B, A)) 0 0 (R.σ (A, B)) := by
      ext (i₁ | i₂) (j₁ | j₂)
      · exact congrFun (congrFun (hR B A) i₁) j₁
      · simp
      · simp
      · exact congrFun (congrFun (hR A B) i₂) j₂
    rw [h_star, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

def diracStarStructure : StarStructure diracRep :=
  chiralDoubleStarStructure leftWeylRep leftWeylRep_hasRealConj

def spinorTensorBispinorStarStructure (m₁ m₂ : ℕ) :
    StarStructure (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂))) :=
  chiralDoubleStarStructure (spinorTensorRep m₁ m₂) (spinorTensorRep_hasRealConj m₁ m₂)

def spinorTensorDiagonalStarStructure (m : ℕ) : StarStructure (spinorTensorRep m m) where
  C i j := if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0
  involutive := by
    ext ⟨α₁, α₂⟩ ⟨β₁, β₂⟩
    change (∑ x : (Fin m → Fin 2) × (Fin m → Fin 2),
        (if α₂ = x.1 ∧ α₁ = x.2 then (1 : ℂ) else 0) *
          star (if x.2 = β₁ ∧ x.1 = β₂ then (1 : ℂ) else 0)) =
      (1 : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2))
        ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ) (α₁, α₂) (β₁, β₂)
    simp only [Fintype.sum_prod_type]
    have h_sum : (∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
        (if α₂ = x ∧ α₁ = y then (1 : ℂ) else 0) *
          star (if y = β₁ ∧ x = β₂ then (1 : ℂ) else 0)) =
        if α₂ = β₂ ∧ α₁ = β₁ then 1 else 0 := by
      simp [apply_ite star, star_one, star_zero, ite_and]
    rw [h_sum]
    by_cases h1 : α₁ = β₁ <;> by_cases h2 : α₂ = β₂ <;>
      simp [h1, h2, Matrix.one_apply, Prod.ext_iff]
  intertwine A B := by
    ext ⟨α₁, α₂⟩ ⟨β₁, β₂⟩
    change (∑ x : (Fin m → Fin 2) × (Fin m → Fin 2),
        (if α₂ = x.1 ∧ α₁ = x.2 then (1 : ℂ) else 0) *
          (spinorTensorRep m m).σ (A, B) x (β₁, β₂)) =
      ∑ x : (Fin m → Fin 2) × (Fin m → Fin 2),
        star ((spinorTensorRep m m).σ (sl2c_conj B, sl2c_conj A) (α₁, α₂) x) *
          (if x.2 = β₁ ∧ x.1 = β₂ then (1 : ℂ) else 0)
    simp only [Fintype.sum_prod_type]
    have h_lhs : (∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
        (if α₂ = x ∧ α₁ = y then (1 : ℂ) else 0) *
          (spinorTensorRep m m).σ (A, B) (x, y) (β₁, β₂)) =
        (spinorTensorRep m m).σ (A, B) (α₂, α₁) (β₁, β₂) := by
      simp [ite_and]
    have h_rhs : (∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
        star ((spinorTensorRep m m).σ (sl2c_conj B, sl2c_conj A) (α₁, α₂) (x, y)) *
          (if y = β₁ ∧ x = β₂ then (1 : ℂ) else 0)) =
        star ((spinorTensorRep m m).σ (sl2c_conj B, sl2c_conj A) (α₁, α₂) (β₂, β₁)) := by
      simp [ite_and]
    rw [h_lhs, h_rhs]
    change (∏ k : Fin m, A.1 (α₂ k) (β₁ k)) * (∏ k : Fin m, B.1 (α₁ k) (β₂ k)) =
      star ((∏ k : Fin m, (sl2c_conj B).1 (α₁ k) (β₂ k)) *
        (∏ k : Fin m, (sl2c_conj A).1 (α₂ k) (β₁ k)))
    rw [star_mul']
    have hB : star (∏ k : Fin m, (sl2c_conj B).1 (α₁ k) (β₂ k)) =
        ∏ k : Fin m, B.1 (α₁ k) (β₂ k) :=
      congrFun (congrFun (multiSpinorRep_hasRealConj m leftWeylRep_hasRealConj B A) α₁) β₂
    have hA : star (∏ k : Fin m, (sl2c_conj A).1 (α₂ k) (β₁ k)) =
        ∏ k : Fin m, A.1 (α₂ k) (β₁ k) :=
      congrFun (congrFun (multiSpinorRep_hasRealConj m rightWeylRep_hasRealConj B A) α₂) β₁
    rw [hB, hA, mul_comm]

abbrev ScalarOSReconstructedWightman (η : ℂ) (𝒮 : SchwingerFamily Unit) :=
  OSReconstructedWightman trivialRep trivialStarStructure η 𝒮

abbrev VectorOSReconstructedWightman (η : ℂ) (𝒮 : SchwingerFamily (Fin 4)) :=
  OSReconstructedWightman stdRep stdStarStructure η 𝒮

abbrev DiracOSReconstructedWightman (η : ℂ) (𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)) :=
  OSReconstructedWightman diracRep diracStarStructure η 𝒮

abbrev SpinorTensorBispinorOSReconstructedWightman (m₁ m₂ : ℕ) (η : ℂ)
    (𝒮 : SchwingerFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))) :=
  OSReconstructedWightman
    (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
    (spinorTensorBispinorStarStructure m₁ m₂) η 𝒮

theorem isEmpty_starStructure_rightWeylRep : IsEmpty (StarStructure rightWeylRep) := by
  refine ⟨fun S => ?_⟩
  have h := S.intertwine 1 (-1)
  have hL : rightWeylRep.σ (1, -1) = -1 := by
    change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = -1
    simp [Matrix.SpecialLinearGroup.coe_neg]
  have hR : (rightWeylRep.σ (sl2c_conj (-1), sl2c_conj 1)).map star = 1 := by
    rw [sl2c_conj_one]
    change ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ).map star = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hL, hR, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul] at h
  have h2 : (2 : ℂ) • S.C = 0 := by
    ext i j
    have hij := congr_fun (congr_fun h i) j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply] at hij ⊢
    linear_combination -hij
  have hC0 : S.C = 0 := by
    ext i j
    have hij := congr_fun (congr_fun h2 i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
    exact (mul_eq_zero.mp hij).resolve_left two_ne_zero
  have hinv := S.involutive
  rw [hC0, Matrix.zero_mul] at hinv
  have h01 := congr_fun (congr_fun hinv 0) 0
  simp at h01

lemma rightWeylRep_sigma_neg_one_one :
    rightWeylRep.σ (-1, 1) = (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • 1
  simp

lemma rightWeylRep_H_two_timeAxis_antisymm {W : WightmanFamily (Fin 2)}
    (E : TubeExtension W) (h_ccov : ComplexCovariant rightWeylRep E)
    {t : ℝ} (ht : 0 < t) :
    E.H 2 ![0, 0] ![0, timeAxisVecC (Complex.I * (t : ℂ))] = 0 ∧
    E.H 2 ![1, 1] ![0, timeAxisVecC (Complex.I * (t : ℂ))] = 0 ∧
    E.H 2 ![0, 1] ![0, timeAxisVecC (Complex.I * (t : ℂ))] =
      - E.H 2 ![1, 0] ![0, timeAxisVecC (Complex.I * (t : ℂ))] := by
  let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
  have hneg3 : (-sl2c_iSigma3 : SL2C).1 = -sl2c_iSigma3.1 := rfl
  have hd3 : rightWeylRep.σ (sl2c_iSigma3, -sl2c_iSigma3) =
      Matrix.diagonal ![-Complex.I, Complex.I] := by
    ext i j
    have h_val : rightWeylRep.σ (sl2c_iSigma3, -sl2c_iSigma3) i j = (-sl2c_iSigma3 : SL2C).1 i j :=
      rfl
    rw [h_val, hneg3]
    fin_cases i <;> fin_cases j <;> simp [sl2c_iSigma3]
  have h00 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma3 (-sl2c_iSigma3) sl2c_iSigma3_mul_neg_transpose
    ![-Complex.I, Complex.I] hd3 ht ![0, 0]
  have h11 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma3 (-sl2c_iSigma3) sl2c_iSigma3_mul_neg_transpose
    ![-Complex.I, Complex.I] hd3 ht ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul_neg, Complex.I_mul_I] at h00 h11
  have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
  have h_fix1 : spinorPhi (sl2c_iSigma1, -sl2c_iSigma1) • z_t = z_t := by
    dsimp [z_t]
    rw [spinorPhi_smul_origin_pair,
      spinor_action_timeAxisVecC_of_mul_transpose_eq_one _ _ sl2c_iSigma1_mul_neg_transpose]
  have h01 := h_ccov 2 sl2c_iSigma1 (-sl2c_iSigma1) z_t hz_t (by rwa [h_fix1]) ![0, 1]
  rw [h_fix1] at h01
  refine ⟨by linear_combination (1 / 2 : ℂ) * h00, by linear_combination (1 / 2 : ℂ) * h11, ?_⟩
  let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun β => (β 0, β 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun β => by ext i; fin_cases i <;> rfl }
  rw [← e2.sum_comp, Fintype.sum_prod_type] at h01
  simp_rw [Fin.sum_univ_two] at h01
  simp only [e2, Equiv.coe_fn_mk, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have hneg1 : (-sl2c_iSigma1 : SL2C).1 = -sl2c_iSigma1.1 := rfl
  have h_s00 : rightWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 0 0 = 0 := by
    change (-sl2c_iSigma1 : SL2C).1 0 0 = 0
    rw [hneg1]; simp [sl2c_iSigma1]
  have h_s11 : rightWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 1 1 = 0 := by
    change (-sl2c_iSigma1 : SL2C).1 1 1 = 0
    rw [hneg1]; simp [sl2c_iSigma1]
  have h_s01 : rightWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 0 1 = -Complex.I := by
    change (-sl2c_iSigma1 : SL2C).1 0 1 = -Complex.I
    rw [hneg1]; simp [sl2c_iSigma1]
  have h_s10 : rightWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 1 0 = -Complex.I := by
    change (-sl2c_iSigma1 : SL2C).1 1 0 = -Complex.I
    rw [hneg1]; simp [sl2c_iSigma1]
  rw [h_s00, h_s11, h_s01, h_s10] at h01
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_mul_neg,
    Complex.I_mul_I, neg_one_mul] at h01
  exact h01

theorem rightWeylRep_H_two_origin_antisymm {W : WightmanFamily (Fin 2)}
    (E : TubeExtension W) (h_cov : TubeCovariant rightWeylRep E)
    (α : Fin 2 → Fin 2) (w : Fin 4 → ℂ) (hw : ![0, w] ∈ forward_tube_n 2) :
    E.H 2 α ![0, w] = (-1 : ℂ) * E.H 2 (α ∘ Fin.rev) ![0, w] := by
  have h_ccov := complex_covariance_of_real rightWeylRep W E h_cov
  refine H_two_origin_exchange_of_imagCone E (-1) (fun y hy β => ?_) α w hw
  obtain ⟨t, ht, B, hB⟩ := exists_sl2c_right_orbit_imagCone hy
  let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
  have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
  have hz_y : ![0, fun k => Complex.I * (y k : ℂ)] ∈ forward_tube_n 2 :=
    imagConeVec_mem_forward_tube_two hy
  obtain ⟨h00, h11, h01⟩ := rightWeylRep_H_two_timeAxis_antisymm E h_ccov ht
  have h_lhs := h_ccov 2 1 B z_t hz_t (by rwa [hB]) β
  have h_rhs := h_ccov 2 1 B z_t hz_t (by rwa [hB]) (β ∘ Fin.rev)
  rw [hB] at h_lhs h_rhs
  have h_eval : ∀ γ : Fin 2 → Fin 2,
      (∑ δ : Fin 2 → Fin 2, (∏ i : Fin 2, rightWeylRep.σ (1, B) (γ i) (δ i)) * E.H 2 δ z_t) =
        (B.1 (γ 0) 1 * B.1 (γ 1) 0 - B.1 (γ 0) 0 * B.1 (γ 1) 1) * E.H 2 ![1, 0] z_t := by
    intro γ
    let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun δ => (δ 0, δ 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun δ => by ext i; fin_cases i <;> rfl }
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    dsimp only [e2, Equiv.coe_fn_mk, z_t]
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h00, h11, h01]
    have hR : ∀ p q : Fin 2, rightWeylRep.σ (1, B) p q = B.1 p q := fun _ _ => rfl
    simp only [hR]
    ring
  rw [h_lhs, h_rhs, h_eval β, h_eval (β ∘ Fin.rev)]
  have hrev0 : (β ∘ Fin.rev) 0 = β 1 := rfl
  have hrev1 : (β ∘ Fin.rev) 1 = β 0 := rfl
  rw [hrev0, hrev1]
  ring

theorem dirac_os_schwinger_eq_zero_of_odd {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮)
    (n : ℕ) (hn : Odd n) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → Fin 2 ⊕ Fin 2) :
    𝒮 n α x = 0 :=
  P.schwinger_eq_zero_of_odd_fermion diracRep_spinParity n hn x hx α

theorem spinorTensorRep_schwinger_spin_parity_selection (m₁ m₂ : ℕ)
    (W : WightmanFamily ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
    (E : TubeExtension W) (hcov : TubeCovariant (spinorTensorRep m₁ m₂) E)
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
    schwingerFromTube E n α x = ((-1 : ℂ) ^ (m₁ + m₂)) ^ n * schwingerFromTube E n α x :=
  schwingerFromTube_spin_parity_selection (spinorTensorRep m₁ m₂) W E hcov
    (spinorTensorRep_spinParity m₁ m₂) n x hx α

theorem spinorTensorRep_schwinger_eq_zero_of_odd (m₁ m₂ : ℕ) (hm : Odd (m₁ + m₂))
    (W : WightmanFamily ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
    (E : TubeExtension W) (hcov : TubeCovariant (spinorTensorRep m₁ m₂) E)
    (n : ℕ) (hn : Odd n) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
    schwingerFromTube E n α x = 0 := by
  have hε : (spinorTensorRep m₁ m₂).HasSpinParity (-1) := by
    have h := spinorTensorRep_spinParity m₁ m₂
    rwa [Odd.neg_one_pow hm] at h
  exact schwingerFromTube_eq_zero_of_odd_fermion (spinorTensorRep m₁ m₂) W E hcov
    hε n hn x hx α

omit [Fintype ι] [DecidableEq ι] in
lemma neg_rev_two_eq_add_neg_sum (z : Fin 2 → Fin 4 → ℂ) :
    -(z ∘ Fin.rev) = fun i => z i + (-(z 0 + z 1)) := by
  ext i μ
  fin_cases i <;>
  · change -(z (Fin.rev _) μ) = z _ μ + -(z 0 μ + z 1 μ)
    dsimp [Fin.rev]
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma euclid_neg_rev_two_eq_add_neg_sum (x : Fin 2 → Fin 4 → ℝ) :
    -(x ∘ Fin.rev) = fun i => x i + (-(x 0 + x 1)) := by
  ext i μ
  fin_cases i <;>
  · change -(x (Fin.rev _) μ) = x _ μ + -(x 0 μ + x 1 μ)
    dsimp [Fin.rev]
    ring

omit [Fintype ι] [DecidableEq ι] in
def complexNegRevCLM (n : ℕ) : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => -(z ∘ Fin.rev)
      map_add' := fun z₁ z₂ => by ext i μ; simp [add_comm]
      map_smul' := fun c z => by ext i μ; simp }

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma complexNegRevCLM_apply (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    complexNegRevCLM n z = -(z ∘ Fin.rev) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma analyticOn_forward_tube_neg_rev (n : ℕ) {f : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n)) :
    AnalyticOn ℂ (fun z => f (-(z ∘ Fin.rev))) (forward_tube_n n) :=
  hf.comp ((complexNegRevCLM n).analyticOn (forward_tube_n n))
    (fun z hz => neg_rev_mem_forward_tube_n n z hz)

omit [Fintype ι] [DecidableEq ι] in
theorem tubeTranslationInvariant_neg_rev_two {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 α (-(z ∘ Fin.rev)) = E.H 2 α z := by
  rw [neg_rev_two_eq_add_neg_sum z]
  exact htrans 2 α z (-(z 0 + z 1)) hz

omit [Fintype ι] [DecidableEq ι] in
theorem osTranslationInvariant_neg_rev_two {𝒮 : SchwingerFamily ι}
    (htrans : OSTranslationInvariant 𝒮)
    (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN 2) :
    𝒮 2 α (-(x ∘ Fin.rev)) = 𝒮 2 α x := by
  rw [euclid_neg_rev_two_eq_add_neg_sum x]
  exact htrans 2 α x hx (-(x 0 + x 1))

omit [Fintype ι] [DecidableEq ι] in
theorem tube_neg_rev_two_eq_of_osTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : OSTranslationInvariant (schwingerFromTube E))
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 α (-(z ∘ Fin.rev)) = E.H 2 α z := by
  refine analyticOn_forward_tube_eq_of_wickEmbedN_eq 2
    (analyticOn_forward_tube_neg_rev 2 (E.analytic 2 α))
    (E.analytic 2 α) (fun x hx => ?_) hz
  change E.H 2 α (-(wickEmbedN 2 x ∘ Fin.rev)) = schwingerFromTube E 2 α x
  rw [← wickEmbedN_comp_rev, ← wickEmbedN_neg]
  exact osTranslationInvariant_neg_rev_two htrans α x hx

theorem scalar_spin_statistics_unconditional (W : WightmanFamily Unit)
    (E : TubeExtension W) {η : ℂ}
    (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E)
    (h_nondeg : ∃ (α : Fin 2 → Unit) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = 1 := by
  rcases h_nondeg with ⟨α, f, hf⟩
  rcases exists_posOrderedEuclidN_ne_zero_of_wightman_ne_zero E 2 α hf with ⟨x, hx, hne⟩
  have hz : wickEmbedN 2 x ∈ forward_tube_n 2 :=
    wickEmbedN_mem_forward_tube_n 2 (posOrderedEuclidN_subset_orderedEuclidN 2 hx)
  have h1 := tubeTranslationInvariant_neg_rev_two E htrans α (wickEmbedN 2 x) hz
  have h2 := hloc 2 α (wickEmbedN 2 x) hz
  rw [two_mul_two_sub_one_div_two, pow_one, Subsingleton.elim (α ∘ Fin.rev) α] at h2
  have h_eq : η * schwingerFromTube E 2 α x = 1 * schwingerFromTube E 2 α x := by
    rw [one_mul]
    exact h2.symm.trans h1
  exact mul_right_cancel₀ hne h_eq

omit [Fintype ι] [DecidableEq ι] in
theorem tube_twoPoint_diag_eq_eta_mul {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E)
    (c : ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 (fun _ => c) z = η * E.H 2 (fun _ => c) z := by
  have h1 := tubeTranslationInvariant_neg_rev_two E htrans (fun _ => c) z hz
  have h2 := tubeWeakLocality_two hloc (fun _ => c) z hz
  exact h1.symm.trans h2

omit [Fintype ι] [DecidableEq ι] in
theorem fermion_tube_twoPoint_diag_eq_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality (-1) E)
    (c : ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 (fun _ => c) z = 0 := by
  have h := tube_twoPoint_diag_eq_eta_mul E htrans hloc c z hz
  linear_combination (1 / 2 : ℂ) * h

omit [Fintype ι] [DecidableEq ι] in
theorem fermion_schwinger_twoPoint_diag_eq_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality (-1) E)
    (c : ι) (x : Fin 2 → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN 2) :
    schwingerFromTube E 2 (fun _ => c) x = 0 :=
  fermion_tube_twoPoint_diag_eq_zero E htrans hloc c
    (wickEmbedN 2 x) (wickEmbedN_mem_forward_tube_n 2 hx)

omit [Fintype ι] [DecidableEq ι] in
theorem fermion_wightman_twoPoint_diag_eq_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality (-1) E)
    (c : ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    W 2 (fun _ => c) f = 0 :=
  wightman_eq_zero_of_tube_eq_zero E 2 (fun _ => c)
    (fermion_tube_twoPoint_diag_eq_zero E htrans hloc c) f

def StarStructure.IsReal {R : HolomorphicLorentzRep ι} (S : StarStructure R) : Prop :=
  S.C.map star = S.C

lemma StarStructure.IsReal.mul_self_eq_one {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (hS : S.IsReal) :
    S.C * S.C = 1 := by
  have h := S.involutive
  rwa [hS] at h

lemma trivialStarStructure_isReal : trivialStarStructure.IsReal := by
  ext i j
  simp [trivialStarStructure]

lemma stdStarStructure_isReal : stdStarStructure.IsReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdStarStructure]

lemma directSumStarStructure_isReal {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    {S₁ : StarStructure R₁} {S₂ : StarStructure R₂}
    (h₁ : S₁.IsReal) (h₂ : S₂.IsReal) :
    (directSumStarStructure S₁ S₂).IsReal := by
  change (Matrix.fromBlocks S₁.C (0 : Matrix ι₁ ι₂ ℂ) 0 S₂.C).map star =
    Matrix.fromBlocks S₁.C 0 0 S₂.C
  ext (i₁ | i₂) (j₁ | j₂)
  · exact congrFun (congrFun h₁ i₁) j₁
  · simp
  · simp
  · exact congrFun (congrFun h₂ i₂) j₂

lemma tensorProdStarStructure_isReal {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    {S₁ : StarStructure R₁} {S₂ : StarStructure R₂}
    (h₁ : S₁.IsReal) (h₂ : S₂.IsReal) :
    (tensorProdStarStructure S₁ S₂).IsReal := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change star (S₁.C i₁ j₁ * S₂.C i₂ j₂) = S₁.C i₁ j₁ * S₂.C i₂ j₂
  have h1' : star (S₁.C i₁ j₁) = S₁.C i₁ j₁ := congrFun (congrFun h₁ i₁) j₁
  have h2' : star (S₂.C i₂ j₂) = S₂.C i₂ j₂ := congrFun (congrFun h₂ i₂) j₂
  rw [star_mul', h1', h2']

lemma chiralDoubleStarStructure_isReal (R : HolomorphicLorentzRep ι) (hR : R.HasRealConj) :
    (chiralDoubleStarStructure R hR).IsReal := by
  change (Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
    (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).map star =
    Matrix.fromBlocks (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
      (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
  ext (i₁ | i₂) (j₁ | j₂)
  · simp
  · by_cases hij : i₁ = j₂ <;> simp [hij]
  · by_cases hij : i₂ = j₁ <;> simp [hij]
  · simp

lemma diracStarStructure_isReal : diracStarStructure.IsReal :=
  chiralDoubleStarStructure_isReal leftWeylRep leftWeylRep_hasRealConj

lemma spinorTensorBispinorStarStructure_isReal (m₁ m₂ : ℕ) :
    (spinorTensorBispinorStarStructure m₁ m₂).IsReal :=
  chiralDoubleStarStructure_isReal (spinorTensorRep m₁ m₂) (spinorTensorRep_hasRealConj m₁ m₂)

lemma spinorTensorDiagonalStarStructure_isReal (m : ℕ) :
    (spinorTensorDiagonalStarStructure m).IsReal := by
  ext ⟨α₁, α₂⟩ ⟨β₁, β₂⟩
  change star (if α₂ = β₁ ∧ α₁ = β₂ then (1 : ℂ) else 0) =
    if α₂ = β₁ ∧ α₁ = β₂ then (1 : ℂ) else 0
  simp [apply_ite star]

def pctMatrix {R : HolomorphicLorentzRep ι} (S : StarStructure R) : Matrix ι ι ℂ :=
  S.C * R.σ (-1, 1)

lemma sigma_tp_map_star_of_hasRealConj {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj) :
    (R.σ (1, -1)).map star = R.σ (1, -1) := by
  have h1 : sl2c_conj (1 : SL2C) = 1 := sl2c_conj_one
  have h2 : sl2c_conj (-1 : SL2C) = -1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
  have h := hR 1 (-1)
  rwa [h1, h2] at h

theorem starStructure_mul_sigma_pt_of_hasRealConj {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (hR : R.HasRealConj) :
    S.C * R.σ (-1, 1) = R.σ (1, -1) * S.C := by
  rw [starStructure_intertwine_pt S, sigma_tp_map_star_of_hasRealConj hR]

theorem pctMatrix_sq_eq_sigma_neg_one {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (hR : R.HasRealConj) (hS : S.IsReal) :
    pctMatrix S * pctMatrix S = R.σ (-1, -1) := by
  dsimp [pctMatrix]
  calc
    (S.C * R.σ (-1, 1)) * (S.C * R.σ (-1, 1))
      = (R.σ (1, -1) * S.C) * (S.C * R.σ (-1, 1)) := by
          rw [starStructure_mul_sigma_pt_of_hasRealConj S hR]
    _ = R.σ (1, -1) * (S.C * S.C) * R.σ (-1, 1) := by
          simp only [Matrix.mul_assoc]
    _ = R.σ (1, -1) * R.σ (-1, 1) := by
          rw [hS.mul_self_eq_one, Matrix.mul_one]
    _ = R.σ (-1, -1) := sigma_tp_mul_sigma_pt R

theorem pctMatrix_sq_eq_spinParity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (hR : R.HasRealConj) (hS : S.IsReal)
    {ε : ℂ} (hε : R.HasSpinParity ε) :
    pctMatrix S * pctMatrix S = ε • (1 : Matrix ι ι ℂ) := by
  rw [pctMatrix_sq_eq_sigma_neg_one S hR hS, hε.1]

theorem dirac_pctMatrix_sq :
    pctMatrix diracStarStructure * pctMatrix diracStarStructure =
      (-1 : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  refine pctMatrix_sq_eq_spinParity diracStarStructure ?_ diracStarStructure_isReal
    diracRep_spinParity
  intro A B
  ext (i₁ | i₂) (j₁ | j₂)
  · exact congrFun (congrFun (leftWeylRep_hasRealConj A B) i₁) j₁
  · simp [diracRep, directSumRep]
  · simp [diracRep, directSumRep]
  · exact congrFun (congrFun (rightWeylRep_hasRealConj A B) i₂) j₂

theorem spinorTensorBispinor_pctMatrix_sq (m₁ m₂ : ℕ) :
    pctMatrix (spinorTensorBispinorStarStructure m₁ m₂) *
      pctMatrix (spinorTensorBispinorStarStructure m₁ m₂) =
      ((-1 : ℂ) ^ (m₁ + m₂)) •
        (1 : Matrix (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
          ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
          (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
          ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2))) ℂ) := by
  refine pctMatrix_sq_eq_spinParity (spinorTensorBispinorStarStructure m₁ m₂) ?_
    (spinorTensorBispinorStarStructure_isReal m₁ m₂)
    (directSumRep_spinParity (spinorTensorRep_spinParity m₁ m₂)
      (chiralSwapRep_spinParity (spinorTensorRep_spinParity m₁ m₂)))
  intro A B
  ext (i₁ | i₂) (j₁ | j₂)
  · exact congrFun (congrFun (spinorTensorRep_hasRealConj m₁ m₂ A B) i₁) j₁
  · simp [directSumRep]
  · simp [directSumRep]
  · exact congrFun (congrFun
      (chiralSwapRep_hasRealConj (spinorTensorRep_hasRealConj m₁ m₂) A B) i₂) j₂

lemma origin_sub_mem_forward_tube_two {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ![0, z 1 - z 0] ∈ forward_tube_n 2 := by
  intro i hi
  fin_cases i
  · have hw_cone : (fun k => -((z (0 : Fin 2) - z (1 : Fin 2)) k).im) ∈ forward_light_cone :=
      hz (0 : Fin 2) (by decide)
    have h_eq : (fun k => -((![0, z 1 - z 0] (0 : Fin 2) - ![0, z 1 - z 0] (1 : Fin 2)) k).im) =
        fun k => -((z (0 : Fin 2) - z (1 : Fin 2)) k).im := by
      ext k
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.zero_apply,
        zero_sub, Complex.neg_im, Complex.sub_im]
      ring
    change (fun k => -((![0, z 1 - z 0] (0 : Fin 2) - ![0, z 1 - z 0] (1 : Fin 2)) k).im) ∈
      forward_light_cone
    rwa [h_eq]
  · simp at hi

omit [Fintype ι] [DecidableEq ι] in
lemma tubeTranslationInvariant_eq_origin_sub_two {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 α z = E.H 2 α ![0, z 1 - z 0] := by
  have h_shift := htrans 2 α z (-z 0) hz
  have h_arg : (fun i : Fin 2 => z i + (-z 0)) = ![0, z 1 - z 0] := by
    ext i k
    fin_cases i <;> simp [sub_eq_add_neg]
  rw [h_arg] at h_shift
  exact h_shift.symm

theorem spin_statistics_of_scalar_pt_and_origin_exchange
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    {η ε δ : ℂ} (hδ : R.σ (-1, 1) = δ • (1 : Matrix ι ι ℂ)) (hδ_sq : δ ^ 2 = 1)
    (htrans : TubeTranslationInvariant E) (hcov : TubeCovariant R E) (hloc : WeakLocality η W)
    (h_orig : ∀ (α : Fin 2 → ι) (w : Fin 4 → ℂ),
      ![0, w] ∈ forward_tube_n 2 → E.H 2 α ![0, w] = ε * E.H 2 (α ∘ Fin.rev) ![0, w])
    (h_nondeg : ∃ (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, f, hf⟩
  rcases exists_posOrderedEuclidN_ne_zero_of_wightman_ne_zero E 2 α hf with ⟨x, hx, hne⟩
  let z : Fin 2 → Fin 4 → ℂ := wickEmbedN 2 x
  have hz : z ∈ forward_tube_n 2 :=
    wickEmbedN_mem_forward_tube_n 2 (posOrderedEuclidN_subset_orderedEuclidN 2 hx)
  have hrev : (α ∘ Fin.rev) ∘ Fin.rev = α := by ext i; simp [Fin.rev_rev]
  have hpct := tubePCT_two_of_scalar_pt R E hδ hδ_sq
    (tubePCT_of_weakLocality R W E hcov hloc) (α ∘ Fin.rev) z hz
  rw [hrev] at hpct
  have htr := tubeTranslationInvariant_neg_rev_two E htrans (α ∘ Fin.rev) z hz
  have horig := h_orig (α ∘ Fin.rev) (z 1 - z 0) (origin_sub_mem_forward_tube_two hz)
  rw [hrev, ← tubeTranslationInvariant_eq_origin_sub_two E htrans (α ∘ Fin.rev) z hz,
      ← tubeTranslationInvariant_eq_origin_sub_two E htrans α z hz] at horig
  exact mul_right_cancel₀ hne (hpct.symm.trans (htr.trans horig))

theorem vector_spin_statistics_unconditional (W : WightmanFamily (Fin 4))
    (E : TubeExtension W) {η : ℂ}
    (htrans : TubeTranslationInvariant E)
    (hcov : TubeCovariant stdRep E)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 4) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = 1 :=
  spin_statistics_of_scalar_pt_and_origin_exchange stdRep W E stdRep_sigma_neg_one_one
    (by norm_num) htrans hcov hloc
    (fun α w hw => by rw [one_mul]; exact stdRep_H_two_origin_symm E hcov α w hw) h_nondeg

theorem leftWeyl_spin_statistics_unconditional (W : WightmanFamily (Fin 2))
    (E : TubeExtension W) {η : ℂ}
    (htrans : TubeTranslationInvariant E)
    (hcov : TubeCovariant leftWeylRep E)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = -1 :=
  spin_statistics_of_scalar_pt_and_origin_exchange leftWeylRep W E leftWeylRep_sigma_neg_one_one
    (by norm_num) htrans hcov hloc (leftWeylRep_H_two_origin_antisymm E hcov) h_nondeg

theorem rightWeyl_spin_statistics_unconditional (W : WightmanFamily (Fin 2))
    (E : TubeExtension W) {η : ℂ}
    (htrans : TubeTranslationInvariant E)
    (hcov : TubeCovariant rightWeylRep E)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = -1 :=
  spin_statistics_of_scalar_pt_and_origin_exchange rightWeylRep W E rightWeylRep_sigma_neg_one_one
    (by norm_num) htrans hcov hloc (rightWeylRep_H_two_origin_antisymm E hcov) h_nondeg

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem schwingerFromTube_translation_invariant_of_os
    (P : OSReconstructedWightman R S η 𝒮) :
    OSTranslationInvariant (schwingerFromTube P.E) := by
  intro n α x hx a
  have hxa : (fun i => x i + a) ∈ orderedEuclidN n := by
    intro i hi
    change x i 0 + a 0 < x ⟨i.val + 1, hi⟩ 0 + a 0
    linarith [hx i hi]
  rw [← P.schwinger_eq n α (fun i => x i + a) hxa,
      ← P.schwinger_eq n α x hx]
  exact P.osAxioms.os1_translation n α x hx a

theorem tube_neg_rev_two_eq (P : OSReconstructedWightman R S η 𝒮)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    P.E.H 2 α (-(z ∘ Fin.rev)) = P.E.H 2 α z :=
  tube_neg_rev_two_eq_of_osTranslationInvariant P.E
    P.schwingerFromTube_translation_invariant_of_os α z hz

theorem fermion_twoPoint_diag_wightman_eq_zero
    (P : OSReconstructedWightman R S (-1) 𝒮)
    (hpt : R.HasDiagInvolutivePT)
    (c : ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    P.W 2 (fun _ => c) f = 0 := by
  refine wightman_eq_zero_of_tube_eq_zero P.E 2 (fun _ => c) (fun z hz => ?_) f
  have h1 := P.tube_neg_rev_two_eq (fun _ => c) z hz
  have h2 := tubePCT_two_diag_of_hasDiagInvolutivePT R hpt P.E P.tube_pct c z hz
  have h : P.E.H 2 (fun _ => c) z = (-1 : ℂ) * P.E.H 2 (fun _ => c) z := h1.symm.trans h2
  linear_combination (1 / 2 : ℂ) * h

end OSReconstructedWightman

@[simp]
lemma su2Conj_one : su2Conj 1 = 1 := by
  apply Subtype.ext
  simp [su2Conj]

lemma su2Conj_mul (U₁ U₂ : SU2) :
    su2Conj (U₁ * U₂) = su2Conj U₁ * su2Conj U₂ := by
  apply Subtype.ext
  change (((U₁ * U₂)⁻¹).val)ᵀ = (U₁⁻¹).valᵀ * (U₂⁻¹).valᵀ
  have h_inv : ((U₁ * U₂)⁻¹).val = (U₂⁻¹).val * (U₁⁻¹).val := by
    rw [_root_.mul_inv_rev]
    rfl
  rw [h_inv, Matrix.transpose_mul]

@[simp]
lemma su2Conj_inv (U : SU2) :
    su2Conj U⁻¹ = (su2Conj U)⁻¹ := by
  apply mul_left_cancel (a := su2Conj U)
  rw [← su2Conj_mul, mul_inv_cancel, mul_inv_cancel, su2Conj_one]

@[simp]
lemma su2Conj_involutive (U : SU2) :
    su2Conj (su2Conj U) = U := by
  apply Subtype.ext
  change (((su2Conj U)⁻¹).val)ᵀ = U.val
  rw [← su2Conj_inv, su2Conj_val_transpose, inv_inv]

@[simp]
lemma negOneSU2_inv : negOneSU2⁻¹ = negOneSU2 := by
  apply mul_left_cancel (a := negOneSU2)
  rw [mul_inv_cancel]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOneSU2]

@[simp]
lemma su2Conj_negOneSU2 : su2Conj negOneSU2 = negOneSU2 := by
  apply Subtype.ext
  change ((negOneSU2⁻¹).val)ᵀ = negOneSU2.val
  rw [negOneSU2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOneSU2]

lemma su2Conj_val_eq_map_star (U : SU2) :
    (su2Conj U).val = U.val.map star := by
  have h_inv : (U⁻¹).val = U.valᴴ := rfl
  change (U⁻¹).valᵀ = U.val.map star
  rw [h_inv]
  ext i j
  simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]

@[simp]
lemma su2ToSL2C_su2Conj (U : SU2) :
    su2ToSL2C (su2Conj U) = sl2c_conj (su2ToSL2C U) := by
  apply Subtype.ext
  change (su2Conj U).val = (su2ToSL2C U).val.map star
  exact su2Conj_val_eq_map_star U

@[simp]
lemma sl2c_conj_su2ToSL2C_su2Conj (U : SU2) :
    sl2c_conj (su2ToSL2C (su2Conj U)) = su2ToSL2C U := by
  rw [← su2ToSL2C_su2Conj, su2Conj_involutive]

@[simp]
lemma euclidRotN_one (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    euclidRotN n 1 1 x = x := by
  ext i μ
  dsimp [euclidRotN]
  rw [euclidRotOfSU2_one, Matrix.one_mulVec]

lemma euclidRotN_mul (n : ℕ) (U₁ U₂ V₁ V₂ : SU2) (x : Fin n → Fin 4 → ℝ) :
    euclidRotN n (U₁ * U₂) (V₁ * V₂) x =
      euclidRotN n U₁ V₁ (euclidRotN n U₂ V₂ x) := by
  ext i μ
  dsimp [euclidRotN]
  rw [euclidRotOfSU2_mul, Matrix.mulVec_mulVec]

@[simp]
lemma euclidRotN_negOne_negOne (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    euclidRotN n negOneSU2 negOneSU2 x = x := by
  ext i μ
  dsimp [euclidRotN]
  rw [euclidRotOfSU2_mulVec, euclidRotApply_negOne_negOne]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfig_mk_eq_of_val_eq {n : ℕ} {α : Fin n → ι}
    {x₁ x₂ : posOrderedEuclidN n} (h : x₁.val = x₂.val) :
    (⟨n, (α, x₁)⟩ : OSConfig ι) = ⟨n, (α, x₂)⟩ := by
  cases Subtype.ext h
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigPointRot_mk (U : SU2) (n : ℕ) (α : Fin n → ι) (x : posOrderedEuclidN n) :
    osConfigPointRot U ⟨n, (α, x)⟩ =
      ⟨n, (α, ⟨euclidRotN n U (su2Conj U) x.val,
        euclidRotN_su2Conj_mem_posOrderedEuclidN n U x.property⟩)⟩ := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigPointRot_one (A : OSConfig ι) :
    osConfigPointRot 1 A = A := by
  rcases A with ⟨n, α, x⟩
  rw [osConfigPointRot_mk]
  apply osConfig_mk_eq_of_val_eq
  change euclidRotN n 1 (su2Conj 1) x.val = x.val
  rw [su2Conj_one, euclidRotN_one]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigPointRot_mul (U₁ U₂ : SU2) (A : OSConfig ι) :
    osConfigPointRot (U₁ * U₂) A = osConfigPointRot U₁ (osConfigPointRot U₂ A) := by
  rcases A with ⟨n, α, x⟩
  rw [osConfigPointRot_mk, osConfigPointRot_mk, osConfigPointRot_mk]
  apply osConfig_mk_eq_of_val_eq
  change euclidRotN n (U₁ * U₂) (su2Conj (U₁ * U₂)) x.val =
    euclidRotN n U₁ (su2Conj U₁) (euclidRotN n U₂ (su2Conj U₂) x.val)
  rw [su2Conj_mul, euclidRotN_mul]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigPointRot_negOneSU2 (A : OSConfig ι) :
    osConfigPointRot negOneSU2 A = A := by
  rcases A with ⟨n, α, x⟩
  rw [osConfigPointRot_mk]
  apply osConfig_mk_eq_of_val_eq
  change euclidRotN n negOneSU2 (su2Conj negOneSU2) x.val = x.val
  rw [su2Conj_negOneSU2, euclidRotN_negOne_negOne]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigPointRot_vacuum (U : SU2) :
    osConfigPointRot U (osVacuumConfig ι) = osVacuumConfig ι := by
  dsimp [osVacuumConfig]
  rw [osConfigPointRot_mk]
  apply osConfig_mk_eq_of_val_eq
  ext i μ
  exact Fin.elim0 i

@[simp]
lemma osSpatialRotLM_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osSpatialRotLM D 1 = LinearMap.id := by
  unfold osSpatialRotLM
  have h_id : osConfigPointRot (ι := ι) 1 = id := funext osConfigPointRot_one
  rw [h_id, osLiftConfigMap_id]

lemma osSpatialRotLM_mul {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U₁ U₂ : SU2) :
    osSpatialRotLM D (U₁ * U₂) = (osSpatialRotLM D U₁).comp (osSpatialRotLM D U₂) := by
  unfold osSpatialRotLM
  have h_mul : osConfigPointRot (ι := ι) (U₁ * U₂) =
      osConfigPointRot U₁ ∘ osConfigPointRot U₂ := funext (osConfigPointRot_mul U₁ U₂)
  rw [h_mul, osLiftConfigMap_comp]

@[simp]
lemma osSpatialRotLM_negOneSU2 {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osSpatialRotLM D negOneSU2 = LinearMap.id := by
  unfold osSpatialRotLM
  have h_id : osConfigPointRot (ι := ι) negOneSU2 = id := funext osConfigPointRot_negOneSU2
  rw [h_id, osLiftConfigMap_id]

@[simp]
lemma osSpatialRotLM_osVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) :
    osSpatialRotLM D U (osVacuumPre D) = osVacuumPre D := by
  unfold osSpatialRotLM osVacuumPre
  rw [osLiftConfigMap_osBasisPre, osConfigPointRot_vacuum]

def osSpinorRotMatrix (R : HolomorphicLorentzRep ι) (U : SU2) : Matrix ι ι ℂ :=
  R.σ (su2ToSL2C U, su2ToSL2C (su2Conj U))

@[simp]
lemma osSpinorRotMatrix_one (R : HolomorphicLorentzRep ι) :
    osSpinorRotMatrix R 1 = 1 := by
  dsimp [osSpinorRotMatrix]
  rw [su2Conj_one, su2ToSL2C_one]
  exact R.σ.map_one

lemma osSpinorRotMatrix_mul (R : HolomorphicLorentzRep ι) (U₁ U₂ : SU2) :
    osSpinorRotMatrix R (U₁ * U₂) = osSpinorRotMatrix R U₁ * osSpinorRotMatrix R U₂ := by
  dsimp [osSpinorRotMatrix]
  rw [su2Conj_mul, su2ToSL2C_mul, su2ToSL2C_mul]
  exact R.σ.map_mul (su2ToSL2C U₁, su2ToSL2C (su2Conj U₁))
    (su2ToSL2C U₂, su2ToSL2C (su2Conj U₂))

@[simp]
lemma osSpinorRotMatrix_inv_mul_self (R : HolomorphicLorentzRep ι) (U : SU2) :
    osSpinorRotMatrix R U⁻¹ * osSpinorRotMatrix R U = 1 := by
  rw [← osSpinorRotMatrix_mul, inv_mul_cancel, osSpinorRotMatrix_one]

@[simp]
lemma osSpinorRotMatrix_mul_inv_self (R : HolomorphicLorentzRep ι) (U : SU2) :
    osSpinorRotMatrix R U * osSpinorRotMatrix R U⁻¹ = 1 := by
  rw [← osSpinorRotMatrix_mul, mul_inv_cancel, osSpinorRotMatrix_one]

lemma osSpinorRotMatrix_negOneSU2 (R : HolomorphicLorentzRep ι) {ε : ℂ}
    (hε : R.HasSpinParity ε) :
    osSpinorRotMatrix R negOneSU2 = ε • 1 := by
  dsimp [osSpinorRotMatrix]
  rw [su2Conj_negOneSU2, su2ToSL2C_negOneSU2]
  exact hε.1

@[simp]
lemma osSpinorRotMatrix_trivialRep (U : SU2) :
    osSpinorRotMatrix trivialRep U = 1 := rfl

theorem starStructure_intertwine_osSpinorRotMatrix {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (U : SU2) :
    S.C * osSpinorRotMatrix R U = (osSpinorRotMatrix R U).map star * S.C := by
  dsimp [osSpinorRotMatrix]
  have h := S.intertwine (su2ToSL2C U) (su2ToSL2C (su2Conj U))
  rwa [sl2c_conj_su2ToSL2C_su2Conj, ← su2ToSL2C_su2Conj] at h

theorem star_osSpinorRotMatrix_inv_mul_C_mul {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (U : SU2) :
    (osSpinorRotMatrix R U⁻¹).map star * S.C * osSpinorRotMatrix R U = S.C := by
  rw [Matrix.mul_assoc, starStructure_intertwine_osSpinorRotMatrix S U,
      ← Matrix.mul_assoc]
  have h_inv : (osSpinorRotMatrix R U⁻¹).map star * (osSpinorRotMatrix R U).map star = 1 := by
    ext a b
    have h1 := congrFun (congrFun (osSpinorRotMatrix_inv_mul_self R U) a) b
    have h2 := congrArg (starRingEnd ℂ) h1
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, starRingEnd_apply] at h2 ⊢
    rw [h2]
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  rw [h_inv, Matrix.one_mul]

lemma osPreHilbert_eq_finsupp_sum_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ : OSPreHilbertSpace D) :
    Ψ = Ψ.toFinsupp.sum (fun A c => c • osBasisPre D A) := by
  apply OSPreHilbertSpace.ext
  have h_map : (Ψ.toFinsupp.sum (fun A c => c • osBasisPre D A)).toFinsupp =
      Ψ.toFinsupp.sum (fun A c => c • (osBasisPre D A).toFinsupp) :=
    map_finsuppSum (OSPreHilbertSpace.equivFinsupp D).toLinearMap Ψ.toFinsupp
      (fun A c => c • osBasisPre D A)
  rw [h_map]
  have h_single : (fun (A : OSConfig ι) (c : ℂ) => c • (osBasisPre D A).toFinsupp) =
      fun A c => Finsupp.single A c := by
    ext A c B
    simp [osBasisPre]
  rw [h_single, Finsupp.sum_single]

lemma osPreHilbert_linearMap_ext {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {L₁ L₂ : OSPreHilbertSpace D →ₗ[ℂ] E}
    (h : ∀ A : OSConfig ι, L₁ (osBasisPre D A) = L₂ (osBasisPre D A)) :
    L₁ = L₂ := by
  ext Ψ
  rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [L₁.map_smul, L₂.map_smul, h A]

lemma osPreHilbert_inner_map_eq_of_osBasisPre₂ {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (L₁ L₂ : OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D)
    (h : ∀ A B : OSConfig ι,
      ⟪L₁ (osBasisPre D A), L₁ (osBasisPre D B)⟫_ℂ =
        ⟪L₂ (osBasisPre D A), L₂ (osBasisPre D B)⟫_ℂ)
    (Ψ Φ : OSPreHilbertSpace D) :
    ⟪L₁ Ψ, L₁ Φ⟫_ℂ = ⟪L₂ Ψ, L₂ Φ⟫_ℂ := by
  have hL : ∀ (L : OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D) (X : OSPreHilbertSpace D),
      L X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • L (osBasisPre D A) := by
    intro L X
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D X]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => L.map_smul _ _)
  rw [hL L₁ Ψ, hL L₁ Φ, hL L₂ Ψ, hL L₂ Φ, sum_inner, sum_inner]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [inner_smul_right, inner_smul_right, h A B]

def osConfigSetIdx (A : OSConfig ι) (δ : Fin A.1 → ι) : OSConfig ι :=
  ⟨A.1, (δ, A.2.2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSetIdx_fst (A : OSConfig ι) (δ : Fin A.1 → ι) :
    (osConfigSetIdx A δ).1 = A.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSetIdx_snd_fst (A : OSConfig ι) (δ : Fin A.1 → ι) :
    (osConfigSetIdx A δ).2.1 = δ := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSetIdx_snd_snd (A : OSConfig ι) (δ : Fin A.1 → ι) :
    (osConfigSetIdx A δ).2.2 = A.2.2 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSetIdx_self (A : OSConfig ι) :
    osConfigSetIdx A A.2.1 = A := by
  rcases A with ⟨n, α, x⟩
  rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigSetIdx_osConfigSetIdx (A : OSConfig ι) (δ γ : Fin A.1 → ι) :
    osConfigSetIdx (osConfigSetIdx A δ) γ = osConfigSetIdx A γ := rfl

def osSpinorIdxSingle {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M : Matrix ι ι ℂ) (A : OSConfig ι) :
    OSPreHilbertSpace D :=
  ∑ δ : Fin A.1 → ι,
    (∏ i : Fin A.1, M (A.2.1 i) (δ i)) • osBasisPre D (osConfigSetIdx A δ)

def osSpinorIdxLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M : Matrix ι ι ℂ) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  (Finsupp.lsum ℂ (fun A =>
    LinearMap.toSpanSingleton ℂ (OSPreHilbertSpace D) (osSpinorIdxSingle D M A))).comp
    (OSPreHilbertSpace.equivFinsupp D).toLinearMap

@[simp]
lemma osSpinorIdxLM_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M : Matrix ι ι ℂ) (A : OSConfig ι) :
    osSpinorIdxLM D M (osBasisPre D A) = osSpinorIdxSingle D M A := by
  dsimp [osSpinorIdxLM, osBasisPre, OSPreHilbertSpace.equivFinsupp]
  simp

lemma osSpinorIdxSingle_smul_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (c : ℂ) (A : OSConfig ι) :
    osSpinorIdxSingle D (c • (1 : Matrix ι ι ℂ)) A = (c ^ A.1) • osBasisPre D A := by
  unfold osSpinorIdxSingle
  have h_prod : ∀ δ : Fin A.1 → ι,
      (∏ i : Fin A.1, (c • (1 : Matrix ι ι ℂ)) (A.2.1 i) (δ i)) =
        if A.2.1 = δ then c ^ A.1 else 0 := by
    intro δ
    by_cases h : A.2.1 = δ
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, A.2.1 i ≠ δ i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])
  simp_rw [h_prod, ite_smul, zero_smul]
  simp

@[simp]
lemma osSpinorIdxLM_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osSpinorIdxLM D 1 = LinearMap.id := by
  apply osPreHilbert_linearMap_ext
  intro A
  have h := osSpinorIdxSingle_smul_one D 1 A
  rw [one_smul, one_pow, one_smul] at h
  rw [osSpinorIdxLM_osBasisPre, h, LinearMap.id_apply]

@[simp]
lemma osSpinorIdxLM_osVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M : Matrix ι ι ℂ) :
    osSpinorIdxLM D M (osVacuumPre D) = osVacuumPre D := by
  unfold osVacuumPre
  rw [osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle osVacuumConfig
  dsimp only
  rw [Finset.univ_unique, Finset.sum_singleton]
  have h_prod : (∏ i : Fin 0, M (Fin.elim0 i) ((default : Fin 0 → ι) i)) = 1 :=
    Finset.prod_eq_one (fun i _ => Fin.elim0 i)
  have h_idx : (default : Fin 0 → ι) = Fin.elim0 := Subsingleton.elim _ _
  rw [h_prod, one_smul, h_idx]
  rfl

lemma osSpinorIdxLM_comp {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M₁ M₂ : Matrix ι ι ℂ) :
    (osSpinorIdxLM D M₁).comp (osSpinorIdxLM D M₂) = osSpinorIdxLM D (M₂ * M₁) := by
  apply osPreHilbert_linearMap_ext
  intro A
  rw [LinearMap.comp_apply, osSpinorIdxLM_osBasisPre, osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle
  rw [map_sum]
  simp_rw [map_smul, osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle
  simp_rw [osConfigSetIdx_fst, osConfigSetIdx_snd_fst, osConfigSetIdx_osConfigSetIdx,
    Finset.smul_sum, smul_smul]
  have h_comm :
      (∑ δ : Fin A.1 → ι, ∑ γ : Fin A.1 → ι,
        ((∏ i : Fin A.1, M₂ (A.2.1 i) (δ i)) * ∏ i : Fin A.1, M₁ (δ i) (γ i)) •
          osBasisPre D (osConfigSetIdx A γ)) =
      ∑ γ : Fin A.1 → ι, ∑ δ : Fin A.1 → ι,
        ((∏ i : Fin A.1, M₂ (A.2.1 i) (δ i)) * ∏ i : Fin A.1, M₁ (δ i) (γ i)) •
          osBasisPre D (osConfigSetIdx A γ) := Finset.sum_comm
  refine h_comm.trans ?_
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  have h_ps := (Fintype.prod_sum
    (fun (i : Fin A.1) (d : ι) => M₂ (A.2.1 i) d * M₁ d (γ i))).symm
  rw [h_ps]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [Matrix.mul_apply]

lemma osSpatialRotLM_comp_osSpinorIdxLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) (M : Matrix ι ι ℂ) :
    (osSpatialRotLM D U).comp (osSpinorIdxLM D M) =
      (osSpinorIdxLM D M).comp (osSpatialRotLM D U) := by
  apply osPreHilbert_linearMap_ext
  intro A
  rw [LinearMap.comp_apply, LinearMap.comp_apply, osSpinorIdxLM_osBasisPre]
  unfold osSpatialRotLM
  rw [osLiftConfigMap_osBasisPre, osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle
  rw [map_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  rw [map_smul, osLiftConfigMap_osBasisPre]
  rfl

lemma osTimeShiftLM_comp_osSpinorIdxLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (τ : ℝ) (hτ : 0 ≤ τ) (M : Matrix ι ι ℂ) :
    (osTimeShiftLM D τ hτ).comp (osSpinorIdxLM D M) =
      (osSpinorIdxLM D M).comp (osTimeShiftLM D τ hτ) := by
  apply osPreHilbert_linearMap_ext
  intro A
  rw [LinearMap.comp_apply, LinearMap.comp_apply, osSpinorIdxLM_osBasisPre]
  unfold osTimeShiftLM
  rw [osLiftConfigMap_osBasisPre, osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle
  rw [map_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  rw [map_smul, osLiftConfigMap_osBasisPre]
  rfl

def OSSpinorRotCovariant (R : HolomorphicLorentzRep ι) (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (U : SU2) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n →
    𝒮 n α (euclidRotN n U (su2Conj U) x) =
      ∑ β : Fin n → ι,
        (∏ i : Fin n, osSpinorRotMatrix R U (α i) (β i)) * 𝒮 n β x

lemma euclidRotN_su2Conj_mem_orderedEuclidN (n : ℕ) (U : SU2)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    euclidRotN n U (su2Conj U) x ∈ orderedEuclidN n := by
  intro i hi
  dsimp [euclidRotN]
  rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec,
      euclidRotApply_su2Conj_time, euclidRotApply_su2Conj_time]
  exact hx i hi

lemma EuclidRotCovariant.osSpinorRotCovariant {R : HolomorphicLorentzRep ι}
    {𝒮 : SchwingerFamily ι} (hrot : EuclidRotCovariant R 𝒮) :
    OSSpinorRotCovariant R 𝒮 := by
  intro n U α x hx
  exact hrot n U (su2Conj U) x hx
    (euclidRotN_su2Conj_mem_orderedEuclidN n U hx) α

lemma OSAxioms.osSpinorRotCovariant {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms R S η 𝒮) :
    OSSpinorRotCovariant R 𝒮 :=
  hOS.os1_rotation.osSpinorRotCovariant

theorem inner_osSpatialRotLM_eq_osSpinorIdxLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osSpatialRotLM D U Ψ, osSpatialRotLM D U Φ⟫_ℂ =
      ⟪osSpinorIdxLM D (osSpinorRotMatrix R U) Ψ,
        osSpinorIdxLM D (osSpinorRotMatrix R U) Φ⟫_ℂ := by
  refine osPreHilbert_inner_map_eq_of_osBasisPre₂ D
    (osSpatialRotLM D U) (osSpinorIdxLM D (osSpinorRotMatrix R U)) (fun A B => ?_) Ψ Φ
  unfold osSpatialRotLM
  rw [osLiftConfigMap_osBasisPre, osLiftConfigMap_osBasisPre, inner_osBasisPre,
      osSpinorIdxLM_osBasisPre, osSpinorIdxLM_osBasisPre]
  unfold osSpinorIdxSingle
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_sum, inner_smul_right, inner_osBasisPre]
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel osConfigPointRot osConfigSetIdx
  dsimp only
  have h_ord : osConcatPoint j k x y ∈ orderedEuclidN (j + k) :=
    osConcatPoint_mem_orderedEuclidN j k hx hy
  have h_lhs_term : ∀ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) *
        D.𝒮 (j + k) (osConcatIdx j k β α')
          (osConcatPoint j k (euclidRotN j U (su2Conj U) x) (euclidRotN k U (su2Conj U) y)) =
      ∑ δL : Fin j → ι, ∑ δR : Fin k → ι,
        (∏ i : Fin j, S.C (α i) (β i) * osSpinorRotMatrix R U (β i) (δL i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by
    intro β
    rw [osConcatPoint_euclidRotN_su2Conj,
        hrot (j + k) U (osConcatIdx j k β α') (osConcatPoint j k x y) h_ord,
        ← (osConcatIdxEquiv j k).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun δL _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun δR _ => ?_)
    dsimp [osConcatIdxEquiv]
    rw [prod_osConcatIdx j k (fun a b => osSpinorRotMatrix R U a b) β δL α' δR]
    have h_mul : (∏ i : Fin j, S.C (α i) (β i)) *
        (∏ i : Fin j, osSpinorRotMatrix R U (β i) (δL i)) =
        ∏ i : Fin j, S.C (α i) (β i) * osSpinorRotMatrix R U (β i) (δL i) :=
      (Finset.prod_mul_distrib).symm
    calc (∏ i : Fin j, S.C (α i) (β i)) *
          (((∏ i : Fin j, osSpinorRotMatrix R U (β i) (δL i)) *
            ∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y))
      _ = ((∏ i : Fin j, S.C (α i) (β i)) *
            ∏ i : Fin j, osSpinorRotMatrix R U (β i) (δL i)) *
            ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
              D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by ring
      _ = (∏ i : Fin j, S.C (α i) (β i) * osSpinorRotMatrix R U (β i) (δL i)) *
            ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
              D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by rw [h_mul]
  simp_rw [h_lhs_term]
  rw [Finset.sum_comm]
  have h_lhs_collapse : ∀ δL : Fin j → ι,
      (∑ β : Fin j → ι, ∑ δR : Fin k → ι,
        (∏ i : Fin j, S.C (α i) (β i) * osSpinorRotMatrix R U (β i) (δL i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y))) =
      ∑ δR : Fin k → ι,
        (∏ i : Fin j, (S.C * osSpinorRotMatrix R U) (α i) (δL i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by
    intro δL
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δR _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    have h_ps := (Fintype.prod_sum
      (fun (i : Fin j) (b : ι) => S.C (α i) b * osSpinorRotMatrix R U b (δL i))).symm
    rw [h_ps]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [Matrix.mul_apply]
  simp_rw [h_lhs_collapse, starStructure_intertwine_osSpinorRotMatrix S U]
  have h_rhs :
      (∑ δ : Fin j → ι, (starRingEnd ℂ) (∏ i : Fin j, osSpinorRotMatrix R U (α i) (δ i)) *
        ∑ δR : Fin k → ι, (∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
          ∑ δL : Fin j → ι, (∏ i : Fin j, S.C (δ i) (δL i)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) =
      ∑ δR : Fin k → ι, ∑ δL : Fin j → ι,
        (∏ i : Fin j, ((osSpinorRotMatrix R U).map star * S.C) (α i) (δL i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δR _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δL _ => ?_)
    have h_inner : ∀ δ : Fin j → ι,
        (starRingEnd ℂ) (∏ i : Fin j, osSpinorRotMatrix R U (α i) (δ i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            ((∏ i : Fin j, S.C (δ i) (δL i)) *
              D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y))) =
        (∏ i : Fin j, star (osSpinorRotMatrix R U (α i) (δ i)) * S.C (δ i) (δL i)) *
          ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
            D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by
      intro δ
      rw [map_prod]
      have h_pm : (∏ i : Fin j, (starRingEnd ℂ) (osSpinorRotMatrix R U (α i) (δ i))) *
          (∏ i : Fin j, S.C (δ i) (δL i)) =
          ∏ i : Fin j, star (osSpinorRotMatrix R U (α i) (δ i)) * S.C (δ i) (δL i) :=
        (Finset.prod_mul_distrib).symm
      calc (∏ i : Fin j, (starRingEnd ℂ) (osSpinorRotMatrix R U (α i) (δ i))) *
            ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
              ((∏ i : Fin j, S.C (δ i) (δL i)) *
                D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)))
        _ = ((∏ i : Fin j, (starRingEnd ℂ) (osSpinorRotMatrix R U (α i) (δ i))) *
              ∏ i : Fin j, S.C (δ i) (δL i)) *
              ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
                D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by ring
        _ = (∏ i : Fin j, star (osSpinorRotMatrix R U (α i) (δ i)) * S.C (δ i) (δL i)) *
              ((∏ r : Fin k, osSpinorRotMatrix R U (α' r) (δR r)) *
                D.𝒮 (j + k) (osConcatIdx j k δL δR) (osConcatPoint j k x y)) := by rw [h_pm]
    simp_rw [h_inner, ← Finset.sum_mul]
    congr 1
    have h_ps := (Fintype.prod_sum
      (fun (i : Fin j) (d : ι) => star (osSpinorRotMatrix R U (α i) d) * S.C d (δL i))).symm
    rw [h_ps]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [Matrix.mul_apply]
  rw [h_rhs, Finset.sum_comm]


end

end QFT
