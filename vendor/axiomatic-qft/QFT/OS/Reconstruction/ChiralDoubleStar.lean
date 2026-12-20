import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.ReconstructedWightman

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

def osSpinorRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  (osSpatialRotLM D U).comp (osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹))

@[simp]
lemma osSpinorRotLM_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osSpinorRotLM D 1 = LinearMap.id := by
  unfold osSpinorRotLM
  rw [inv_one, osSpinorRotMatrix_one, osSpinorIdxLM_one, osSpatialRotLM_one, LinearMap.id_comp]

lemma osSpinorRotLM_mul {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U₁ U₂ : SU2) :
    osSpinorRotLM D (U₁ * U₂) = (osSpinorRotLM D U₁).comp (osSpinorRotLM D U₂) := by
  unfold osSpinorRotLM
  rw [_root_.mul_inv_rev, osSpinorRotMatrix_mul, ← osSpinorIdxLM_comp, osSpatialRotLM_mul]
  calc ((osSpatialRotLM D U₁).comp (osSpatialRotLM D U₂)).comp
        ((osSpinorIdxLM D (osSpinorRotMatrix R U₁⁻¹)).comp
          (osSpinorIdxLM D (osSpinorRotMatrix R U₂⁻¹)))
    _ = (osSpatialRotLM D U₁).comp
          (((osSpatialRotLM D U₂).comp (osSpinorIdxLM D (osSpinorRotMatrix R U₁⁻¹))).comp
            (osSpinorIdxLM D (osSpinorRotMatrix R U₂⁻¹))) := by
        ext Ψ; rfl
    _ = (osSpatialRotLM D U₁).comp
          (((osSpinorIdxLM D (osSpinorRotMatrix R U₁⁻¹)).comp (osSpatialRotLM D U₂)).comp
            (osSpinorIdxLM D (osSpinorRotMatrix R U₂⁻¹))) := by
        rw [osSpatialRotLM_comp_osSpinorIdxLM]
    _ = ((osSpatialRotLM D U₁).comp (osSpinorIdxLM D (osSpinorRotMatrix R U₁⁻¹))).comp
          ((osSpatialRotLM D U₂).comp (osSpinorIdxLM D (osSpinorRotMatrix R U₂⁻¹))) := by
        ext Ψ; rfl

@[simp]
lemma osSpinorRotLM_osVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) :
    osSpinorRotLM D U (osVacuumPre D) = osVacuumPre D := by
  unfold osSpinorRotLM
  rw [LinearMap.comp_apply, osSpinorIdxLM_osVacuumPre, osSpatialRotLM_osVacuumPre]

theorem osSpinorRotLM_negOneSU2_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {ε : ℂ} (hε : R.HasSpinParity ε) (A : OSConfig ι) :
    osSpinorRotLM D negOneSU2 (osBasisPre D A) = (ε ^ A.1) • osBasisPre D A := by
  unfold osSpinorRotLM
  rw [LinearMap.comp_apply, negOneSU2_inv, osSpinorRotMatrix_negOneSU2 R hε,
      osSpinorIdxLM_osBasisPre, osSpinorIdxSingle_smul_one, osSpatialRotLM_negOneSU2,
      LinearMap.id_apply]

lemma osSpinorRotLM_comm_osTimeShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osSpinorRotLM D U).comp (osTimeShiftLM D τ hτ) =
      (osTimeShiftLM D τ hτ).comp (osSpinorRotLM D U) := by
  unfold osSpinorRotLM
  have h_pt : (osSpatialRotLM D U).comp (osTimeShiftLM D τ hτ) =
      (osTimeShiftLM D τ hτ).comp (osSpatialRotLM D U) := by
    unfold osSpatialRotLM osTimeShiftLM
    rw [← osLiftConfigMap_comp, ← osLiftConfigMap_comp,
        osConfigPointRot_comm_osConfigTimeShift]
  calc ((osSpatialRotLM D U).comp (osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹))).comp
        (osTimeShiftLM D τ hτ)
    _ = (osSpatialRotLM D U).comp
          ((osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹)).comp (osTimeShiftLM D τ hτ)) := by
        ext Ψ; rfl
    _ = (osSpatialRotLM D U).comp
          ((osTimeShiftLM D τ hτ).comp (osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹))) := by
        rw [← osTimeShiftLM_comp_osSpinorIdxLM]
    _ = ((osSpatialRotLM D U).comp (osTimeShiftLM D τ hτ)).comp
          (osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹)) := by
        ext Ψ; rfl
    _ = (osTimeShiftLM D τ hτ).comp
          ((osSpatialRotLM D U).comp (osSpinorIdxLM D (osSpinorRotMatrix R U⁻¹))) := by
        rw [h_pt]; ext Ψ; rfl

theorem inner_osSpinorRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osSpinorRotLM D U Ψ, osSpinorRotLM D U Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  unfold osSpinorRotLM
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
      inner_osSpatialRotLM_eq_osSpinorIdxLM D hrot U,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      osSpinorIdxLM_comp, osSpinorRotMatrix_inv_mul_self,
      osSpinorIdxLM_one, LinearMap.id_apply, LinearMap.id_apply]

theorem norm_osSpinorRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (Ψ : OSPreHilbertSpace D) :
    ‖osSpinorRotLM D U Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osSpinorRotLM D hrot U Ψ Ψ]

def osSpinorRotPreCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) (U : SU2) :
    OSPreHilbertSpace D →L[ℂ] OSPreHilbertSpace D :=
  (osSpinorRotLM D U).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_osSpinorRotLM D hrot U Ψ])

def osSpinorRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) (U : SU2) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (osSpinorRotPreCLM D hrot U).completion

@[simp]
lemma osSpinorRot_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (Ψ : OSPreHilbertSpace D) :
    osSpinorRot D hrot U (toOSHilbert D Ψ) =
      toOSHilbert D (osSpinorRotLM D U Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osSpinorRotPreCLM D hrot U) Ψ

theorem inner_osSpinorRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (x y : OSHilbert D) :
    ⟪osSpinorRot D hrot U x, osSpinorRot D hrot U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪osSpinorRot D hrot U (toOSHilbert D Ψ),
        osSpinorRot D hrot U (toOSHilbert D Φ)⟫_ℂ =
      ⟪toOSHilbert D Ψ, toOSHilbert D Φ⟫_ℂ
    rw [osSpinorRot_toOSHilbert, osSpinorRot_toOSHilbert,
        inner_toOSHilbert, inner_toOSHilbert, inner_osSpinorRotLM D hrot U Ψ Φ]

@[simp]
theorem norm_osSpinorRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (x : OSHilbert D) :
    ‖osSpinorRot D hrot U x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osSpinorRot D hrot U x x]

@[simp]
theorem osSpinorRot_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) :
    osSpinorRot D hrot 1 = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpinorRot D hrot 1 (toOSHilbert D Ψ) = toOSHilbert D Ψ
    rw [osSpinorRot_toOSHilbert, osSpinorRotLM_one, LinearMap.id_apply]

theorem osSpinorRot_mul {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U₁ U₂ : SU2) :
    osSpinorRot D hrot (U₁ * U₂) =
      (osSpinorRot D hrot U₁).comp (osSpinorRot D hrot U₂) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpinorRot D hrot (U₁ * U₂) (toOSHilbert D Ψ) =
      osSpinorRot D hrot U₁ (osSpinorRot D hrot U₂ (toOSHilbert D Ψ))
    rw [osSpinorRot_toOSHilbert, osSpinorRot_toOSHilbert, osSpinorRot_toOSHilbert,
        osSpinorRotLM_mul, LinearMap.comp_apply]

@[simp]
theorem osSpinorRot_inv_comp {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) (U : SU2) :
    (osSpinorRot D hrot U⁻¹).comp (osSpinorRot D hrot U) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← osSpinorRot_mul, inv_mul_cancel, osSpinorRot_one]

@[simp]
theorem osSpinorRot_comp_inv {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) (U : SU2) :
    (osSpinorRot D hrot U).comp (osSpinorRot D hrot U⁻¹) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← osSpinorRot_mul, mul_inv_cancel, osSpinorRot_one]

@[simp]
theorem osSpinorRot_osVacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮) (U : SU2) :
    osSpinorRot D hrot U (osVacuum D) = osVacuum D := by
  dsimp [osVacuum]
  rw [osSpinorRot_toOSHilbert, osSpinorRotLM_osVacuumPre]

theorem osSpinorRot_negOneSU2_osBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε) (A : OSConfig ι) :
    osSpinorRot D hrot negOneSU2 (osBasis D A) = (ε ^ A.1) • osBasis D A := by
  dsimp [osBasis]
  rw [osSpinorRot_toOSHilbert, osSpinorRotLM_negOneSU2_osBasisPre D hε A, map_smul]

theorem osSpinorRot_comm_osContractionSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (hcontr : OSContractionCondition D) (U : SU2) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osSpinorRot D hrot U).comp (osContractionSemigroup D hcontr τ hτ) =
      (osContractionSemigroup D hcontr τ hτ).comp (osSpinorRot D hrot U) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpinorRot D hrot U (osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ)) =
      osContractionSemigroup D hcontr τ hτ (osSpinorRot D hrot U (toOSHilbert D Ψ))
    rw [osContractionSemigroup_toOSHilbert, osSpinorRot_toOSHilbert,
        osSpinorRot_toOSHilbert, osContractionSemigroup_toOSHilbert,
        ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        osSpinorRotLM_comm_osTimeShiftLM]

theorem osSpinorRot_eq_osSpatialRot_of_matrix_eq_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (hscalar : OSScalarRotInvariant D.𝒮) (U : SU2)
    (hU : osSpinorRotMatrix R U⁻¹ = 1) :
    osSpinorRot D hrot U = osSpatialRot D hscalar U := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpinorRot D hrot U (toOSHilbert D Ψ) =
      osSpatialRot D hscalar U (toOSHilbert D Ψ)
    rw [osSpinorRot_toOSHilbert, osSpatialRot_toOSHilbert]
    congr 1
    unfold osSpinorRotLM
    rw [hU, osSpinorIdxLM_one, LinearMap.comp_id]

theorem osKernel_osVacuumConfig_left {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (A : OSConfig ι) :
    osKernel S 𝒮 (osVacuumConfig ι) A = 𝒮 A.1 A.2.1 A.2.2.val := by
  rcases A with ⟨n, α, x, hx⟩
  unfold osKernel osVacuumConfig
  dsimp only
  rw [Finset.univ_unique, Finset.sum_singleton]
  have h_prod : (∏ i : Fin 0, S.C (Fin.elim0 i) ((default : Fin 0 → ι) i)) = 1 :=
    Finset.prod_eq_one (fun i _ => Fin.elim0 i)
  rw [h_prod, one_mul]
  rw [← schwinger_congr_n 𝒮 (Nat.zero_add n).symm]
  congr 1
  · ext i
    have hi : finCongr (Nat.zero_add n).symm i = Fin.natAdd 0 i := by ext; simp
    rw [Function.comp_apply, hi, osConcatIdx_natAdd]
  · ext i μ
    have hi : finCongr (Nat.zero_add n).symm i = Fin.natAdd 0 i := by ext; simp
    rw [Function.comp_apply, hi, osConcatPoint_natAdd]

@[simp]
theorem inner_osVacuumPre_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) :
    ⟪osVacuumPre D, osBasisPre D A⟫_ℂ = D.𝒮 A.1 A.2.1 A.2.2.val := by
  unfold osVacuumPre
  rw [inner_osBasisPre, osKernel_osVacuumConfig_left]

@[simp]
theorem inner_osVacuum_osBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) :
    ⟪osVacuum D, osBasis D A⟫_ℂ = D.𝒮 A.1 A.2.1 A.2.2.val := by
  dsimp [osVacuum, osBasis]
  rw [inner_toOSHilbert, inner_osVacuumPre_osBasisPre]

def osPrependPoint (n : ℕ) (x₀ : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) :
    Fin (n + 1) → Fin 4 → ℝ :=
  Fin.cons x₀ (fun i => x i + euclidTimeVec (x₀ 0))

lemma osPrependPoint_mem_posOrderedEuclidN (n : ℕ) {x₀ : Fin 4 → ℝ} (hx₀ : 0 < x₀ 0)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN n) :
    osPrependPoint n x₀ x ∈ posOrderedEuclidN (n + 1) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [osPrependPoint] using hx₀
    · simp only [osPrependPoint, Fin.cons_succ, Pi.add_apply, euclidTimeVec, ↓reduceIte]
      linarith [hx.1 j]
  · revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      have h0 : 0 < n := by
        change 0 + 1 < n + 1 at hi
        omega
      have h1 : (⟨(0 : Fin (n + 1)).val + 1, hi⟩ : Fin (n + 1)) =
          Fin.succ ⟨0, h0⟩ := by ext; rfl
      rw [h1]
      simp only [osPrependPoint, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
        euclidTimeVec, ↓reduceIte]
      linarith [hx.1 ⟨0, h0⟩]
    · intro hi
      have hj : j.val + 1 < n := by
        change j.val + 1 + 1 < n + 1 at hi
        omega
      have h1 : (⟨(Fin.succ j).val + 1, hi⟩ : Fin (n + 1)) =
          Fin.succ ⟨j.val + 1, hj⟩ := by ext; rfl
      rw [h1]
      simp only [osPrependPoint, Fin.cons_succ, Pi.add_apply, euclidTimeVec, ↓reduceIte]
      linarith [hx.2 j hj]

lemma osPrependPoint_euclidRotN_su2Conj (n : ℕ) (U : SU2)
    (x₀ : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) :
    euclidRotN (n + 1) U (su2Conj U) (osPrependPoint n x₀ x) =
      osPrependPoint n (euclidRotApply U (su2Conj U) x₀)
        (euclidRotN n U (su2Conj U) x) := by
  ext i μ
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [osPrependPoint, euclidRotN, Fin.cons_zero, euclidRotOfSU2_mulVec]
  · simp only [osPrependPoint, euclidRotN, Fin.cons_succ, euclidRotOfSU2_mulVec,
      euclidRotApply_add, euclidRotApply_su2Conj_euclidTimeVec, euclidRotApply_su2Conj_time]

omit [Fintype ι] [DecidableEq ι] in
def osFieldPrependConfig (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (A : OSConfig ι) :
    OSConfig ι :=
  ⟨A.1 + 1, (Fin.cons α₀ A.2.1,
    ⟨osPrependPoint A.1 x₀ A.2.2.val,
      osPrependPoint_mem_posOrderedEuclidN A.1 hx₀ A.2.2.property⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigPointRot_osFieldPrependConfig (U : SU2)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (A : OSConfig ι) :
    osConfigPointRot U (osFieldPrependConfig α₀ x₀ hx₀ A) =
      osFieldPrependConfig α₀ (euclidRotApply U (su2Conj U) x₀)
        (by rw [euclidRotApply_su2Conj_time]; exact hx₀)
        (osConfigPointRot U A) := by
  rcases A with ⟨n, α, x⟩
  dsimp [osFieldPrependConfig]
  rw [osConfigPointRot_mk, osConfigPointRot_mk]
  apply osConfig_mk_eq_of_val_eq
  exact osPrependPoint_euclidRotN_su2Conj n U x₀ x.val

def osFieldPrependLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  osLiftConfigMap D (osFieldPrependConfig α₀ x₀ hx₀)

theorem osSpatialRotLM_comp_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    (osSpatialRotLM D U).comp (osFieldPrependLM D α₀ x₀ hx₀) =
      (osFieldPrependLM D α₀ (euclidRotApply U (su2Conj U) x₀)
        (by rw [euclidRotApply_su2Conj_time]; exact hx₀)).comp
        (osSpatialRotLM D U) := by
  unfold osSpatialRotLM osFieldPrependLM
  rw [← osLiftConfigMap_comp, ← osLiftConfigMap_comp]
  congr 1
  ext A : 1
  exact osConfigPointRot_osFieldPrependConfig U α₀ x₀ hx₀ A

@[simp]
theorem inner_osVacuumPre_osFieldPrependLM_osBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (A : OSConfig ι) :
    ⟪osVacuumPre D, osFieldPrependLM D α₀ x₀ hx₀ (osBasisPre D A)⟫_ℂ =
      D.𝒮 (A.1 + 1) (Fin.cons α₀ A.2.1) (osPrependPoint A.1 x₀ A.2.2.val) := by
  unfold osFieldPrependLM
  rw [osLiftConfigMap_osBasisPre, inner_osVacuumPre_osBasisPre]
  rfl

def finConsEquiv (n : ℕ) (ι : Type*) : (ι × (Fin n → ι)) ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun δ := (δ 0, Fin.tail δ)
  left_inv p := by
    rcases p with ⟨b, δ⟩
    simp
  right_inv δ := Fin.cons_self_tail δ

theorem osSpinorIdxLM_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (M : Matrix ι ι ℂ)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (Ψ : OSPreHilbertSpace D) :
    osSpinorIdxLM D M (osFieldPrependLM D α₀ x₀ hx₀ Ψ) =
      ∑ β₀ : ι, M α₀ β₀ • osFieldPrependLM D β₀ x₀ hx₀ (osSpinorIdxLM D M Ψ) := by
  have h_eq : (osSpinorIdxLM D M).comp (osFieldPrependLM D α₀ x₀ hx₀) =
      ∑ β₀ : ι, M α₀ β₀ • ((osFieldPrependLM D β₀ x₀ hx₀).comp (osSpinorIdxLM D M)) := by
    apply osPreHilbert_linearMap_ext
    intro (A : (n : ℕ) × (Fin n → ι) × ↑(posOrderedEuclidN n))
    rw [LinearMap.comp_apply]
    unfold osFieldPrependLM
    have h1 : osLiftConfigMap D (osFieldPrependConfig α₀ x₀ hx₀) (osBasisPre D A) =
        osBasisPre D (osFieldPrependConfig α₀ x₀ hx₀ A) :=
      osLiftConfigMap_osBasisPre D _ A
    have h2 : osSpinorIdxLM D M (osBasisPre D (osFieldPrependConfig α₀ x₀ hx₀ A)) =
        osSpinorIdxSingle D M (osFieldPrependConfig α₀ x₀ hx₀ A) :=
      osSpinorIdxLM_osBasisPre D M _
    rw [h1, h2]
    have h3 : (∑ β₀ : ι, M α₀ β₀ •
          ((osLiftConfigMap D (osFieldPrependConfig β₀ x₀ hx₀)).comp (osSpinorIdxLM D M)))
          (osBasisPre D A) =
        ∑ β₀ : ι, M α₀ β₀ •
          osLiftConfigMap D (osFieldPrependConfig β₀ x₀ hx₀) (osSpinorIdxSingle D M A) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun β₀ _ => ?_
      rw [osSpinorIdxLM_osBasisPre D M A]
    rw [h3]
    unfold osSpinorIdxSingle osFieldPrependConfig
    dsimp only [osConfigSetIdx]
    rw [← (finConsEquiv A.1 ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β₀ _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ' _ => ?_
    have h4 : osLiftConfigMap D
          (fun B : OSConfig ι =>
            (⟨B.1 + 1, (Fin.cons β₀ B.2.1, ⟨osPrependPoint B.1 x₀ B.2.2.1,
              osPrependPoint_mem_posOrderedEuclidN B.1 hx₀ B.2.2.2⟩)⟩ : OSConfig ι))
          (osBasisPre D (⟨A.1, (δ', A.2.2)⟩ : OSConfig ι)) =
        osBasisPre D (⟨A.1 + 1, (Fin.cons β₀ δ', ⟨osPrependPoint A.1 x₀ A.2.2.1,
          osPrependPoint_mem_posOrderedEuclidN A.1 hx₀ A.2.2.2⟩)⟩ : OSConfig ι) :=
      osLiftConfigMap_osBasisPre D _ (⟨A.1, (δ', A.2.2)⟩ : OSConfig ι)
    rw [map_smul, h4, smul_smul]
    congr 1
    dsimp [finConsEquiv]
    rw [Fin.prod_univ_succ]
    simp
  have h1 := LinearMap.congr_fun h_eq Ψ
  simpa [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using h1

theorem osSpinorRotLM_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (Ψ : OSPreHilbertSpace D) :
    osSpinorRotLM D U (osFieldPrependLM D α₀ x₀ hx₀ Ψ) =
      ∑ β₀ : ι, osSpinorRotMatrix R U⁻¹ α₀ β₀ •
        osFieldPrependLM D β₀ (euclidRotApply U (su2Conj U) x₀)
          (by rw [euclidRotApply_su2Conj_time]; exact hx₀)
          (osSpinorRotLM D U Ψ) := by
  unfold osSpinorRotLM
  rw [LinearMap.comp_apply, osSpinorIdxLM_osFieldPrependLM, map_sum]
  refine Finset.sum_congr rfl (fun β₀ _ => ?_)
  rw [map_smul]
  congr 1
  rw [← LinearMap.comp_apply, osSpatialRotLM_comp_osFieldPrependLM,
      LinearMap.comp_apply, LinearMap.comp_apply]

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

abbrev osData (P : OSReconstructedWightman R S η 𝒮) : OSReflectionPositiveData R S :=
  P.osAxioms.toReflectionPositiveData

abbrev Hilbert (P : OSReconstructedWightman R S η 𝒮) : Type _ :=
  OSHilbert P.osData

def vacuum (P : OSReconstructedWightman R S η 𝒮) : P.Hilbert :=
  osVacuum P.osData

def spinorRot (P : OSReconstructedWightman R S η 𝒮) (U : SU2) :
    P.Hilbert →L[ℂ] P.Hilbert :=
  osSpinorRot P.osData P.osAxioms.osSpinorRotCovariant U

theorem inner_spinorRot (P : OSReconstructedWightman R S η 𝒮) (U : SU2)
    (x y : P.Hilbert) :
    ⟪P.spinorRot U x, P.spinorRot U y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_osSpinorRot P.osData P.osAxioms.osSpinorRotCovariant U x y

@[simp]
theorem spinorRot_one (P : OSReconstructedWightman R S η 𝒮) :
    P.spinorRot 1 = ContinuousLinearMap.id ℂ P.Hilbert :=
  osSpinorRot_one P.osData P.osAxioms.osSpinorRotCovariant

theorem spinorRot_mul (P : OSReconstructedWightman R S η 𝒮) (U₁ U₂ : SU2) :
    P.spinorRot (U₁ * U₂) = (P.spinorRot U₁).comp (P.spinorRot U₂) :=
  osSpinorRot_mul P.osData P.osAxioms.osSpinorRotCovariant U₁ U₂

@[simp]
theorem spinorRot_vacuum (P : OSReconstructedWightman R S η 𝒮) (U : SU2) :
    P.spinorRot U P.vacuum = P.vacuum :=
  osSpinorRot_osVacuum P.osData P.osAxioms.osSpinorRotCovariant U

theorem spinorRot_negOneSU2_osBasis (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε) (A : OSConfig ι) :
    P.spinorRot negOneSU2 (osBasis P.osData A) = (ε ^ A.1) • osBasis P.osData A :=
  osSpinorRot_negOneSU2_osBasis P.osData P.osAxioms.osSpinorRotCovariant hε A

@[simp]
theorem inner_vacuum_osBasis (P : OSReconstructedWightman R S η 𝒮) (A : OSConfig ι) :
    ⟪P.vacuum, osBasis P.osData A⟫_ℂ = 𝒮 A.1 A.2.1 A.2.2.val :=
  inner_osVacuum_osBasis P.osData A

end OSReconstructedWightman

lemma one_add_mul_two_pow_le_pow_two_pow {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    1 + (2 : ℝ) ^ m * δ ≤ (1 + δ) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (2 : ℝ) m, pow_succ 2 m, pow_mul]
    have h1 : 0 ≤ 1 + (2 : ℝ) ^ m * δ := by positivity
    have h_sq : (1 + (2 : ℝ) ^ m * δ) ^ 2 ≤ ((1 + δ) ^ (2 ^ m)) ^ 2 :=
      pow_le_pow_left₀ h1 ih 2
    refine le_trans ?_ h_sq
    have h_nonneg : 0 ≤ ((2 : ℝ) ^ m * δ) ^ 2 := sq_nonneg _
    linarith

lemma exists_lt_mul_pow_two_pow {c r : ℝ} (hc : 0 < c) (hr : 1 < r) (C : ℝ) :
    ∃ m : ℕ, C < c * r ^ (2 ^ m) := by
  have hδ : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c - 1) / (r - 1))
  use N
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : C / c - 1 < (N : ℝ) * (r - 1) := (div_lt_iff₀ hδ).mp hN
  have h2 : (N : ℝ) * (r - 1) ≤ (2 : ℝ) ^ N * (r - 1) :=
    mul_le_mul_of_nonneg_right hN_le hδ.le
  have h3 : C / c < 1 + (2 : ℝ) ^ N * (r - 1) := by linarith
  have h4 : 1 + (2 : ℝ) ^ N * (r - 1) ≤ r ^ (2 ^ N) := by
    have := one_add_mul_two_pow_le_pow_two_pow hδ.le N
    rwa [add_sub_cancel] at this
  have h5 : C / c < r ^ (2 ^ N) := lt_of_lt_of_le h3 h4
  have h6 := (div_lt_iff₀ hc).mp h5
  linarith

theorem le_of_pow_two_pow_le_mul_subexponential {a b : ℝ} (hb : 0 ≤ b)
    {M : ℕ → ℝ} (h_iter : ∀ m : ℕ, a ^ (2 ^ m) ≤ b ^ (2 ^ m - 1) * M m)
    (h_subexp : ∀ c > 0, ∀ r > 1, ∃ m : ℕ, M m < c * r ^ (2 ^ m)) :
    a ≤ b := by
  by_contra h_lt
  push Not at h_lt
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have h1 := h_iter 1
    norm_num at h1
    linarith
  · have hr : 1 < a / b := (one_lt_div hb_pos).mpr h_lt
    obtain ⟨m, hm⟩ := h_subexp b hb_pos (a / b) hr
    have h_pos_b : 0 < b ^ (2 ^ m - 1) := pow_pos hb_pos _
    have h_step := h_iter m
    have h_strict : b ^ (2 ^ m - 1) * M m < b ^ (2 ^ m - 1) * (b * (a / b) ^ (2 ^ m)) :=
      mul_lt_mul_of_pos_left hm h_pos_b
    have h_id : b ^ (2 ^ m - 1) * (b * (a / b) ^ (2 ^ m)) = a ^ (2 ^ m) := by
      rw [← mul_assoc, ← pow_succ, div_pow]
      have h_exp : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [h_exp, mul_div_cancel₀ _ (ne_of_gt (pow_pos hb_pos (2 ^ m)))]
    rw [h_id] at h_strict
    linarith

theorem le_of_pow_two_pow_le_mul_const {a b C : ℝ} (hb : 0 ≤ b)
    (h_iter : ∀ m : ℕ, a ^ (2 ^ m) ≤ b ^ (2 ^ m - 1) * C) :
    a ≤ b :=
  le_of_pow_two_pow_le_mul_subexponential hb h_iter
    (fun _ hc _ hr => exists_lt_mul_pow_two_pow hc hr C)

def OSTimeShiftSubexponential {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D),
    ∀ c > 0, ∀ r > 1, ∃ m : ℕ,
      ‖osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ‖ <
        c * r ^ (2 ^ m)

def OSTimeShiftBounded {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ Ψ : OSPreHilbertSpace D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
    ‖osTimeShiftLM D τ hτ Ψ‖ ≤ C

def OSBasisTimeShiftBounded {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ A : OSConfig ι, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
    ‖osTimeShiftLM D τ hτ (osBasisPre D A)‖ ≤ C

def OSDiagonalKernelBounded {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ A : OSConfig ι, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
    ‖osKernel S 𝒮 (osConfigTimeShift τ hτ A) (osConfigTimeShift τ hτ A)‖ ≤ C

lemma OSTimeShiftBounded.toSubexponential {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} (h : OSTimeShiftBounded D) :
    OSTimeShiftSubexponential D := by
  intro τ hτ Ψ c hc r hr
  obtain ⟨C, hC⟩ := h Ψ
  obtain ⟨m, hm⟩ := exists_lt_mul_pow_two_pow hc hr C
  exact ⟨m, lt_of_le_of_lt (hC ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ)) hm⟩

lemma OSBasisTimeShiftBounded.toTimeShiftBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} (h : OSBasisTimeShiftBounded D) :
    OSTimeShiftBounded D := by
  intro Ψ
  choose C hC using h
  refine ⟨∑ A ∈ Ψ.toFinsupp.support, ‖Ψ.toFinsupp A‖ * C A, fun τ hτ => ?_⟩
  have hΨ : osTimeShiftLM D τ hτ Ψ =
      ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osTimeShiftLM D τ hτ (osBasisPre D A) := by
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => (osTimeShiftLM D τ hτ).map_smul _ _)
  rw [hΨ]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun A _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC A τ hτ) (norm_nonneg _)

lemma OSDiagonalKernelBounded.toBasisTimeShiftBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (h : OSDiagonalKernelBounded S D.𝒮) :
    OSBasisTimeShiftBounded D := by
  intro A
  obtain ⟨C, hC⟩ := h A
  refine ⟨Real.sqrt C, fun τ hτ => ?_⟩
  unfold osTimeShiftLM
  rw [osLiftConfigMap_osBasisPre, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_osBasisPre]
  apply Real.sqrt_le_sqrt
  exact le_trans (RCLike.re_le_norm _) (hC τ hτ)

theorem osContractionCondition_of_subexponential
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hsub : OSTimeShiftSubexponential D) :
    OSContractionCondition D := by
  intro τ hτ Ψ
  exact le_of_pow_two_pow_le_mul_subexponential (norm_nonneg _)
    (fun m => norm_pow_two_pow_osTimeShiftLM_le D htrans m τ hτ Ψ)
    (hsub τ hτ Ψ)

theorem osContractionCondition_of_bounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hbdd : OSTimeShiftBounded D) :
    OSContractionCondition D :=
  osContractionCondition_of_subexponential D htrans hbdd.toSubexponential

theorem osContractionCondition_of_basisBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hbdd : OSBasisTimeShiftBounded D) :
    OSContractionCondition D :=
  osContractionCondition_of_bounded D htrans hbdd.toTimeShiftBounded

theorem osContractionCondition_of_diagonalKernelBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hbdd : OSDiagonalKernelBounded S D.𝒮) :
    OSContractionCondition D :=
  osContractionCondition_of_basisBounded D htrans (hbdd.toBasisTimeShiftBounded D)

def OSVacuumNormalized (𝒮 : SchwingerFamily ι) : Prop :=
  𝒮 0 Fin.elim0 (euclidOrderedBasePoint 0) = 1

@[simp]
theorem inner_osVacuumPre_self {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    ⟪osVacuumPre D, osVacuumPre D⟫_ℂ = D.𝒮 0 Fin.elim0 (euclidOrderedBasePoint 0) :=
  inner_osVacuumPre_osBasisPre D (osVacuumConfig ι)

@[simp]
theorem inner_osVacuum_self {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    ⟪osVacuum D, osVacuum D⟫_ℂ = D.𝒮 0 Fin.elim0 (euclidOrderedBasePoint 0) :=
  inner_osVacuum_osBasis D (osVacuumConfig ι)

theorem inner_osVacuum_self_of_normalized {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hnorm : OSVacuumNormalized D.𝒮) :
    ⟪osVacuum D, osVacuum D⟫_ℂ = 1 := by
  rw [inner_osVacuum_self, hnorm]

theorem norm_osVacuum_of_normalized {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hnorm : OSVacuumNormalized D.𝒮) :
    ‖osVacuum D‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_osVacuum_self_of_normalized D hnorm]
  simp

@[simp]
theorem inner_osBasisPre_osVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) :
    ⟪osBasisPre D A, osVacuumPre D⟫_ℂ = star (D.𝒮 A.1 A.2.1 A.2.2.val) := by
  rw [← inner_conj_symm, inner_osVacuumPre_osBasisPre]
  rfl

@[simp]
theorem inner_osBasis_osVacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) :
    ⟪osBasis D A, osVacuum D⟫_ℂ = star (D.𝒮 A.1 A.2.1 A.2.2.val) := by
  rw [← inner_conj_symm, inner_osVacuum_osBasis]
  rfl

lemma inner_osPreHilbert_osVacuumPre_left {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSPreHilbertSpace D) :
    ⟪osVacuumPre D, Φ⟫_ℂ =
      Φ.toFinsupp.sum (fun B cB => cB * osKernel S D.𝒮 (osVacuumConfig ι) B) := by
  change osPreInner S D.𝒮 (Finsupp.single (osVacuumConfig ι) 1) Φ.toFinsupp = _
  unfold osPreInner
  simp

lemma inner_osPreHilbert_osVacuumPre_right {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ : OSPreHilbertSpace D) :
    ⟪Ψ, osVacuumPre D⟫_ℂ =
      Ψ.toFinsupp.sum (fun A cA => star cA * osKernel S D.𝒮 A (osVacuumConfig ι)) := by
  change osPreInner S D.𝒮 Ψ.toFinsupp (Finsupp.single (osVacuumConfig ι) 1) = _
  unfold osPreInner
  refine Finsupp.sum_congr (fun A _ => ?_)
  simp

lemma inner_osVacuumPre_mul_inner_eq_finsupp_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪Ψ, osVacuumPre D⟫_ℂ * ⟪osVacuumPre D, Φ⟫_ℂ =
      Ψ.toFinsupp.sum (fun A cA =>
        Φ.toFinsupp.sum (fun B cB =>
          star cA * cB *
            (osKernel S D.𝒮 A (osVacuumConfig ι) *
              osKernel S D.𝒮 (osVacuumConfig ι) B))) := by
  rw [inner_osPreHilbert_osVacuumPre_right, inner_osPreHilbert_osVacuumPre_left,
      Finsupp.sum_mul]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun B _ => ?_)
  ring

@[simp]
theorem norm_osSpatialTranslate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) (x : OSHilbert D) :
    ‖osSpatialTranslate D htrans a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osSpatialTranslate D htrans a x x]

@[simp]
theorem osSpatialTranslate_neg_comp {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) :
    (osSpatialTranslate D htrans (-a)).comp (osSpatialTranslate D htrans a) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← osSpatialTranslate_add, neg_add_cancel, osSpatialTranslate_zero]

@[simp]
theorem osSpatialTranslate_comp_neg {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) :
    (osSpatialTranslate D htrans a).comp (osSpatialTranslate D htrans (-a)) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← osSpatialTranslate_add, add_neg_cancel, osSpatialTranslate_zero]

def OSTimeClusterDecomposition {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ A B : OSConfig ι,
    Tendsto
      (fun τ : ℝ =>
        osKernel S D.𝒮 A (osConfigTimeShift (max τ 0) (le_max_right τ 0) B))
      atTop
      (𝓝 (osKernel S D.𝒮 A (osVacuumConfig ι) *
        osKernel S D.𝒮 (osVacuumConfig ι) B))

def OSSpatialClusterAlong {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (a : Fin 3 → ℝ) : Prop :=
  ∀ A B : OSConfig ι,
    Tendsto
      (fun t : ℝ =>
        osKernel S D.𝒮 A (osConfigSpatialShift (t • a) B))
      atTop
      (𝓝 (osKernel S D.𝒮 A (osVacuumConfig ι) *
        osKernel S D.𝒮 (osVacuumConfig ι) B))

def OSSpatialClusterDecomposition {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ a : Fin 3 → ℝ, a ≠ 0 → OSSpatialClusterAlong D a

theorem tendsto_inner_osTimeShiftLM_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcluster : OSTimeClusterDecomposition D)
    (Ψ Φ : OSPreHilbertSpace D) :
    Tendsto
      (fun τ : ℝ =>
        ⟪Ψ, osTimeShiftLM D (max τ 0) (le_max_right τ 0) Φ⟫_ℂ)
      atTop
      (𝓝 (⟪Ψ, osVacuumPre D⟫_ℂ * ⟪osVacuumPre D, Φ⟫_ℂ)) := by
  have h_eq : (fun τ : ℝ => ⟪Ψ, osTimeShiftLM D (max τ 0) (le_max_right τ 0) Φ⟫_ℂ) =
      fun τ : ℝ =>
        Ψ.toFinsupp.sum (fun A cA =>
          Φ.toFinsupp.sum (fun B cB =>
            star cA * cB *
              osKernel S D.𝒮 A (osConfigTimeShift (max τ 0) (le_max_right τ 0) B))) := by
    ext τ
    unfold osTimeShiftLM
    have hR := inner_osLiftConfigMap D id (osConfigTimeShift (max τ 0) (le_max_right τ 0)) Ψ Φ
    rw [osLiftConfigMap_id, LinearMap.id_apply] at hR
    exact hR
  rw [h_eq, inner_osVacuumPre_mul_inner_eq_finsupp_sum]
  unfold Finsupp.sum
  refine tendsto_finsetSum _ (fun A _ => ?_)
  refine tendsto_finsetSum _ (fun B _ => ?_)
  exact Tendsto.const_mul (star (Ψ.toFinsupp A) * Φ.toFinsupp B) (hcluster A B)

theorem tendsto_inner_osSpatialTranslateLM_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {a : Fin 3 → ℝ}
    (hcluster : OSSpatialClusterAlong D a)
    (Ψ Φ : OSPreHilbertSpace D) :
    Tendsto
      (fun t : ℝ =>
        ⟪Ψ, osSpatialTranslateLM D (t • a) Φ⟫_ℂ)
      atTop
      (𝓝 (⟪Ψ, osVacuumPre D⟫_ℂ * ⟪osVacuumPre D, Φ⟫_ℂ)) := by
  have h_eq : (fun t : ℝ => ⟪Ψ, osSpatialTranslateLM D (t • a) Φ⟫_ℂ) =
      fun t : ℝ =>
        Ψ.toFinsupp.sum (fun A cA =>
          Φ.toFinsupp.sum (fun B cB =>
            star cA * cB *
              osKernel S D.𝒮 A (osConfigSpatialShift (t • a) B))) := by
    ext t
    unfold osSpatialTranslateLM
    have hR := inner_osLiftConfigMap D id (osConfigSpatialShift (t • a)) Ψ Φ
    rw [osLiftConfigMap_id, LinearMap.id_apply] at hR
    exact hR
  rw [h_eq, inner_osVacuumPre_mul_inner_eq_finsupp_sum]
  unfold Finsupp.sum
  refine tendsto_finsetSum _ (fun A _ => ?_)
  refine tendsto_finsetSum _ (fun B _ => ?_)
  exact Tendsto.const_mul (star (Ψ.toFinsupp A) * Φ.toFinsupp B) (hcluster A B)

lemma tendsto_of_forall_pos_exists_approx {f : ℝ → ℂ} {L : ℂ}
    (h : ∀ δ > 0, ∃ (g : ℝ → ℂ) (L' : ℂ),
      Tendsto g atTop (𝓝 L') ∧ (∀ t : ℝ, ‖f t - g t‖ ≤ δ) ∧ ‖L' - L‖ ≤ δ) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, L', hg, hfg, hLL'⟩ := h (ε / 3) (by linarith)
  have hg' := (Metric.tendsto_nhds.mp hg) (ε / 3) (by linarith)
  filter_upwards [hg'] with t ht
  rw [dist_eq_norm] at ht ⊢
  have h_eq : f t - L = (f t - g t) + (g t - L') + (L' - L) := by ring
  have h_tri1 := norm_add_le ((f t - g t) + (g t - L')) (L' - L)
  have h_tri2 := norm_add_le (f t - g t) (g t - L')
  rw [h_eq]
  linarith [hfg t]

theorem tendsto_inner_completion_of_norm_le_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (T : ℝ → OSHilbert D →L[ℂ] OSHilbert D)
    (hT_norm : ∀ (t : ℝ) (z : OSHilbert D), ‖T t z‖ ≤ ‖z‖)
    (hT_dense : ∀ Ψ Φ : OSPreHilbertSpace D,
      Tendsto (fun t : ℝ => ⟪toOSHilbert D Ψ, T t (toOSHilbert D Φ)⟫_ℂ)
        atTop (𝓝 (⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, toOSHilbert D Φ⟫_ℂ)))
    (x y : OSHilbert D) :
    Tendsto (fun t : ℝ => ⟪x, T t y⟫_ℂ)
      atTop (𝓝 (⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ)) := by
  have h_dense : DenseRange (toOSHilbert D) := UniformSpace.Completion.denseRange_coe
  have h_step1 : ∀ Ψ : OSPreHilbertSpace D,
      Tendsto (fun t : ℝ => ⟪toOSHilbert D Ψ, T t y⟫_ℂ)
        atTop (𝓝 (⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ)) := by
    intro Ψ
    apply tendsto_of_forall_pos_exists_approx
    intro δ hδ
    let M : ℝ := max (‖toOSHilbert D Ψ‖) (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ := Metric.mem_closure_iff.mp (h_dense y) (δ / M) (div_pos hδ hM_pos)
    rw [dist_eq_norm] at hΦ
    refine ⟨fun t => ⟪toOSHilbert D Ψ, T t (toOSHilbert D Φ)⟫_ℂ,
      ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, toOSHilbert D Φ⟫_ℂ,
      hT_dense Ψ Φ, fun t => ?_, ?_⟩
    · have h_sub : ⟪toOSHilbert D Ψ, T t y⟫_ℂ - ⟪toOSHilbert D Ψ, T t (toOSHilbert D Φ)⟫_ℂ =
          ⟪toOSHilbert D Ψ, T t (y - toOSHilbert D Φ)⟫_ℂ := by
        rw [← inner_sub_right, map_sub]
      rw [h_sub]
      have h1 : ‖⟪toOSHilbert D Ψ, T t (y - toOSHilbert D Φ)⟫_ℂ‖ ≤
          ‖toOSHilbert D Ψ‖ * ‖y - toOSHilbert D Φ‖ := by
        refine le_trans (norm_inner_le_norm _ _) ?_
        exact mul_le_mul_of_nonneg_left (hT_norm t (y - toOSHilbert D Φ)) (norm_nonneg _)
      have h2 : ‖toOSHilbert D Ψ‖ ≤ M := by
        dsimp [M]
        linarith [le_max_left (‖toOSHilbert D Ψ‖)
          (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖)]
      have h3 : ‖toOSHilbert D Ψ‖ * ‖y - toOSHilbert D Φ‖ ≤ M * (δ / M) :=
        mul_le_mul h2 hΦ.le (norm_nonneg _) hM_pos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h3
      exact le_trans h1 h3
    · have h_sub : ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, toOSHilbert D Φ⟫_ℂ -
          ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ =
          ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, toOSHilbert D Φ - y⟫_ℂ := by
        rw [← mul_sub, inner_sub_right]
      rw [h_sub, norm_mul]
      have ha := norm_inner_le_norm (𝕜 := ℂ) (toOSHilbert D Ψ) (osVacuum D)
      have hb := norm_inner_le_norm (𝕜 := ℂ) (osVacuum D) (toOSHilbert D Φ - y)
      rw [norm_sub_rev] at hb
      have h1 : ‖⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ‖ * ‖⟪osVacuum D, toOSHilbert D Φ - y⟫_ℂ‖ ≤
          (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖) * ‖y - toOSHilbert D Φ‖ := by
        calc ‖⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ‖ * ‖⟪osVacuum D, toOSHilbert D Φ - y⟫_ℂ‖
          _ ≤ (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖) * (‖osVacuum D‖ * ‖y - toOSHilbert D Φ‖) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖) * ‖y - toOSHilbert D Φ‖ := by
            ring
      have h2 : ‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖ ≤ M := by
        dsimp [M]
        linarith [le_max_right (‖toOSHilbert D Ψ‖)
          (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖)]
      have h3 : (‖toOSHilbert D Ψ‖ * ‖osVacuum D‖ * ‖osVacuum D‖) * ‖y - toOSHilbert D Φ‖ ≤
          M * (δ / M) :=
        mul_le_mul h2 hΦ.le (norm_nonneg _) hM_pos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h3
      exact le_trans h1 h3
  apply tendsto_of_forall_pos_exists_approx
  intro δ hδ
  let M : ℝ := max (‖y‖) (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨_, ⟨Ψ, rfl⟩, hΨ⟩ := Metric.mem_closure_iff.mp (h_dense x) (δ / M) (div_pos hδ hM_pos)
  rw [dist_eq_norm] at hΨ
  refine ⟨fun t => ⟪toOSHilbert D Ψ, T t y⟫_ℂ,
    ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ,
    h_step1 Ψ, fun t => ?_, ?_⟩
  · have h_sub : ⟪x, T t y⟫_ℂ - ⟪toOSHilbert D Ψ, T t y⟫_ℂ =
        ⟪x - toOSHilbert D Ψ, T t y⟫_ℂ := (inner_sub_left _ _ _).symm
    rw [h_sub]
    have h1 : ‖⟪x - toOSHilbert D Ψ, T t y⟫_ℂ‖ ≤ ‖x - toOSHilbert D Ψ‖ * ‖y‖ := by
      refine le_trans (norm_inner_le_norm (𝕜 := ℂ) _ _) ?_
      exact mul_le_mul_of_nonneg_left (hT_norm t y) (norm_nonneg _)
    have h2 : ‖y‖ ≤ M := by
      dsimp [M]
      linarith [le_max_left (‖y‖) (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖)]
    have h3 : ‖x - toOSHilbert D Ψ‖ * ‖y‖ ≤ (δ / M) * M :=
      mul_le_mul hΨ.le h2 (norm_nonneg _) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at h3
    exact le_trans h1 h3
  · have h_sub : ⟪toOSHilbert D Ψ, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ -
        ⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ =
        ⟪toOSHilbert D Ψ - x, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ := by
      rw [← sub_mul, inner_sub_left]
    rw [h_sub, norm_mul]
    have ha := norm_inner_le_norm (𝕜 := ℂ) (toOSHilbert D Ψ - x) (osVacuum D)
    rw [norm_sub_rev] at ha
    have hb := norm_inner_le_norm (𝕜 := ℂ) (osVacuum D) y
    have h1 : ‖⟪toOSHilbert D Ψ - x, osVacuum D⟫_ℂ‖ * ‖⟪osVacuum D, y⟫_ℂ‖ ≤
        ‖x - toOSHilbert D Ψ‖ * (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖) := by
      calc ‖⟪toOSHilbert D Ψ - x, osVacuum D⟫_ℂ‖ * ‖⟪osVacuum D, y⟫_ℂ‖
        _ ≤ (‖x - toOSHilbert D Ψ‖ * ‖osVacuum D‖) * (‖osVacuum D‖ * ‖y‖) :=
          mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = ‖x - toOSHilbert D Ψ‖ * (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖) := by ring
    have h2 : ‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖ ≤ M := by
      dsimp [M]
      linarith [le_max_right (‖y‖) (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖)]
    have h3 : ‖x - toOSHilbert D Ψ‖ * (‖osVacuum D‖ * ‖osVacuum D‖ * ‖y‖) ≤
        (δ / M) * M :=
      mul_le_mul hΨ.le h2 (by positivity) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at h3
    exact le_trans h1 h3

theorem tendsto_inner_osContractionSemigroup_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (hcluster : OSTimeClusterDecomposition D)
    (x y : OSHilbert D) :
    Tendsto
      (fun τ : ℝ =>
        ⟪x, osContractionSemigroup D hcontr (max τ 0) (le_max_right τ 0) y⟫_ℂ)
      atTop
      (𝓝 (⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ)) := by
  refine tendsto_inner_completion_of_norm_le_one D
    (fun τ => osContractionSemigroup D hcontr (max τ 0) (le_max_right τ 0))
    (fun τ z => norm_osContractionSemigroup_le D hcontr (max τ 0) (le_max_right τ 0) z)
    (fun Ψ Φ => ?_) x y
  dsimp [osVacuum]
  rw [inner_toOSHilbert, inner_toOSHilbert]
  have h_eq : (fun t : ℝ =>
      ⟪toOSHilbert D Ψ,
        osContractionSemigroup D hcontr (max t 0) (le_max_right t 0) (toOSHilbert D Φ)⟫_ℂ) =
      fun t : ℝ => ⟪Ψ, osTimeShiftLM D (max t 0) (le_max_right t 0) Φ⟫_ℂ := by
    ext t
    rw [osContractionSemigroup_toOSHilbert, inner_toOSHilbert]
  rw [h_eq]
  exact tendsto_inner_osTimeShiftLM_atTop D hcluster Ψ Φ

theorem tendsto_inner_osSpatialTranslate_atTop
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong D a)
    (x y : OSHilbert D) :
    Tendsto
      (fun t : ℝ =>
        ⟪x, osSpatialTranslate D htrans (t • a) y⟫_ℂ)
      atTop
      (𝓝 (⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, y⟫_ℂ)) := by
  refine tendsto_inner_completion_of_norm_le_one D
    (fun t => osSpatialTranslate D htrans (t • a))
    (fun t z => (norm_osSpatialTranslate D htrans (t • a) z).le)
    (fun Ψ Φ => ?_) x y
  dsimp [osVacuum]
  rw [inner_toOSHilbert, inner_toOSHilbert]
  have h_eq : (fun t : ℝ =>
      ⟪toOSHilbert D Ψ, osSpatialTranslate D htrans (t • a) (toOSHilbert D Φ)⟫_ℂ) =
      fun t : ℝ => ⟪Ψ, osSpatialTranslateLM D (t • a) Φ⟫_ℂ := by
    ext t
    rw [osSpatialTranslate_toOSHilbert, inner_toOSHilbert]
  rw [h_eq]
  exact tendsto_inner_osSpatialTranslateLM_atTop D hcluster Ψ Φ

theorem osTimeShiftSubexponential_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcluster : OSTimeClusterDecomposition D) :
    OSTimeShiftSubexponential D := by
  intro τ hτ Ψ c hc r hr
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · obtain ⟨m, hm⟩ := exists_lt_mul_pow_two_pow hc hr ‖Ψ‖
    refine ⟨m, ?_⟩
    have h0 : osTimeShiftLM D ((2 : ℝ) ^ m * 0) (mul_nonneg (by positivity) le_rfl) Ψ = Ψ := by
      have h_eq : osTimeShiftLM D ((2 : ℝ) ^ m * 0) (mul_nonneg (by positivity) le_rfl) =
          osTimeShiftLM D 0 le_rfl := by congr 2; ring
      rw [h_eq, osTimeShiftLM_zero, LinearMap.id_apply]
    rwa [h0]
  · let L : ℂ := ⟪Ψ, osVacuumPre D⟫_ℂ * ⟪osVacuumPre D, Ψ⟫_ℂ
    have h_tendsto := tendsto_inner_osTimeShiftLM_atTop D hcluster Ψ Ψ
    have h_ev := (Metric.tendsto_nhds.mp h_tendsto) 1 zero_lt_one
    rw [Filter.eventually_atTop] at h_ev
    obtain ⟨S₀, hS₀⟩ := h_ev
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (S₀ / (2 * τ))
    obtain ⟨N₂, hN₂⟩ := exists_lt_mul_pow_two_pow hc hr (Real.sqrt (‖L‖ + 1))
    let m : ℕ := max N₁ N₂
    refine ⟨m, ?_⟩
    have hm1 : N₁ ≤ m := le_max_left N₁ N₂
    have hm2 : N₂ ≤ m := le_max_right N₁ N₂
    have h_sm : S₀ ≤ 2 * ((2 : ℝ) ^ m * τ) := by
      have h_lt : (N₁ : ℝ) < (2 : ℝ) ^ m := by
        calc (N₁ : ℝ)
          _ ≤ (m : ℝ) := by exact_mod_cast hm1
          _ < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h_div : S₀ < (N₁ : ℝ) * (2 * τ) := (div_lt_iff₀ (by positivity)).mp hN₁
      have h_le : (N₁ : ℝ) * (2 * τ) ≤ (2 : ℝ) ^ m * (2 * τ) :=
        mul_le_mul_of_nonneg_right h_lt.le (by positivity)
      linarith
    have h_dist := hS₀ (2 * ((2 : ℝ) ^ m * τ)) h_sm
    rw [dist_eq_norm] at h_dist
    have h_max : max (2 * ((2 : ℝ) ^ m * τ)) 0 = 2 * ((2 : ℝ) ^ m * τ) :=
      max_eq_left (by positivity)
    have h_norm_inner :
        ‖⟪Ψ, osTimeShiftLM D (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ⟫_ℂ‖ ≤ ‖L‖ + 1 := by
      have h_congr : osTimeShiftLM D (max (2 * ((2 : ℝ) ^ m * τ)) 0)
          (le_max_right (2 * ((2 : ℝ) ^ m * τ)) 0) Ψ =
          osTimeShiftLM D (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ := by
        congr 2
      rw [h_congr] at h_dist
      have h_tri := norm_add_le
        (⟪Ψ, osTimeShiftLM D (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ⟫_ℂ - L) L
      rw [sub_add_cancel] at h_tri
      linarith
    have h_sq : ‖osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ‖ ^ 2 ≤
        ‖L‖ + 1 := by
      have h_id : ‖osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ‖ ^ 2 =
          RCLike.re ⟪Ψ, osTimeShiftLM D (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ⟫_ℂ := by
        rw [← osTimeShiftLM_isSymmetric D htrans (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ Ψ]
        rw [inner_osTimeShiftLM_self_eq_norm_sq_half D htrans
          (2 * ((2 : ℝ) ^ m * τ)) (by positivity) Ψ]
        have h_half : osTimeShiftLM D (2 * ((2 : ℝ) ^ m * τ) / 2) (by positivity) Ψ =
            osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ := by
          congr 2
          ring
        rw [h_half]
        norm_cast
      rw [h_id]
      exact le_trans (RCLike.re_le_norm _) h_norm_inner
    have h_le_sqrt :
        ‖osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ‖ ≤
          Real.sqrt (‖L‖ + 1) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt h_sq
    have h_pow_mono : c * r ^ (2 ^ N₂) ≤ c * r ^ (2 ^ m) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact pow_le_pow_right₀ hr.le (Nat.pow_le_pow_right (by norm_num) hm2)
    exact lt_of_le_of_lt h_le_sqrt (lt_of_lt_of_le hN₂ h_pow_mono)

theorem osContractionCondition_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcluster : OSTimeClusterDecomposition D) :
    OSContractionCondition D :=
  osContractionCondition_of_subexponential D htrans
    (osTimeShiftSubexponential_of_timeCluster D htrans hcluster)

theorem eq_smul_osVacuum_of_osContractionSemigroup_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (hcluster : OSTimeClusterDecomposition D)
    {Ψ : OSHilbert D}
    (hfixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      osContractionSemigroup D hcontr τ hτ Ψ = Ψ) :
    Ψ = ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D := by
  have h_inner_eq : ∀ x : OSHilbert D,
      ⟪x, Ψ⟫_ℂ = ⟪x, ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D⟫_ℂ := by
    intro x
    have h_tendsto := tendsto_inner_osContractionSemigroup_atTop D hcontr hcluster x Ψ
    have h_const_fn : (fun τ : ℝ =>
        ⟪x, osContractionSemigroup D hcontr (max τ 0) (le_max_right τ 0) Ψ⟫_ℂ) =
        fun _ : ℝ => ⟪x, Ψ⟫_ℂ := by
      ext τ
      rw [hfixed (max τ 0) (le_max_right τ 0)]
    rw [h_const_fn] at h_tendsto
    have h_lim : ⟪x, Ψ⟫_ℂ = ⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, Ψ⟫_ℂ :=
      tendsto_nhds_unique tendsto_const_nhds h_tendsto
    rw [h_lim, inner_smul_right, mul_comm]
  have h_diff : ⟪Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D,
      Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D⟫_ℂ = 0 := by
    rw [inner_sub_right, h_inner_eq (Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h_diff)

theorem eq_zero_of_osContractionSemigroup_fixed_of_inner_osVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (hcluster : OSTimeClusterDecomposition D)
    {Ψ : OSHilbert D}
    (hfixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      osContractionSemigroup D hcontr τ hτ Ψ = Ψ)
    (horth : ⟪osVacuum D, Ψ⟫_ℂ = 0) :
    Ψ = 0 := by
  rw [eq_smul_osVacuum_of_osContractionSemigroup_fixed D hcontr hcluster hfixed,
      horth, zero_smul]

theorem eq_smul_osVacuum_of_osSpatialTranslate_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong D a)
    {Ψ : OSHilbert D}
    (hfixed : ∀ t : ℝ, osSpatialTranslate D htrans (t • a) Ψ = Ψ) :
    Ψ = ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D := by
  have h_inner_eq : ∀ x : OSHilbert D,
      ⟪x, Ψ⟫_ℂ = ⟪x, ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D⟫_ℂ := by
    intro x
    have h_tendsto := tendsto_inner_osSpatialTranslate_atTop D htrans hcluster x Ψ
    have h_const_fn : (fun t : ℝ =>
        ⟪x, osSpatialTranslate D htrans (t • a) Ψ⟫_ℂ) =
        fun _ : ℝ => ⟪x, Ψ⟫_ℂ := by
      ext t
      rw [hfixed t]
    rw [h_const_fn] at h_tendsto
    have h_lim : ⟪x, Ψ⟫_ℂ = ⟪x, osVacuum D⟫_ℂ * ⟪osVacuum D, Ψ⟫_ℂ :=
      tendsto_nhds_unique tendsto_const_nhds h_tendsto
    rw [h_lim, inner_smul_right, mul_comm]
  have h_diff : ⟪Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D,
      Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D⟫_ℂ = 0 := by
    rw [inner_sub_right, h_inner_eq (Ψ - ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h_diff)

theorem eq_zero_of_osSpatialTranslate_fixed_of_inner_osVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong D a)
    {Ψ : OSHilbert D}
    (hfixed : ∀ t : ℝ, osSpatialTranslate D htrans (t • a) Ψ = Ψ)
    (horth : ⟪osVacuum D, Ψ⟫_ℂ = 0) :
    Ψ = 0 := by
  rw [eq_smul_osVacuum_of_osSpatialTranslate_fixed D htrans hcluster hfixed,
      horth, zero_smul]

theorem tendsto_inner_osContractionSemigroup_eq_zero_of_inner_osVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (hcluster : OSTimeClusterDecomposition D)
    (x : OSHilbert D) {y : OSHilbert D} (horth : ⟪osVacuum D, y⟫_ℂ = 0) :
    Tendsto
      (fun τ : ℝ =>
        ⟪x, osContractionSemigroup D hcontr (max τ 0) (le_max_right τ 0) y⟫_ℂ)
      atTop (𝓝 0) := by
  have h := tendsto_inner_osContractionSemigroup_atTop D hcontr hcluster x y
  rwa [horth, mul_zero] at h

theorem tendsto_inner_osSpatialTranslate_eq_zero_of_inner_osVacuum_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong D a)
    (x : OSHilbert D) {y : OSHilbert D} (horth : ⟪osVacuum D, y⟫_ℂ = 0) :
    Tendsto
      (fun t : ℝ => ⟪x, osSpatialTranslate D htrans (t • a) y⟫_ℂ)
      atTop (𝓝 0) := by
  have h := tendsto_inner_osSpatialTranslate_atTop D htrans hcluster x y
  rwa [horth, mul_zero] at h

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def spatialTranslate (P : OSReconstructedWightman R S η 𝒮) (a : Fin 3 → ℝ) :
    P.Hilbert →L[ℂ] P.Hilbert :=
  osSpatialTranslate P.osData P.osAxioms.os1_translation a

def timeContraction (P : OSReconstructedWightman R S η 𝒮) (τ : ℝ) (hτ : 0 ≤ τ) :
    P.Hilbert →L[ℂ] P.Hilbert :=
  osContractionSemigroup P.osData P.contraction τ hτ

theorem norm_vacuum_of_normalized (P : OSReconstructedWightman R S η 𝒮)
    (hnorm : OSVacuumNormalized 𝒮) :
    ‖P.vacuum‖ = 1 :=
  norm_osVacuum_of_normalized P.osData hnorm

theorem vacuum_unique_of_timeCluster (P : OSReconstructedWightman R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition P.osData)
    {Ψ : P.Hilbert}
    (hfixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ), P.timeContraction τ hτ Ψ = Ψ) :
    Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum :=
  eq_smul_osVacuum_of_osContractionSemigroup_fixed P.osData P.contraction hcluster hfixed

theorem vacuum_unique_of_spatialCluster (P : OSReconstructedWightman R S η 𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong P.osData a)
    {Ψ : P.Hilbert}
    (hfixed : ∀ t : ℝ, P.spatialTranslate (t • a) Ψ = Ψ) :
    Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum :=
  eq_smul_osVacuum_of_osSpatialTranslate_fixed P.osData P.osAxioms.os1_translation hcluster hfixed

end OSReconstructedWightman

lemma mem_forward_tube_one (z : Fin 1 → Fin 4 → ℂ) : z ∈ forward_tube_n 1 := by
  intro i hi
  omega

lemma mem_orderedEuclidN_one (x : Fin 1 → Fin 4 → ℝ) : x ∈ orderedEuclidN 1 := by
  intro i hi
  omega

def diagShiftCLM (n : ℕ) : (Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi (fun _ : Fin n => ContinuousLinearMap.id ℂ (Fin 4 → ℂ))

@[simp]
lemma diagShiftCLM_apply (n : ℕ) (a : Fin 4 → ℂ) (i : Fin n) :
    diagShiftCLM n a i = a := rfl

lemma analyticOn_forward_tube_shift (n : ℕ) {f : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n)) (a : Fin 4 → ℂ) :
    AnalyticOn ℂ (fun z => f (fun i => z i + a)) (forward_tube_n n) := by
  have h_aff : AnalyticOn ℂ (fun z : Fin n → Fin 4 → ℂ => z + fun _ => a) (forward_tube_n n) :=
    ((ContinuousLinearMap.id ℂ (Fin n → Fin 4 → ℂ)).analyticOn (forward_tube_n n)).add
      analyticOn_const
  exact hf.comp h_aff (fun z hz => shift_mem_forward_tube_n hz a)

lemma analyticOn_univ_shift_param (n : ℕ) {f : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf : AnalyticOn ℂ f (forward_tube_n n))
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    AnalyticOn ℂ (fun a : Fin 4 → ℂ => f (fun i => z i + a)) Set.univ := by
  have h_aff : AnalyticOn ℂ (fun a : Fin 4 → ℂ => z + diagShiftCLM n a) Set.univ :=
    analyticOn_const.add ((diagShiftCLM n).analyticOn Set.univ)
  exact hf.comp h_aff (fun a _ => shift_mem_forward_tube_n hz a)

theorem analyticOn_univ_eq_of_eventuallyEq_wickEmbed
    {g₁ g₂ : (Fin 4 → ℂ) → ℂ}
    (hg₁ : AnalyticOn ℂ g₁ Set.univ) (hg₂ : AnalyticOn ℂ g₂ Set.univ)
    (x₀ : Fin 4 → ℝ)
    (h_ev : ∀ᶠ x in 𝓝 x₀, g₁ (wickEmbed x) = g₂ (wickEmbed x)) :
    ∀ a : Fin 4 → ℂ, g₁ a = g₂ a := by
  intro a
  let proj0 : (Fin 1 → Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) := ContinuousLinearMap.proj (0 : Fin 1)
  have hf₁ : AnalyticOn ℂ (fun w : Fin 1 → Fin 4 → ℂ => g₁ (proj0 w)) (forward_tube_n 1) :=
    hg₁.comp (proj0.analyticOn _) (fun _ _ => Set.mem_univ _)
  have hf₂ : AnalyticOn ℂ (fun w : Fin 1 → Fin 4 → ℂ => g₂ (proj0 w)) (forward_tube_n 1) :=
    hg₂.comp (proj0.analyticOn _) (fun _ _ => Set.mem_univ _)
  have h_cont : Continuous (fun y : Fin 1 → Fin 4 → ℝ => y 0) := continuous_apply 0
  have h_tendsto : Tendsto (fun y : Fin 1 → Fin 4 → ℝ => y 0) (𝓝 (fun _ => x₀)) (𝓝 x₀) :=
    h_cont.tendsto (fun _ => x₀)
  have h_ev1 : ∀ᶠ y : Fin 1 → Fin 4 → ℝ in 𝓝 (fun _ => x₀),
      g₁ (proj0 (wickEmbedN 1 y)) = g₂ (proj0 (wickEmbedN 1 y)) :=
    h_tendsto.eventually h_ev
  exact analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN 1 hf₁ hf₂
    (mem_orderedEuclidN_one (fun _ => x₀)) h_ev1 (mem_forward_tube_one (fun _ => a))

theorem analyticOn_univ_eq_of_wickEmbed_eq
    {g₁ g₂ : (Fin 4 → ℂ) → ℂ}
    (hg₁ : AnalyticOn ℂ g₁ Set.univ) (hg₂ : AnalyticOn ℂ g₂ Set.univ)
    (h_eq : ∀ x : Fin 4 → ℝ, g₁ (wickEmbed x) = g₂ (wickEmbed x)) :
    ∀ a : Fin 4 → ℂ, g₁ a = g₂ a :=
  analyticOn_univ_eq_of_eventuallyEq_wickEmbed hg₁ hg₂ 0
    (Filter.Eventually.of_forall h_eq)

lemma wickEmbedN_shift (n : ℕ) (x : Fin n → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    wickEmbedN n (fun i => x i + a) = fun i => wickEmbedN n x i + wickEmbed a := by
  ext i μ
  exact congrFun (wickEmbed_add (x i) a) μ

omit [Fintype ι] [DecidableEq ι] in
theorem tube_wickEmbed_shift_eq_of_posOrderedEuclidN_eq {W : WightmanFamily ι}
    (E : TubeExtension W) (n : ℕ) (α : Fin n → ι) (x_a : Fin 4 → ℝ)
    (h_shift : ∀ x ∈ posOrderedEuclidN n,
      schwingerFromTube E n α (fun i => x i + x_a) = schwingerFromTube E n α x)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    E.H n α (fun i => z i + wickEmbed x_a) = E.H n α z := by
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (analyticOn_forward_tube_shift n (E.analytic n α) (wickEmbed x_a))
    (E.analytic n α) (fun x hx => ?_) hz
  change E.H n α (fun i => wickEmbedN n x i + wickEmbed x_a) = schwingerFromTube E n α x
  rw [← wickEmbedN_shift n x x_a]
  exact h_shift x hx

omit [Fintype ι] [DecidableEq ι] in
theorem tubeTranslationInvariant_of_posOrdered_posTimeShift {W : WightmanFamily ι}
    (E : TubeExtension W)
    (h_pos : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → ∀ x_a : Fin 4 → ℝ, 0 < x_a 0 →
      schwingerFromTube E n α (fun i => x i + x_a) = schwingerFromTube E n α x) :
    TubeTranslationInvariant E := by
  intro n α z a hz
  have h_open : IsOpen {x_a : Fin 4 → ℝ | 0 < x_a 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h_mem : euclidTimeVec 1 ∈ {x_a : Fin 4 → ℝ | 0 < x_a 0} := by
    simp [euclidTimeVec]
  apply analyticOn_univ_eq_of_eventuallyEq_wickEmbed
    (analyticOn_univ_shift_param n (E.analytic n α) hz)
    (analyticOn_const (v := E.H n α z))
    (euclidTimeVec 1) _ a
  filter_upwards [h_open.mem_nhds h_mem] with x_a hx_a
  exact tube_wickEmbed_shift_eq_of_posOrderedEuclidN_eq E n α x_a
    (fun x hx => h_pos n α x hx x_a hx_a) z hz

omit [Fintype ι] [DecidableEq ι] in
theorem tubeTranslationInvariant_of_osTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : OSTranslationInvariant (schwingerFromTube E)) :
    TubeTranslationInvariant E :=
  tubeTranslationInvariant_of_posOrdered_posTimeShift E
    (fun n α x hx x_a _ =>
      htrans n α x (posOrderedEuclidN_subset_orderedEuclidN n hx) x_a)

omit [Fintype ι] [DecidableEq ι] in
theorem tubeTranslationInvariant_iff_osTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) :
    TubeTranslationInvariant E ↔ OSTranslationInvariant (schwingerFromTube E) :=
  ⟨schwingerFromTube_translation_invariant E,
   tubeTranslationInvariant_of_osTranslationInvariant E⟩

omit [Fintype ι] [DecidableEq ι] in
theorem tube_eq_sub_point_of_tubeTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (k : Fin n) :
    E.H n α z = E.H n α (fun i => z i - z k) := by
  have h := (htrans n α z (-z k) hz).symm
  simpa [sub_eq_add_neg] using h

omit [Fintype ι] [DecidableEq ι] in
theorem tube_onePoint_eq_zero_eval_of_tubeTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (α : Fin 1 → ι) (z : Fin 1 → Fin 4 → ℂ) :
    E.H 1 α z = E.H 1 α 0 := by
  have h := tube_eq_sub_point_of_tubeTranslationInvariant E htrans 1 α z
    (mem_forward_tube_one z) 0
  have h0 : (fun i : Fin 1 => z i - z 0) = 0 := by
    ext i μ
    fin_cases i
    simp
  rwa [h0] at h

omit [Fintype ι] [DecidableEq ι] in
theorem osTranslationInvariant_onePoint_eq_zero_eval {𝒮 : SchwingerFamily ι}
    (htrans : OSTranslationInvariant 𝒮)
    (α : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ) :
    𝒮 1 α x = 𝒮 1 α 0 := by
  have h := htrans 1 α x (mem_orderedEuclidN_one x) (-x 0)
  have h0 : (fun i : Fin 1 => x i + -x 0) = 0 := by
    ext i μ
    fin_cases i
    simp
  rw [h0] at h
  exact h.symm

theorem wightman_eq_zero_of_odd_fermion (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (hcov : TubeCovariant R E)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = 0 :=
  wightman_eq_zero_of_tube_eq_zero E n α
    (fun z hz => tube_eq_zero_of_odd_fermion R W E hcov hε n hn z hz α) f

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem osTranslationInvariant_schwingerFromTube (P : OSReconstructedWightman R S η 𝒮) :
    OSTranslationInvariant (schwingerFromTube P.E) := by
  intro n α x hx a
  have hxa : (fun i => x i + a) ∈ orderedEuclidN n :=
    shift_mem_orderedEuclidN n hx a
  rw [← P.schwinger_eq n α (fun i => x i + a) hxa,
      ← P.schwinger_eq n α x hx]
  exact P.osAxioms.os1_translation n α x hx a

theorem tube_translationInvariant (P : OSReconstructedWightman R S η 𝒮) :
    TubeTranslationInvariant P.E :=
  tubeTranslationInvariant_of_osTranslationInvariant P.E
    P.osTranslationInvariant_schwingerFromTube

theorem tube_H_shift (P : OSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    P.E.H n α (fun i => z i + a) = P.E.H n α z :=
  P.tube_translationInvariant n α z a hz

theorem tube_H_sub_point (P : OSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (k : Fin n) :
    P.E.H n α z = P.E.H n α (fun i => z i - z k) :=
  tube_eq_sub_point_of_tubeTranslationInvariant P.E P.tube_translationInvariant n α z hz k

theorem tube_onePoint_eq_zero_eval (P : OSReconstructedWightman R S η 𝒮)
    (α : Fin 1 → ι) (z : Fin 1 → Fin 4 → ℂ) :
    P.E.H 1 α z = P.E.H 1 α 0 :=
  tube_onePoint_eq_zero_eval_of_tubeTranslationInvariant P.E P.tube_translationInvariant α z

theorem tube_neg_rev_two (P : OSReconstructedWightman R S η 𝒮)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    P.E.H 2 α (-(z ∘ Fin.rev)) = P.E.H 2 α z :=
  tubeTranslationInvariant_neg_rev_two P.E P.tube_translationInvariant α z hz

lemma subsingleton_hasPTScalar [Subsingleton ι] (R : HolomorphicLorentzRep ι) (a : ι) :
    R.HasPTScalar (R.σ (-1, 1) a a) := by
  ext i j
  rw [Subsingleton.elim i a, Subsingleton.elim j a]
  simp

lemma subsingleton_sigma_pt_sq_eq_one [Subsingleton ι] (R : HolomorphicLorentzRep ι) (a : ι) :
    (R.σ (-1, 1) a a) ^ 2 = 1 := by
  have h := congrFun (congrFun (sigma_pt_mul_self R) a) a
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [Fintype.sum_subsingleton _ a] at h
  simpa [sq] using h

lemma subsingleton_hasDiagInvolutivePT [Subsingleton ι] (R : HolomorphicLorentzRep ι) :
    R.HasDiagInvolutivePT := by
  by_cases hne : Nonempty ι
  · rcases hne with ⟨a⟩
    exact (subsingleton_hasPTScalar R a).toHasDiagInvolutivePT
  · exact ⟨fun _ => 1, fun c => False.elim (hne ⟨c⟩), fun a _ => False.elim (hne ⟨a⟩)⟩

theorem fermion_tube_twoPoint_diag_eq_zero
    (P : OSReconstructedWightman R S (-1) 𝒮)
    (hpt : R.HasDiagInvolutivePT)
    (c : ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    P.E.H 2 (fun _ => c) z = 0 := by
  have h1 := P.tube_neg_rev_two (fun _ => c) z hz
  have h2 := tubePCT_two_diag_of_hasDiagInvolutivePT R hpt P.E P.tube_pct c z hz
  have h : P.E.H 2 (fun _ => c) z = (-1 : ℂ) * P.E.H 2 (fun _ => c) z := h1.symm.trans h2
  linear_combination (1 / 2 : ℂ) * h

theorem fermion_wightman_twoPoint_diag_eq_zero
    (P : OSReconstructedWightman R S (-1) 𝒮)
    (hpt : R.HasDiagInvolutivePT)
    (c : ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    P.W 2 (fun _ => c) f = 0 :=
  P.fermion_twoPoint_diag_wightman_eq_zero hpt c f

theorem wightman_eq_zero_of_odd_fermion (P : OSReconstructedWightman R S η 𝒮)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 :=
  _root_.QFT.wightman_eq_zero_of_odd_fermion R P.W P.E P.tube_covariant hε n hn α f

end OSReconstructedWightman

theorem osterwalder_schrader_grand_synthesis_theorem
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (P : OSReconstructedWightman R S η 𝒮) :
    TubeTranslationInvariant P.E ∧
    ComplexCovariant R P.E ∧
    WightmanPCT η R P.W ∧
    (∀ P' : OSReconstructedWightman R S η 𝒮, P'.W = P.W) ∧
    (∀ U₁ U₂ : SU2, P.spinorRot (U₁ * U₂) = (P.spinorRot U₁).comp (P.spinorRot U₂)) ∧
    (∀ U : SU2, P.spinorRot U P.vacuum = P.vacuum) ∧
    (∀ A : OSConfig ι, ⟪P.vacuum, osBasis P.osData A⟫_ℂ = 𝒮 A.1 A.2.1 A.2.2.val) ∧
    (OSTimeClusterDecomposition P.osData →
      ∀ Ψ : P.Hilbert, (∀ (τ : ℝ) (hτ : 0 ≤ τ), P.timeContraction τ hτ Ψ = Ψ) →
        Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum) :=
  ⟨P.tube_translationInvariant,
   P.complexCovariant,
   P.wightman_pct,
   fun P' => P'.wightman_unique_unconditional P,
   P.spinorRot_mul,
   P.spinorRot_vacuum,
   P.inner_vacuum_osBasis,
   fun hcluster _Ψ hfixed => P.vacuum_unique_of_timeCluster hcluster hfixed⟩

lemma orderedEuclidN_pos_of_zero_pos (j : ℕ) {y : Fin j → Fin 4 → ℝ}
    (hy : y ∈ orderedEuclidN j)
    (h0 : ∀ hj : 0 < j, 0 < y ⟨0, hj⟩ 0) :
    y ∈ posOrderedEuclidN j := by
  refine ⟨fun ⟨k, hk⟩ => ?_, hy⟩
  induction k with
  | zero => exact h0 hk
  | succ m ih =>
    have hm : m < j := Nat.lt_of_succ_lt hk
    exact lt_trans (ih hm) (hy ⟨m, hm⟩ hk)

lemma exists_timeShift_mem_posOrderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    ∃ τ : ℝ, (fun i => x i + euclidTimeVec τ) ∈ posOrderedEuclidN n := by
  by_cases hn : 0 < n
  · refine ⟨1 - x ⟨0, hn⟩ 0, orderedEuclidN_pos_of_zero_pos n
      (shift_mem_orderedEuclidN n hx (euclidTimeVec (1 - x ⟨0, hn⟩ 0))) (fun _ => ?_)⟩
    simp [euclidTimeVec]
  · refine ⟨0, orderedEuclidN_pos_of_zero_pos n
      (shift_mem_orderedEuclidN n hx (euclidTimeVec 0)) (fun h0 => (hn h0).elim)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma schwinger_eq_zero_of_posOrderedEuclidN_eq_zero {𝒮 : SchwingerFamily ι}
    (htrans : OSTranslationInvariant 𝒮) (n : ℕ) (α : Fin n → ι)
    (h_pos : ∀ x ∈ posOrderedEuclidN n, 𝒮 n α x = 0)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = 0 := by
  obtain ⟨τ, hτ⟩ := exists_timeShift_mem_posOrderedEuclidN n hx
  rw [← htrans n α x hx (euclidTimeVec τ)]
  exact h_pos _ hτ

def osSplitOneTimeShift (j : ℕ) (x : Fin (1 + j) → Fin 4 → ℝ) : ℝ :=
  if hj : 0 < j then
    -(x (Fin.castAdd j 0) 0 + x (Fin.natAdd 1 ⟨0, hj⟩) 0) / 2
  else
    -x (Fin.castAdd j 0) 0 - 1

def osSplitOneLeft (j : ℕ) (x : Fin (1 + j) → Fin 4 → ℝ) : Fin 1 → Fin 4 → ℝ :=
  fun _ => euclidTimeReflect (x (Fin.castAdd j 0) + euclidTimeVec (osSplitOneTimeShift j x))

def osSplitOneRight (j : ℕ) (x : Fin (1 + j) → Fin 4 → ℝ) : Fin j → Fin 4 → ℝ :=
  fun i => x (Fin.natAdd 1 i) + euclidTimeVec (osSplitOneTimeShift j x)

lemma osSplitOne_first_lt_second (j : ℕ) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) (hj : 0 < j) :
    x (Fin.castAdd j 0) 0 < x (Fin.natAdd 1 ⟨0, hj⟩) 0 := by
  have hlt : (Fin.castAdd j (0 : Fin 1)).val + 1 < 1 + j := by
    dsimp
    omega
  have h_eq : (⟨(Fin.castAdd j (0 : Fin 1)).val + 1, hlt⟩ : Fin (1 + j)) =
      Fin.natAdd 1 ⟨0, hj⟩ := by
    ext
    rfl
  simpa [h_eq] using hx (Fin.castAdd j 0) hlt

lemma osSplitOneLeft_mem_posOrderedEuclidN (j : ℕ) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) :
    osSplitOneLeft j x ∈ posOrderedEuclidN 1 := by
  refine ⟨fun _ => ?_, mem_orderedEuclidN_one _⟩
  simp only [osSplitOneLeft, euclidTimeReflect, Pi.add_apply, euclidTimeVec, ↓reduceIte]
  unfold osSplitOneTimeShift
  split_ifs with hj
  · have h01 := osSplitOne_first_lt_second j hx hj
    linarith
  · linarith

lemma osSplitOneRight_mem_posOrderedEuclidN (j : ℕ) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) :
    osSplitOneRight j x ∈ posOrderedEuclidN j := by
  refine orderedEuclidN_pos_of_zero_pos j (fun i hi => ?_) (fun hj => ?_)
  · simp only [osSplitOneRight, Pi.add_apply, euclidTimeVec, ↓reduceIte]
    have hlt : (Fin.natAdd 1 i).val + 1 < 1 + j := by
      dsimp
      omega
    have h_eq : (⟨(Fin.natAdd 1 i).val + 1, hlt⟩ : Fin (1 + j)) =
        Fin.natAdd 1 ⟨i.val + 1, hi⟩ := by
      ext
      rfl
    have h_step := hx (Fin.natAdd 1 i) hlt
    rw [h_eq] at h_step
    linarith
  · simp only [osSplitOneRight, Pi.add_apply, euclidTimeVec, ↓reduceIte]
    unfold osSplitOneTimeShift
    rw [dite_eq_left hj]
    have h01 := osSplitOne_first_lt_second j hx hj
    linarith

theorem osConcatPoint_osSplitOne (j : ℕ) (x : Fin (1 + j) → Fin 4 → ℝ) :
    osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x) =
      fun m => x m + euclidTimeVec (osSplitOneTimeShift j x) := by
  ext m μ
  by_cases hm : m.val < 1
  · have h_eq : m = Fin.castAdd j 0 := by
      ext
      dsimp
      omega
    rw [h_eq, osConcatPoint_castAdd]
    exact congrFun (euclidTimeReflect_involutive _) μ
  · have h_ge : 1 ≤ m.val := by omega
    have h_eq : m = Fin.natAdd 1 ⟨m.val - 1, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext
      dsimp
      omega
    rw [h_eq, osConcatPoint_natAdd]
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma osConcatIdx_one_left (j : ℕ) (α : Fin (1 + j) → ι) :
    osConcatIdx 1 j (fun _ => α (Fin.castAdd j 0)) (fun i => α (Fin.natAdd 1 i)) = α := by
  ext m
  by_cases hm : m.val < 1
  · have h_eq : m = Fin.castAdd j 0 := by
      ext
      dsimp
      omega
    rw [h_eq, osConcatIdx_castAdd]
  · have h_ge : 1 ≤ m.val := by omega
    have h_eq : m = Fin.natAdd 1 ⟨m.val - 1, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext
      dsimp
      omega
    rw [h_eq, osConcatIdx_natAdd]

omit [Fintype ι] [DecidableEq ι] in
def osSplitOneLeftConfig (j : ℕ) (c : ι) (x : Fin (1 + j) → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN (1 + j)) : OSConfig ι :=
  ⟨1, (fun _ => c, ⟨osSplitOneLeft j x, osSplitOneLeft_mem_posOrderedEuclidN j hx⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
def osSplitOneRightConfig (j : ℕ) (α : Fin (1 + j) → ι) (x : Fin (1 + j) → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN (1 + j)) : OSConfig ι :=
  ⟨j, (fun i => α (Fin.natAdd 1 i),
    ⟨osSplitOneRight j x, osSplitOneRight_mem_posOrderedEuclidN j hx⟩)⟩

theorem schwinger_one_add_eq_sum_osKernel
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (𝒮 : SchwingerFamily ι)
    (htrans : OSTranslationInvariant 𝒮)
    (j : ℕ) (α : Fin (1 + j) → ι) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) :
    𝒮 (1 + j) α x =
      ∑ c : ι, star (S.C (α (Fin.castAdd j 0)) c) *
        osKernel S 𝒮 (osSplitOneLeftConfig j c x hx) (osSplitOneRightConfig j α x hx) := by
  have h_kern : ∀ c : ι,
      osKernel S 𝒮 (osSplitOneLeftConfig j c x hx) (osSplitOneRightConfig j α x hx) =
        ∑ β : Fin 1 → ι, S.C c (β 0) *
          𝒮 (1 + j) (osConcatIdx 1 j β (fun i => α (Fin.natAdd 1 i)))
            (osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x)) := by
    intro c
    unfold osKernel osSplitOneLeftConfig osSplitOneRightConfig
    dsimp only
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Fin.prod_univ_one]
  simp_rw [h_kern, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_collapse : ∀ β : Fin 1 → ι,
      (∑ c : ι, star (S.C (α (Fin.castAdd j 0)) c) *
        (S.C c (β 0) *
          𝒮 (1 + j) (osConcatIdx 1 j β (fun i => α (Fin.natAdd 1 i)))
            (osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x)))) =
      (if (fun _ : Fin 1 => α (Fin.castAdd j 0)) = β then 1 else 0) *
        𝒮 (1 + j) (osConcatIdx 1 j β (fun i => α (Fin.natAdd 1 i)))
          (osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x)) := by
    intro β
    have h_assoc : ∀ c : ι,
        star (S.C (α (Fin.castAdd j 0)) c) *
          (S.C c (β 0) *
            𝒮 (1 + j) (osConcatIdx 1 j β (fun i => α (Fin.natAdd 1 i)))
              (osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x))) =
        (star (S.C (α (Fin.castAdd j 0)) c) * S.C c (β 0)) *
          𝒮 (1 + j) (osConcatIdx 1 j β (fun i => α (Fin.natAdd 1 i)))
            (osConcatPoint 1 j (osSplitOneLeft j x) (osSplitOneRight j x)) :=
      fun _ => (mul_assoc _ _ _).symm
    simp_rw [h_assoc, ← Finset.sum_mul]
    congr 1
    have h_unit := sum_prod_star_C_mul_C S 1 (fun _ : Fin 1 => α (Fin.castAdd j 0)) β
    simp only [Fin.prod_univ_one] at h_unit
    rw [← h_unit]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
      (fun γ : Fin 1 → ι => star (S.C (α (Fin.castAdd j 0)) (γ 0)) * S.C (γ 0) (β 0))
      (fun c : ι => star (S.C (α (Fin.castAdd j 0)) c) * S.C c (β 0))
      (fun _ => rfl)).symm
  simp_rw [h_collapse, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), osConcatIdx_one_left,
      osConcatPoint_osSplitOne]
  exact (htrans (1 + j) α x hx (euclidTimeVec (osSplitOneTimeShift j x))).symm

theorem schwinger_one_add_eq_sum_inner_osBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (j : ℕ) (α : Fin (1 + j) → ι) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) :
    D.𝒮 (1 + j) α x =
      ∑ c : ι, star (S.C (α (Fin.castAdd j 0)) c) *
        ⟪osBasisPre D (osSplitOneLeftConfig j c x hx),
          osBasisPre D (osSplitOneRightConfig j α x hx)⟫_ℂ := by
  simp_rw [inner_osBasisPre]
  exact schwinger_one_add_eq_sum_osKernel S D.𝒮 htrans j α hx

theorem schwinger_one_add_eq_sum_inner_osBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (j : ℕ) (α : Fin (1 + j) → ι) {x : Fin (1 + j) → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN (1 + j)) :
    D.𝒮 (1 + j) α x =
      ∑ c : ι, star (S.C (α (Fin.castAdd j 0)) c) *
        ⟪osBasis D (osSplitOneLeftConfig j c x hx),
          osBasis D (osSplitOneRightConfig j α x hx)⟫_ℂ := by
  simp_rw [inner_osBasis]
  exact schwinger_one_add_eq_sum_osKernel S D.𝒮 htrans j α hx

lemma norm_osBasisPre_eq_zero_of_osKernel_self_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {A : OSConfig ι}
    (hA : osKernel S D.𝒮 A A = 0) :
    ‖osBasisPre D A‖ = 0 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_osBasisPre, hA]
  simp

lemma inner_osBasisPre_eq_zero_of_osKernel_self_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {A : OSConfig ι}
    (hA : osKernel S D.𝒮 A A = 0) (Φ : OSPreHilbertSpace D) :
    ⟪osBasisPre D A, Φ⟫_ℂ = 0 := by
  have h_cs := osPreHilbert_cauchy_schwarz D (osBasisPre D A) Φ
  rw [norm_osBasisPre_eq_zero_of_osKernel_self_eq_zero D hA, zero_mul] at h_cs
  exact norm_le_zero_iff.mp h_cs

theorem osBasis_eq_zero_of_osKernel_self_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {A : OSConfig ι}
    (hA : osKernel S D.𝒮 A A = 0) :
    osBasis D A = 0 := by
  rw [← norm_eq_zero]
  dsimp [osBasis]
  rw [norm_toOSHilbert]
  exact norm_osBasisPre_eq_zero_of_osKernel_self_eq_zero D hA

theorem schwinger_one_add_eq_zero_of_component_onePoint_osKernel_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (α₀ : ι)
    (h1 : ∀ (c : ι) (y : posOrderedEuclidN 1),
      S.C α₀ c ≠ 0 → osKernel S D.𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ = 0)
    (j : ℕ) (α : Fin (1 + j) → ι) (hα₀ : α (Fin.castAdd j 0) = α₀)
    {x : Fin (1 + j) → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN (1 + j)) :
    D.𝒮 (1 + j) α x = 0 := by
  rw [schwinger_one_add_eq_sum_inner_osBasisPre D htrans j α hx]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  by_cases hc : S.C α₀ c = 0
  · rw [hα₀, hc, star_zero, zero_mul]
  · have h_zero : ⟪osBasisPre D (osSplitOneLeftConfig j c x hx),
        osBasisPre D (osSplitOneRightConfig j α x hx)⟫_ℂ = 0 :=
      inner_osBasisPre_eq_zero_of_osKernel_self_eq_zero D
        (h1 c ⟨osSplitOneLeft j x, osSplitOneLeft_mem_posOrderedEuclidN j hx⟩ hc)
        (osBasisPre D (osSplitOneRightConfig j α x hx))
    rw [h_zero, mul_zero]

theorem schwinger_eq_zero_of_onePoint_osKernel_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h1 : ∀ (c : ι) (y : posOrderedEuclidN 1),
      osKernel S D.𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    D.𝒮 n α x = 0 := by
  have hn_eq : 1 + (n - 1) = n := Nat.add_sub_of_le hn
  rw [← schwinger_congr_n D.𝒮 hn_eq α x]
  have hx' : x ∘ finCongr hn_eq ∈ orderedEuclidN (1 + (n - 1)) := by
    intro i hi
    have hi' : (finCongr hn_eq i).val + 1 < n := by
      dsimp [finCongr]
      omega
    exact hx (finCongr hn_eq i) hi'
  exact schwinger_one_add_eq_zero_of_component_onePoint_osKernel_eq_zero D htrans
    ((α ∘ finCongr hn_eq) (Fin.castAdd (n - 1) 0))
    (fun c y _ => h1 c y) (n - 1) (α ∘ finCongr hn_eq) rfl hx'

omit [Fintype ι] [DecidableEq ι] in
def osTwoPointMat (𝒮 : SchwingerFamily ι) (y : posOrderedEuclidN 1) : Matrix ι ι ℂ :=
  fun b c => 𝒮 2 (osConcatIdx 1 1 (fun _ => b) (fun _ => c)) (osConcatPoint 1 1 y.val y.val)

lemma osKernel_onePoint_eq_mul_osTwoPointMat
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (𝒮 : SchwingerFamily ι)
    (y : posOrderedEuclidN 1) (a c : ι) :
    osKernel S 𝒮 ⟨1, (fun _ => a, y)⟩ ⟨1, (fun _ => c, y)⟩ =
      (S.C * osTwoPointMat 𝒮 y) a c := by
  unfold osKernel osTwoPointMat
  dsimp only
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp only [Fin.prod_univ_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma osConcatIdx_one_one (b c : ι) :
    osConcatIdx 1 1 (fun _ => b) (fun _ => c) = twoPointIdx b c := by
  ext i
  fin_cases i <;> rfl

lemma osTwoPointMat_psd
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (y : posOrderedEuclidN 1) (u : ι → ℂ) :
    0 ≤ matrixSesq (S.C * osTwoPointMat D.𝒮 y) u u := by
  let Ψ : OSPreHilbertSpace D := ∑ a : ι, u a • osBasisPre D ⟨1, (fun _ => a, y)⟩
  have h_re : 0 ≤ (⟪Ψ, Ψ⟫_ℂ).re := D.positivity Ψ.toFinsupp
  have h_im : (⟪Ψ, Ψ⟫_ℂ).im = 0 := by
    have h_im_eq := congrArg Complex.im (inner_conj_symm Ψ Ψ)
    rw [Complex.conj_im] at h_im_eq
    linarith
  have h_nonneg : 0 ≤ ⟪Ψ, Ψ⟫_ℂ := Complex.nonneg_iff.mpr ⟨h_re, h_im.symm⟩
  have h_eq : ⟪Ψ, Ψ⟫_ℂ = matrixSesq (S.C * osTwoPointMat D.𝒮 y) u u := by
    dsimp only [Ψ]
    rw [sum_inner]
    unfold matrixSesq
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_smul_left, inner_smul_right,
      inner_osBasisPre D (⟨1, (fun _ => a, y)⟩ : OSConfig ι) (⟨1, (fun _ => c, y)⟩ : OSConfig ι),
      osKernel_onePoint_eq_mul_osTwoPointMat]
    simp only [Complex.star_def]
    ring
  rwa [h_eq] at h_nonneg

lemma osTwoPointMat_pct
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (y : posOrderedEuclidN 1) :
    osTwoPointMat 𝒮 y =
      η • (R.σ (-1, 1) * (osTwoPointMat 𝒮 y).transpose * (R.σ (-1, 1)).transpose) := by
  ext b c
  let x : Fin 2 → Fin 4 → ℝ := osConcatPoint 1 1 y.val y.val
  have hx : x ∈ orderedEuclidN 2 := osConcatPoint_mem_orderedEuclidN 1 1 y.property y.property
  have h_tr := osTranslationInvariant_neg_rev_two hOS.os1_translation (twoPointIdx b c) x hx
  have h_sym := hOS.os3_symmetry 2 (twoPointIdx b c) x hx
  rw [two_mul_two_sub_one_div_two, pow_one] at h_sym
  let e2 : (ι × ι) ≃ (Fin 2 → ι) :=
    { toFun := fun p => twoPointIdx p.1 p.2
      invFun := fun β => (β 0, β 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun β => by ext i; fin_cases i <;> rfl }
  have h_rhs :
      (∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (twoPointIdx b c i) (β i)) * 𝒮 2 (β ∘ Fin.rev) x) =
      (R.σ (-1, 1) * (osTwoPointMat 𝒮 y).transpose * (R.σ (-1, 1)).transpose) b c := by
    rw [← e2.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Fin.prod_univ_two]
    have h_rev : e2 (d₁, d₂) ∘ Fin.rev = osConcatIdx 1 1 (fun _ => d₂) (fun _ => d₁) := by
      ext i
      fin_cases i <;> rfl
    rw [h_rev]
    have he0 : e2 (d₁, d₂) 0 = d₁ := rfl
    have he1 : e2 (d₁, d₂) 1 = d₂ := rfl
    simp only [twoPointIdx_zero, twoPointIdx_one, he0, he1]
    have h_mat : osTwoPointMat 𝒮 y d₂ d₁ =
        𝒮 2 (osConcatIdx 1 1 (fun _ => d₂) (fun _ => d₁)) x := rfl
    rw [h_mat]
    ring
  have h_lhs : osTwoPointMat 𝒮 y b c =
      𝒮 2 (osConcatIdx 1 1 (fun _ => b) (fun _ => c)) x := rfl
  rw [h_lhs, osConcatIdx_one_one, ← h_tr, h_sym, h_rhs, Matrix.smul_apply, smul_eq_mul]

theorem osTwoPointMat_eq_zero_of_wrong_statistics
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (hε : R.HasSpinParity ε) (h_wrong : η ≠ ε)
    (y : posOrderedEuclidN 1) :
    osTwoPointMat 𝒮 y = 0 :=
  eq_zero_of_psd_pct_pair_ne_spinParity
    S.map_star_mul_self
    (sigma_pt_mul_self R)
    (S.mul_sigma_pt_eq_spinParity hε)
    hε.2
    (osTwoPointMat_pct hOS y)
    (osTwoPointMat_pct hOS y)
    (osTwoPointMat_psd hOS.toReflectionPositiveData y)
    (osTwoPointMat_psd hOS.toReflectionPositiveData y)
    h_wrong

theorem osAxioms_wrong_statistics_schwinger_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (hε : R.HasSpinParity ε) (h_wrong : η ≠ ε)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = 0 := by
  refine schwinger_eq_zero_of_onePoint_osKernel_eq_zero
    hOS.toReflectionPositiveData hOS.os1_translation (fun c y => ?_) n hn α hx
  change osKernel S 𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ = 0
  rw [osKernel_onePoint_eq_mul_osTwoPointMat S 𝒮 y c c,
    osTwoPointMat_eq_zero_of_wrong_statistics hOS hε h_wrong y,
    mul_zero, Matrix.zero_apply]

theorem osAxioms_spin_statistics
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) :
    η = ε := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, x, hx, hne⟩
  exact hne (osAxioms_wrong_statistics_schwinger_eq_zero hOS hε h_wrong n hn α hx)

theorem scalar_spin_statistics_of_spectrumCondition
    (W : WightmanFamily Unit) {η : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant trivialRep W)
    (hpos : Positivity trivialStarStructure W) (hloc : WeakLocality η W)
    (h_nondeg : ∃ β : Fin 2 → Unit, W 2 β ≠ 0) :
    η = 1 :=
  spin_statistics_of_spectrumCondition trivialStarStructure W hspec hP hpos
    trivialRep_spinParity hloc h_nondeg

theorem vector_spin_statistics_of_spectrumCondition
    (W : WightmanFamily (Fin 4)) {η : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant stdRep W)
    (hpos : Positivity stdStarStructure W) (hloc : WeakLocality η W)
    (h_nondeg : ∃ β : Fin 2 → Fin 4, W 2 β ≠ 0) :
    η = 1 :=
  spin_statistics_of_spectrumCondition stdStarStructure W hspec hP hpos
    stdRep_spinParity hloc h_nondeg

theorem dirac_spin_statistics_of_spectrumCondition
    (W : WightmanFamily (Fin 2 ⊕ Fin 2)) {η : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant diracRep W)
    (hpos : Positivity diracStarStructure W) (hloc : WeakLocality η W)
    (h_nondeg : ∃ β : Fin 2 → Fin 2 ⊕ Fin 2, W 2 β ≠ 0) :
    η = -1 :=
  spin_statistics_of_spectrumCondition diracStarStructure W hspec hP hpos
    diracRep_spinParity hloc h_nondeg

theorem spinorTensorBispinor_spin_statistics_of_spectrumCondition
    (m₁ m₂ : ℕ)
    (W : WightmanFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))) {η : ℂ}
    (hspec : SpectrumCondition W)
    (hP : PoincareCovariant
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂))) W)
    (hpos : Positivity (spinorTensorBispinorStarStructure m₁ m₂) W)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ β : Fin 2 → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)), W 2 β ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) :=
  spin_statistics_of_spectrumCondition (spinorTensorBispinorStarStructure m₁ m₂) W
    hspec hP hpos
    (directSumRep_spinParity (spinorTensorRep_spinParity m₁ m₂)
      (chiralSwapRep_spinParity (spinorTensorRep_spinParity m₁ m₂)))
    hloc h_nondeg

lemma osKernel_eq_zero_of_schwinger_eq_zero
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (𝒮 : SchwingerFamily ι)
    (A B : OSConfig ι)
    (hS : ∀ (γ : Fin (A.1 + B.1) → ι) (z : Fin (A.1 + B.1) → Fin 4 → ℝ),
      z ∈ orderedEuclidN (A.1 + B.1) → 𝒮 (A.1 + B.1) γ z = 0) :
    osKernel S 𝒮 A B = 0 := by
  unfold osKernel
  refine Finset.sum_eq_zero (fun β _ => ?_)
  rw [hS _ _ (osConcatPoint_mem_orderedEuclidN A.1 B.1 A.2.2.property B.2.2.property), mul_zero]

theorem schwinger_eq_zero_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    D.𝒮 n α x = 0 := by
  refine schwinger_eq_zero_of_onePoint_osKernel_eq_zero D htrans (fun c y => ?_) n hn α hx
  exact osKernel_eq_zero_of_schwinger_eq_zero S D.𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ h2

theorem schwinger_all_nPoint_eq_zero_iff_twoPoint_posOrdered_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = 0) ↔
    (∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ posOrderedEuclidN 2 → D.𝒮 2 β y = 0) := by
  constructor
  · intro hall β y hy
    exact hall 2 (by omega) β y (posOrderedEuclidN_subset_orderedEuclidN 2 hy)
  · intro h2_pos n hn α x hx
    refine schwinger_eq_zero_of_twoPoint_eq_zero D htrans (fun β y hy => ?_) n hn α hx
    exact schwinger_eq_zero_of_posOrderedEuclidN_eq_zero htrans 2 β (h2_pos β) hy

theorem osKernel_eq_zero_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (A B : OSConfig ι) (hAB : 1 ≤ A.1 + B.1) :
    osKernel S D.𝒮 A B = 0 :=
  osKernel_eq_zero_of_schwinger_eq_zero S D.𝒮 A B
    (fun γ _z hz => schwinger_eq_zero_of_twoPoint_eq_zero D htrans h2 (A.1 + B.1) hAB γ hz)

theorem osBasis_eq_zero_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (A : OSConfig ι) (hA : 1 ≤ A.1) :
    osBasis D A = 0 :=
  osBasis_eq_zero_of_osKernel_self_eq_zero D
    (osKernel_eq_zero_of_twoPoint_eq_zero D htrans h2 A A (by omega))

omit [Fintype ι] [DecidableEq ι] in
lemma osConfig_eq_osVacuumConfig_of_fst_eq_zero {A : OSConfig ι} (hA : A.1 = 0) :
    A = osVacuumConfig ι := by
  rcases A with ⟨n, α, x, hx⟩
  dsimp at hA
  subst hA
  unfold osVacuumConfig
  congr 1
  ext i
  · exact Fin.elim0 i
  · exact Fin.elim0 i

theorem toOSHilbert_eq_coeff_smul_osVacuum_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (Ψ : OSPreHilbertSpace D) :
    toOSHilbert D Ψ = (Ψ.toFinsupp (osVacuumConfig ι)) • osVacuum D := by
  classical
  conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
  rw [map_finsuppSum]
  unfold Finsupp.sum
  have h_term : ∀ A ∈ Ψ.toFinsupp.support,
      toOSHilbert D (Ψ.toFinsupp A • osBasisPre D A) =
        if A = osVacuumConfig ι then (Ψ.toFinsupp (osVacuumConfig ι)) • osVacuum D else 0 := by
    intro A _
    rw [(toOSHilbert D).map_smul]
    change Ψ.toFinsupp A • osBasis D A = _
    by_cases hA : A = osVacuumConfig ι
    · subst hA
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hA]
      have hA_pos : 1 ≤ A.1 := by
        by_contra hc
        have h0 : A.1 = 0 := by omega
        exact hA (osConfig_eq_osVacuumConfig_of_fst_eq_zero h0)
      rw [osBasis_eq_zero_of_twoPoint_eq_zero D htrans h2 A hA_pos, smul_zero]
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_smul]

theorem eq_smul_osVacuum_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hnorm : OSVacuumNormalized D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (Φ : OSHilbert D) :
    Φ = ⟪osVacuum D, Φ⟫_ℂ • osVacuum D := by
  induction Φ using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change toOSHilbert D Ψ = ⟪osVacuum D, toOSHilbert D Ψ⟫_ℂ • osVacuum D
    have hΨ := toOSHilbert_eq_coeff_smul_osVacuum_of_twoPoint_eq_zero D htrans h2 Ψ
    rw [hΨ, inner_smul_right, inner_osVacuum_self_of_normalized D hnorm, mul_one]

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem schwinger_eq_zero_of_twoPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = 0 :=
  _root_.QFT.schwinger_eq_zero_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
    h2 n hn α hx

theorem tube_eq_zero_of_twoPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) :
    ∀ w ∈ forward_tube_n n, P.E.H n α w = 0 := by
  intro w hw
  refine analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero n
    (P.E.analytic n α) (fun x hx => ?_) w hw
  have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
  change schwingerFromTube P.E n α x = 0
  rw [← P.schwinger_eq n α x hx']
  exact P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx'

theorem wightman_eq_zero_of_twoPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 :=
  wightman_eq_zero_of_tube_eq_zero P.E n α
    (fun w hw => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α w hw) f

theorem wrong_statistics_all_nPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_wrong : η ≠ ε) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 :=
    fun β _y hy => osAxioms_wrong_statistics_schwinger_eq_zero P.osAxioms hε h_wrong 2 (by omega)
      β hy
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

theorem spin_statistics_from_schwinger
    (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ),
      x ∈ orderedEuclidN 2 ∧ 𝒮 2 α x ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, x, hx, hne⟩
  exact osAxioms_spin_statistics P.osAxioms hε ⟨2, by omega, α, x, hx, hne⟩

theorem spin_statistics_of_any_schwinger_ne_zero
    (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) :
    η = ε :=
  osAxioms_spin_statistics P.osAxioms hε h_nondeg

theorem spin_statistics_of_any_wightman_ne_zero
    (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = ε := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  exact hf ((P.wrong_statistics_all_nPoint_eq_zero hε h_wrong).2.2.1 n hn α f)

theorem spin_statistics_of_twoPoint_ne_zero
    (P : OSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, f, hf⟩
  exact P.spin_statistics_of_any_wightman_ne_zero hε ⟨2, by omega, α, f, hf⟩

theorem spin_statistics_of_subsingleton_unconditional [Subsingleton ι]
    (P : OSReconstructedWightman R S η 𝒮) (hε : R.HasSpinParity 1)
    (h_nondeg : ∃ (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_twoPoint_ne_zero hε h_nondeg

theorem spin_statistics_of_subsingleton_any_wightman_ne_zero [Subsingleton ι]
    (P : OSReconstructedWightman R S η 𝒮) (hε : R.HasSpinParity 1)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_any_wightman_ne_zero hε h_nondeg

theorem subsingleton_fermion_all_nPoint_eq_zero [Subsingleton ι]
    (P : OSReconstructedWightman R S (-1) 𝒮) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 := by
    intro β y hy
    have hβ : β = fun _ => β 0 := by
      ext i
      exact Subsingleton.elim _ _
    rw [hβ, P.schwinger_eq 2 (fun _ => β 0) y hy]
    exact P.fermion_tube_twoPoint_diag_eq_zero (subsingleton_hasDiagInvolutivePT R) (β 0)
      (wickEmbedN 2 y) (wickEmbedN_mem_forward_tube_n 2 hy)
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

end OSReconstructedWightman

theorem scalar_os_spin_statistics_unconditional {η : ℂ} {𝒮 : SchwingerFamily Unit}
    (P : ScalarOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (α : Fin 2 → Unit) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_twoPoint_ne_zero trivialRep_spinParity h_nondeg

theorem scalar_os_spin_statistics_any_nPoint {η : ℂ} {𝒮 : SchwingerFamily Unit}
    (P : ScalarOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Unit)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_any_wightman_ne_zero trivialRep_spinParity h_nondeg

omit [Fintype ι] [DecidableEq ι] in
def TubeBoundaryInjective {W : WightmanFamily ι} (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι),
    (∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, W n α f = 0) →
    ∀ z ∈ forward_tube_n n, E.H n α z = 0

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_eq_zero_of_wightman_eq_zero {W : WightmanFamily ι}
    (n : ℕ) (α : Fin n → ι)
    (hW : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, W n α f = 0)
    (z : Fin n → Fin 4 → ℂ) :
    vladimirov_H W n α z = 0 :=
  hW (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))

theorem vladimirov_tubeBoundaryInjective (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    TubeBoundaryInjective (vladimirovTubeExtension R W hspec hP) :=
  fun n α hW z _ => vladimirov_H_eq_zero_of_wightman_eq_zero n α hW z

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_eq_zero_iff_tube_eq_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (hinj : TubeBoundaryInjective E)
    (n : ℕ) (α : Fin n → ι) :
    (∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, W n α f = 0) ↔
      (∀ z ∈ forward_tube_n n, E.H n α z = 0) :=
  ⟨hinj n α, fun hH f => wightman_eq_zero_of_tube_eq_zero E n α hH f⟩

omit [Fintype ι] [DecidableEq ι] in
theorem schwingerFromTube_eq_zero_of_wightman_eq_zero {W : WightmanFamily ι}
    (E : TubeExtension W) (hinj : TubeBoundaryInjective E)
    (n : ℕ) (α : Fin n → ι)
    (hW : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, W n α f = 0)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    schwingerFromTube E n α x = 0 :=
  hinj n α hW (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx)

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem all_nPoint_eq_zero_of_wightman_twoPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮) (hinj : TubeBoundaryInjective P.E)
    (hW2 : ∀ (β : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 β f = 0) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 := by
    intro β y hy
    rw [P.schwinger_eq 2 β y hy]
    exact schwingerFromTube_eq_zero_of_wightman_eq_zero P.E hinj 2 β (hW2 β) hy
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

theorem wightman_all_nPoint_eq_zero_iff_wightman_twoPoint_eq_zero
    (P : OSReconstructedWightman R S η 𝒮) (hinj : TubeBoundaryInjective P.E) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ↔
    (∀ (β : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 β f = 0) :=
  ⟨fun hall β f => hall 2 (by omega) β f,
   fun hW2 => (P.all_nPoint_eq_zero_of_wightman_twoPoint_eq_zero hinj hW2).2.2.1⟩

end OSReconstructedWightman

theorem vladimirovOSReconstruction_wightman_all_nPoint_eq_zero_iff_twoPoint_eq_zero
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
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
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      W n α f = 0) ↔
    (∀ (β : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 β f = 0) :=
  (vladimirovOSReconstruction R S W hspec hP hloc hpos hherm hrp hcontr ℰ)
    |>.wightman_all_nPoint_eq_zero_iff_wightman_twoPoint_eq_zero
      (vladimirov_tubeBoundaryInjective R W hspec hP)

def DiagonalStarStructure {R : HolomorphicLorentzRep ι} (S : StarStructure R) : Prop :=
  ∀ a b : ι, a ≠ b → S.C a b = 0

lemma diagonalStarStructure_of_C_eq_one {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (hC : S.C = 1) :
    DiagonalStarStructure S := by
  intro a b hab
  rw [hC, Matrix.one_apply_ne hab]

lemma diagonalStarStructure_trivialStarStructure :
    DiagonalStarStructure trivialStarStructure :=
  diagonalStarStructure_of_C_eq_one trivialStarStructure rfl

lemma diagonalStarStructure_stdStarStructure :
    DiagonalStarStructure stdStarStructure :=
  diagonalStarStructure_of_C_eq_one stdStarStructure rfl

lemma diagonalStarStructure_directSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    {S₁ : StarStructure R₁} {S₂ : StarStructure R₂}
    (h₁ : DiagonalStarStructure S₁) (h₂ : DiagonalStarStructure S₂) :
    DiagonalStarStructure (directSumStarStructure S₁ S₂) := by
  rintro (a₁ | a₂) (b₁ | b₂) hab
  · exact h₁ a₁ b₁ (fun h => hab (congrArg Sum.inl h))
  · rfl
  · rfl
  · exact h₂ a₂ b₂ (fun h => hab (congrArg Sum.inr h))

lemma diagonalStarStructure_tensorProd {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {R₁ : HolomorphicLorentzRep ι₁} {R₂ : HolomorphicLorentzRep ι₂}
    {S₁ : StarStructure R₁} {S₂ : StarStructure R₂}
    (h₁ : DiagonalStarStructure S₁) (h₂ : DiagonalStarStructure S₂) :
    DiagonalStarStructure (tensorProdStarStructure S₁ S₂) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
  change S₁.C a₁ b₁ * S₂.C a₂ b₂ = 0
  by_cases h : a₁ = b₁
  · have h' : a₂ ≠ b₂ := fun h2 => hab (Prod.ext h h2)
    rw [h₂ a₂ b₂ h', mul_zero]
  · rw [h₁ a₁ b₁ h, zero_mul]

lemma diagonalStarStructure_mul_star_self {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (hdiag : DiagonalStarStructure S) (c : ι) :
    S.C c c * star (S.C c c) = 1 := by
  have h := congrFun (congrFun S.involutive c) c
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply_eq] at h
  rw [← h]
  symm
  refine Finset.sum_eq_single c (fun b _ hbc => ?_) (fun hc => False.elim (hc (Finset.mem_univ c)))
  rw [hdiag c b (Ne.symm hbc), zero_mul]

lemma diagonalStarStructure_diag_ne_zero {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} (hdiag : DiagonalStarStructure S) (c : ι) :
    S.C c c ≠ 0 := by
  intro hc
  have h := diagonalStarStructure_mul_star_self hdiag c
  rw [hc, zero_mul] at h
  exact zero_ne_one h

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConcatIdx_one_one_const (c : ι) :
    osConcatIdx 1 1 (fun _ => c) (fun _ => c) = fun _ => c := by
  ext i
  dsimp [osConcatIdx]
  by_cases hi : i.val < 1
  · rw [fin_append_apply_lt _ _ i hi]
    rfl
  · rw [fin_append_apply_ge _ _ i (by omega)]

theorem osKernel_onePoint_self_of_diagonalStarStructure
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (hdiag : DiagonalStarStructure S) (𝒮 : SchwingerFamily ι)
    (c : ι) (y : posOrderedEuclidN 1) :
    osKernel S 𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ =
      S.C c c * 𝒮 2 (fun _ => c) (osConcatPoint 1 1 y.val y.val) := by
  unfold osKernel
  dsimp only
  refine (Finset.sum_eq_single (fun _ : Fin 1 => c) (fun β _ hβ => ?_)
    (fun hc => False.elim (hc (Finset.mem_univ _)))).trans ?_
  · have hβ0 : β 0 ≠ c := by
      intro h0
      apply hβ
      ext i
      fin_cases i
      exact h0
    rw [Fin.prod_univ_one, hdiag c (β 0) (Ne.symm hβ0), zero_mul]
  · rw [Fin.prod_univ_one, osConcatIdx_one_one_const]

theorem schwinger_one_add_eq_zero_of_diag_twoPoint_component_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S) (c : ι)
    (hc2 : ∀ y ∈ orderedEuclidN 2, D.𝒮 2 (fun _ => c) y = 0)
    (j : ℕ) (α : Fin (1 + j) → ι) (hα₀ : α (Fin.castAdd j 0) = c)
    {x : Fin (1 + j) → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN (1 + j)) :
    D.𝒮 (1 + j) α x = 0 := by
  refine schwinger_one_add_eq_zero_of_component_onePoint_osKernel_eq_zero D htrans c
    (fun b y hcb => ?_) j α hα₀ hx
  have hbc : c = b := by
    by_contra hne
    exact hcb (hdiag c b hne)
  subst hbc
  rw [osKernel_onePoint_self_of_diagonalStarStructure hdiag D.𝒮 c y,
      hc2 _ (osConcatPoint_mem_orderedEuclidN 1 1 y.property y.property), mul_zero]

theorem schwinger_eq_zero_of_diag_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S)
    (h2_diag : ∀ (c : ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 (fun _ => c) y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    D.𝒮 n α x = 0 := by
  refine schwinger_eq_zero_of_onePoint_osKernel_eq_zero D htrans (fun c y => ?_) n hn α hx
  rw [osKernel_onePoint_self_of_diagonalStarStructure hdiag D.𝒮 c y,
      h2_diag c _ (osConcatPoint_mem_orderedEuclidN 1 1 y.property y.property), mul_zero]

theorem schwinger_all_nPoint_eq_zero_iff_diag_twoPoint_posOrdered_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = 0) ↔
    (∀ (c : ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ posOrderedEuclidN 2 → D.𝒮 2 (fun _ => c) y = 0) := by
  constructor
  · intro hall c y hy
    exact hall 2 (by omega) (fun _ => c) y (posOrderedEuclidN_subset_orderedEuclidN 2 hy)
  · intro h2_pos n hn α x hx
    refine schwinger_eq_zero_of_diag_twoPoint_eq_zero D htrans hdiag (fun c y hy => ?_) n hn α hx
    exact schwinger_eq_zero_of_posOrderedEuclidN_eq_zero htrans 2 (fun _ => c) (h2_pos c) hy

omit [Fintype ι] [DecidableEq ι] in
theorem tube_twoPoint_diag_eq_zero_of_eta_ne_one {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E) (hη : η ≠ 1)
    (c : ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 (fun _ => c) z = 0 := by
  have h := tube_twoPoint_diag_eq_eta_mul E htrans hloc c z hz
  have h_sub : (1 - η) * E.H 2 (fun _ => c) z = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h_sub).resolve_left (sub_ne_zero.mpr hη.symm)

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem schwinger_twoPoint_diag_eq_zero_of_eta_ne_one
    (P : OSReconstructedWightman R S η 𝒮) (hpt : R.HasDiagInvolutivePT) (hη : η ≠ 1)
    (c : ι) {y : Fin 2 → Fin 4 → ℝ} (hy : y ∈ orderedEuclidN 2) :
    𝒮 2 (fun _ => c) y = 0 := by
  rw [P.schwinger_eq 2 (fun _ => c) y hy]
  have hz : wickEmbedN 2 y ∈ forward_tube_n 2 := wickEmbedN_mem_forward_tube_n 2 hy
  have h1 := P.tube_neg_rev_two (fun _ => c) (wickEmbedN 2 y) hz
  have h2 := tubePCT_two_diag_of_hasDiagInvolutivePT R hpt P.E P.tube_pct c (wickEmbedN 2 y) hz
  have h : (1 - η) * P.E.H 2 (fun _ => c) (wickEmbedN 2 y) = 0 := by
    linear_combination h1.symm.trans h2
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hη.symm)

theorem all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one
    (P : OSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hdiag : DiagonalStarStructure S) (hη : η ≠ 1) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 :=
    fun β _y hy => schwinger_eq_zero_of_diag_twoPoint_eq_zero P.osData
      P.osAxioms.os1_translation hdiag
      (fun c _z hz => P.schwinger_twoPoint_diag_eq_zero_of_eta_ne_one hpt hη c hz)
      2 (by omega) β hy
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

theorem spin_statistics_of_diagonalStarStructure_any_schwinger_ne_zero
    (P : OSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hdiag : DiagonalStarStructure S)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) :
    η = 1 := by
  by_contra hη
  rcases h_nondeg with ⟨n, hn, α, x, hx, hne⟩
  exact hne
    ((P.all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one hpt hdiag hη).1 n hn α x hx)

theorem spin_statistics_of_diagonalStarStructure_any_wightman_ne_zero
    (P : OSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hdiag : DiagonalStarStructure S)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 := by
  by_contra hη
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  exact hf
    ((P.all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one hpt hdiag hη).2.2.1 n hn α f)

end OSReconstructedWightman

theorem vector_os_spin_statistics_unconditional {η : ℂ} {𝒮 : SchwingerFamily (Fin 4)}
    (P : VectorOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (α : Fin 2 → Fin 4) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = 1 := by
  rcases h_nondeg with ⟨α, f, hf⟩
  exact P.spin_statistics_of_diagonalStarStructure_any_wightman_ne_zero
    stdRep_hasDiagInvolutivePT diagonalStarStructure_stdStarStructure ⟨2, by omega, α, f, hf⟩

theorem vector_os_spin_statistics_any_nPoint_unconditional {η : ℂ} {𝒮 : SchwingerFamily (Fin 4)}
    (P : VectorOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 4)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_diagonalStarStructure_any_wightman_ne_zero
    stdRep_hasDiagInvolutivePT diagonalStarStructure_stdStarStructure h_nondeg

theorem vector_os_fermion_all_nPoint_eq_zero {𝒮 : SchwingerFamily (Fin 4)}
    (P : VectorOSReconstructedWightman (-1) 𝒮) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → Fin 4) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → Fin 4) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → Fin 4) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) :=
  P.all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one
    stdRep_hasDiagInvolutivePT diagonalStarStructure_stdStarStructure (by norm_num)

lemma constOne_mem_posOrderedEuclidN {x₀ : Fin 4 → ℝ} (hx₀ : 0 < x₀ 0) :
    (fun _ : Fin 1 => x₀) ∈ posOrderedEuclidN 1 :=
  orderedEuclidN_pos_of_zero_pos 1 (mem_orderedEuclidN_one _) (fun _ => hx₀)

theorem osFieldPrependLM_osVacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    osFieldPrependLM D α₀ x₀ hx₀ (osVacuumPre D) =
      osBasisPre D ⟨1, (fun _ => α₀, ⟨fun _ => x₀, constOne_mem_posOrderedEuclidN hx₀⟩)⟩ := by
  unfold osFieldPrependLM osVacuumPre
  rw [osLiftConfigMap_osBasisPre]
  congr 1
  unfold osFieldPrependConfig osVacuumConfig
  congr 1
  ext i
  · fin_cases i
    rfl
  · fin_cases i
    rfl

theorem toOSHilbert_osFieldPrependLM_osVacuumPre_eq_zero_of_diag_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdiag : DiagonalStarStructure S) (c : ι)
    (hc2 : ∀ y ∈ orderedEuclidN 2, D.𝒮 2 (fun _ => c) y = 0)
    (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    toOSHilbert D (osFieldPrependLM D c x₀ hx₀ (osVacuumPre D)) = 0 := by
  rw [osFieldPrependLM_osVacuumPre]
  let y1 : posOrderedEuclidN 1 := ⟨fun _ => x₀, constOne_mem_posOrderedEuclidN hx₀⟩
  change osBasis D ⟨1, (fun _ => c, y1)⟩ = 0
  refine osBasis_eq_zero_of_osKernel_self_eq_zero D ?_
  rw [osKernel_onePoint_self_of_diagonalStarStructure hdiag D.𝒮 c y1,
      hc2 _ (osConcatPoint_mem_orderedEuclidN 1 1 y1.property y1.property), mul_zero]

theorem toOSHilbert_osFieldPrependLM_eq_zero_of_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → D.𝒮 2 β y = 0)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (Ψ : OSPreHilbertSpace D) :
    toOSHilbert D (osFieldPrependLM D α₀ x₀ hx₀ Ψ) = 0 := by
  classical
  conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
  rw [map_finsuppSum, map_finsuppSum]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero (fun A _ => ?_)
  dsimp only
  rw [LinearMap.map_smul, (toOSHilbert D).map_smul]
  unfold osFieldPrependLM
  rw [osLiftConfigMap_osBasisPre]
  change Ψ.toFinsupp A • osBasis D (osFieldPrependConfig α₀ x₀ hx₀ A) = 0
  have h_pos : 1 ≤ (osFieldPrependConfig α₀ x₀ hx₀ A).1 := by
    dsimp [osFieldPrependConfig]
    omega
  rw [osBasis_eq_zero_of_twoPoint_eq_zero D htrans h2 _ h_pos, smul_zero]

theorem inner_osVacuumPre_osFieldPrependLM_eq_zero_of_component_onePoint_osKernel_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (α₀ : ι)
    (h1 : ∀ (c : ι) (y : posOrderedEuclidN 1),
      S.C α₀ c ≠ 0 → osKernel S D.𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ = 0)
    (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (Ψ : OSPreHilbertSpace D) :
    ⟪osVacuumPre D, osFieldPrependLM D α₀ x₀ hx₀ Ψ⟫_ℂ = 0 := by
  classical
  conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
  rw [map_finsuppSum]
  unfold Finsupp.sum
  rw [inner_sum]
  refine Finset.sum_eq_zero (fun A _ => ?_)
  dsimp only
  rw [LinearMap.map_smul, inner_smul_right, inner_osVacuumPre_osFieldPrependLM_osBasisPre]
  have h_ord : osPrependPoint A.1 x₀ A.2.2.val ∈ orderedEuclidN (A.1 + 1) :=
    posOrderedEuclidN_subset_orderedEuclidN (A.1 + 1)
      (osPrependPoint_mem_posOrderedEuclidN A.1 hx₀ A.2.2.property)
  have h_eq : D.𝒮 (A.1 + 1) (Fin.cons α₀ A.2.1) (osPrependPoint A.1 x₀ A.2.2.val) = 0 := by
    rw [← schwinger_congr_n D.𝒮 (Nat.add_comm 1 A.1)]
    have h_ord' : osPrependPoint A.1 x₀ A.2.2.val ∘ finCongr (Nat.add_comm 1 A.1) ∈
        orderedEuclidN (1 + A.1) := by
      intro i hi
      have hi' : (finCongr (Nat.add_comm 1 A.1) i).val + 1 < A.1 + 1 := by
        dsimp [finCongr]
        omega
      exact h_ord (finCongr (Nat.add_comm 1 A.1) i) hi'
    exact schwinger_one_add_eq_zero_of_component_onePoint_osKernel_eq_zero D htrans α₀ h1 A.1
      (Fin.cons α₀ A.2.1 ∘ finCongr (Nat.add_comm 1 A.1)) rfl h_ord'
  rw [h_eq, mul_zero]


end

end QFT
