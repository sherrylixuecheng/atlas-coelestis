import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.ChiralDoubleStar

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

theorem schwinger_one_add_eq_zero_of_last_component_onePoint_osKernel_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S) (c : ι)
    (h1 : ∀ y : posOrderedEuclidN 1,
      osKernel S D.𝒮 ⟨1, (fun _ => c, y)⟩ ⟨1, (fun _ => c, y)⟩ = 0)
    (j : ℕ) (α : Fin (1 + j) → ι)
    (hα_last : α (Fin.rev (Fin.castAdd j 0)) = c)
    {x : Fin (1 + j) → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN (1 + j)) :
    D.𝒮 (1 + j) α x = 0 := by
  rw [← star_eq_zero, D.hermiticity (1 + j) α x hx]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  by_cases hβ : β (Fin.rev (Fin.castAdd j 0)) = c
  · have h_zero : D.𝒮 (1 + j) (β ∘ Fin.rev) (euclidTimeReflectRev (1 + j) x) = 0 := by
      refine schwinger_one_add_eq_zero_of_component_onePoint_osKernel_eq_zero D htrans c
        (fun b y hcb => ?_) j (β ∘ Fin.rev) hβ
        (euclidTimeReflectRev_mem_orderedEuclidN (1 + j) hx)
      have hbc : c = b := by
        by_contra hne
        exact hcb (hdiag c b hne)
      subst hbc
      exact h1 y
    rw [h_zero, mul_zero]
  · have h_prod : (∏ i : Fin (1 + j), S.C (α i) (β i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.rev (Fin.castAdd j 0))) ?_
      rw [hα_last]
      exact hdiag c (β (Fin.rev (Fin.castAdd j 0))) (Ne.symm hβ)
    rw [h_prod, zero_mul]

theorem schwinger_eq_zero_of_first_or_last_component_diag_twoPoint_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S) (c : ι)
    (hc2 : ∀ y ∈ orderedEuclidN 2, D.𝒮 2 (fun _ => c) y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι)
    (hα : α ⟨0, hn⟩ = c ∨ α (Fin.rev ⟨0, hn⟩) = c)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    D.𝒮 n α x = 0 := by
  have hn_eq : 1 + (n - 1) = n := Nat.add_sub_of_le hn
  rw [← schwinger_congr_n D.𝒮 hn_eq α x]
  have hx' : x ∘ finCongr hn_eq ∈ orderedEuclidN (1 + (n - 1)) := by
    intro i hi
    have hi' : (finCongr hn_eq i).val + 1 < n := by
      dsimp [finCongr]
      omega
    exact hx (finCongr hn_eq i) hi'
  rcases hα with h_first | h_last
  · refine schwinger_one_add_eq_zero_of_diag_twoPoint_component_eq_zero D htrans hdiag c hc2
      (n - 1) (α ∘ finCongr hn_eq) ?_ hx'
    exact h_first
  · refine schwinger_one_add_eq_zero_of_last_component_onePoint_osKernel_eq_zero D htrans hdiag c
      (fun y => ?_) (n - 1) (α ∘ finCongr hn_eq) ?_ hx'
    · rw [osKernel_onePoint_self_of_diagonalStarStructure hdiag D.𝒮 c y,
          hc2 _ (osConcatPoint_mem_orderedEuclidN 1 1 y.property y.property), mul_zero]
    · have h_idx : finCongr hn_eq (Fin.rev (Fin.castAdd (n - 1) 0)) = Fin.rev ⟨0, hn⟩ := by
        ext
        dsimp [finCongr, Fin.rev]
        omega
      change α (finCongr hn_eq (Fin.rev (Fin.castAdd (n - 1) 0))) = c
      rwa [h_idx]

def diagImagMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]

def diagImagSL2C : SL2C :=
  ⟨diagImagMatrix, by
    unfold diagImagMatrix
    rw [Matrix.det_fin_two_of]
    simp⟩

@[simp]
lemma diagImagSL2C_val : diagImagSL2C.1 = diagImagMatrix := rfl

def symplecticMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

def symplecticSL2C : SL2C :=
  ⟨symplecticMatrix, by
    unfold symplecticMatrix
    rw [Matrix.det_fin_two_of]
    ring⟩

@[simp]
lemma symplecticSL2C_val : symplecticSL2C.1 = symplecticMatrix := rfl

def finTwoFunEquiv (α : Type*) : (Fin 2 → α) ≃ (α × α) where
  toFun β := (β 0, β 1)
  invFun p := ![p.1, p.2]
  left_inv β := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma finTwo_eq_vecCons (β : Fin 2 → ι) :
    β = ![β 0, β 1] := by
  ext i
  fin_cases i <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma finTwo_comp_rev_vecCons (a b : ι) :
    (![a, b] : Fin 2 → ι) ∘ Fin.rev = ![b, a] := by
  ext i
  fin_cases i <;> rfl

omit [DecidableEq ι] in
lemma sum_fin_two_fun (F : (Fin 2 → ι) → ℂ) :
    (∑ β : Fin 2 → ι, F β) = ∑ a : ι, ∑ b : ι, F ![a, b] :=
  ((finTwoFunEquiv ι).symm.sum_comp F).symm.trans (Fintype.sum_prod_type _)

theorem finTwo_antisymm_of_diagImag_symplectic
    (F : (Fin 2 → Fin 2) → ℂ)
    (h_diag : ∀ α : Fin 2 → Fin 2,
      F α = ∑ β : Fin 2 → Fin 2, (∏ i : Fin 2, diagImagMatrix (α i) (β i)) * F β)
    (h_symp : ∀ α : Fin 2 → Fin 2,
      F α = ∑ β : Fin 2 → Fin 2, (∏ i : Fin 2, symplecticMatrix (α i) (β i)) * F β)
    (α : Fin 2 → Fin 2) :
    F α = (-1 : ℂ) * F (α ∘ Fin.rev) := by
  have h00 : F ![0, 0] = 0 := by
    have h := h_diag ![0, 0]
    rw [sum_fin_two_fun, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, diagImagMatrix, Matrix.of_apply, mul_zero,
      zero_mul, add_zero, Complex.I_mul_I] at h
    linear_combination (1 / 2 : ℂ) * h
  have h11 : F ![1, 1] = 0 := by
    have h := h_diag ![1, 1]
    rw [sum_fin_two_fun, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, diagImagMatrix, Matrix.of_apply, mul_zero,
      zero_mul, add_zero, zero_add, neg_mul_neg, Complex.I_mul_I] at h
    linear_combination (1 / 2 : ℂ) * h
  have h01 : F ![0, 1] = -F ![1, 0] := by
    have h := h_symp ![0, 1]
    rw [sum_fin_two_fun, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, symplecticMatrix, Matrix.of_apply,
      zero_mul, add_zero, zero_add, neg_one_mul] at h
    linear_combination h
  rw [finTwo_eq_vecCons α, finTwo_comp_rev_vecCons]
  generalize α 0 = a
  generalize α 1 = b
  fin_cases a <;> fin_cases b
  · change F ![0, 0] = -1 * F ![0, 0]; rw [h00]; ring
  · change F ![0, 1] = -1 * F ![1, 0]; rw [h01]; ring
  · change F ![1, 0] = -1 * F ![0, 1]; rw [h01]; ring
  · change F ![1, 1] = -1 * F ![1, 1]; rw [h11]; ring

theorem vladimirov_H_zero_twoPointIndexExchange_leftWeylRep
    (W : WightmanFamily (Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant leftWeylRep W)
    (α : Fin 2 → Fin 2) :
    vladimirov_H W 2 α 0 = (-1 : ℂ) * vladimirov_H W 2 (α ∘ Fin.rev) 0 := by
  refine finTwo_antisymm_of_diagImag_symplectic (fun β => vladimirov_H W 2 β 0)
    (fun β => ?_) (fun β => ?_) α
  · exact vladimirov_H_zero_complexCovariant leftWeylRep W hspec hP 2 diagImagSL2C 1 β
  · exact vladimirov_H_zero_complexCovariant leftWeylRep W hspec hP 2 symplecticSL2C 1 β

theorem vladimirov_H_zero_twoPointIndexExchange_rightWeylRep
    (W : WightmanFamily (Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant rightWeylRep W)
    (α : Fin 2 → Fin 2) :
    vladimirov_H W 2 α 0 = (-1 : ℂ) * vladimirov_H W 2 (α ∘ Fin.rev) 0 := by
  refine finTwo_antisymm_of_diagImag_symplectic (fun β => vladimirov_H W 2 β 0)
    (fun β => ?_) (fun β => ?_) α
  · exact vladimirov_H_zero_complexCovariant rightWeylRep W hspec hP 2 1 diagImagSL2C β
  · exact vladimirov_H_zero_complexCovariant rightWeylRep W hspec hP 2 1 symplecticSL2C β

lemma sum_directSumRep_inl_two {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂)
    (A B : SL2C) (F : (Fin 2 → ι₁ ⊕ ι₂) → ℂ) (α : Fin 2 → ι₁) :
    (∑ β : Fin 2 → ι₁ ⊕ ι₂,
      (∏ i : Fin 2, (directSumRep R₁ R₂).σ (A, B) (Sum.inl (α i)) (β i)) * F β) =
    ∑ β : Fin 2 → ι₁,
      (∏ i : Fin 2, R₁.σ (A, B) (α i) (β i)) * F (Sum.inl ∘ β) := by
  rw [sum_fin_two_fun (ι := ι₁ ⊕ ι₂), sum_fin_two_fun (ι := ι₁)]
  simp only [Fintype.sum_sum_type, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h_zero : ∀ x : ι₁, ∀ y : ι₂,
      (directSumRep R₁ R₂).σ (A, B) (Sum.inl x) (Sum.inr y) = 0 := fun _ _ => rfl
  have h_inl : ∀ x y : ι₁,
      (directSumRep R₁ R₂).σ (A, B) (Sum.inl x) (Sum.inl y) = R₁.σ (A, B) x y := fun _ _ => rfl
  simp only [h_zero, h_inl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₁ _ => ?_))
  congr 1
  congr 1
  ext i
  fin_cases i <;> rfl

lemma sum_directSumRep_inr_two {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂)
    (A B : SL2C) (F : (Fin 2 → ι₁ ⊕ ι₂) → ℂ) (α : Fin 2 → ι₂) :
    (∑ β : Fin 2 → ι₁ ⊕ ι₂,
      (∏ i : Fin 2, (directSumRep R₁ R₂).σ (A, B) (Sum.inr (α i)) (β i)) * F β) =
    ∑ β : Fin 2 → ι₂,
      (∏ i : Fin 2, R₂.σ (A, B) (α i) (β i)) * F (Sum.inr ∘ β) := by
  rw [sum_fin_two_fun (ι := ι₁ ⊕ ι₂), sum_fin_two_fun (ι := ι₂)]
  simp only [Fintype.sum_sum_type, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h_zero : ∀ x : ι₂, ∀ y : ι₁,
      (directSumRep R₁ R₂).σ (A, B) (Sum.inr x) (Sum.inl y) = 0 := fun _ _ => rfl
  have h_inr : ∀ x y : ι₂,
      (directSumRep R₁ R₂).σ (A, B) (Sum.inr x) (Sum.inr y) = R₂.σ (A, B) x y := fun _ _ => rfl
  simp only [h_zero, h_inr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₁ _ => ?_))
  congr 1
  congr 1
  ext i
  fin_cases i <;> rfl

theorem vladimirov_H_zero_diracRep_inl_inr_eq_zero
    (W : WightmanFamily (Fin 2 ⊕ Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant diracRep W)
    (a b : Fin 2) :
    vladimirov_H W 2 ![Sum.inl a, Sum.inr b] 0 = 0 := by
  have h_cov := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2 (-1) 1
    ![Sum.inl a, Sum.inr b]
  have h_prod : ∀ β : Fin 2 → Fin 2 ⊕ Fin 2,
      (∏ i : Fin 2, diracRep.σ (-1, 1) (![Sum.inl a, Sum.inr b] i) (β i)) =
        if β = ![Sum.inl a, Sum.inr b] then -1 else 0 := by
    intro β
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : diracRep.σ (-1, 1) (Sum.inl a) (β 0) =
        if β 0 = Sum.inl a then -1 else 0 := by
      rcases hβ0 : β 0 with x | x
      · change (-1 : SL2C).1 a x = if Sum.inl x = Sum.inl a then -1 else 0
        by_cases hax : x = a
        · subst hax; simp
        · have hne : a ≠ x := Ne.symm hax
          simp [hax, Matrix.one_apply_ne hne]
      · simp [diracRep, directSumRep]
    have h1 : diracRep.σ (-1, 1) (Sum.inr b) (β 1) =
        if β 1 = Sum.inr b then 1 else 0 := by
      rcases hβ1 : β 1 with y | y
      · simp [diracRep, directSumRep]
      · change (1 : SL2C).1 b y = if Sum.inr y = Sum.inr b then 1 else 0
        by_cases hby : y = b
        · subst hby; simp
        · have hne : b ≠ y := Ne.symm hby
          simp [hby, Matrix.one_apply_ne hne]
    rw [h0, h1]
    by_cases hβ : β = ![Sum.inl a, Sum.inr b]
    · subst hβ; simp
    · rw [ite_eq_right hβ]
      by_cases h0' : β 0 = Sum.inl a
      · have h1' : β 1 ≠ Sum.inr b := by
          intro hc
          apply hβ
          rw [finTwo_eq_vecCons β, h0', hc]
        simp [h0', h1']
      · simp [h0']
  simp_rw [h_prod, ite_mul, neg_one_mul, zero_mul] at h_cov
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at h_cov
  linear_combination (1 / 2 : ℂ) * h_cov

theorem vladimirov_H_zero_diracRep_inr_inl_eq_zero
    (W : WightmanFamily (Fin 2 ⊕ Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant diracRep W)
    (a b : Fin 2) :
    vladimirov_H W 2 ![Sum.inr a, Sum.inl b] 0 = 0 := by
  have h_cov := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2 (-1) 1
    ![Sum.inr a, Sum.inl b]
  have h_prod : ∀ β : Fin 2 → Fin 2 ⊕ Fin 2,
      (∏ i : Fin 2, diracRep.σ (-1, 1) (![Sum.inr a, Sum.inl b] i) (β i)) =
        if β = ![Sum.inr a, Sum.inl b] then -1 else 0 := by
    intro β
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : diracRep.σ (-1, 1) (Sum.inr a) (β 0) =
        if β 0 = Sum.inr a then 1 else 0 := by
      rcases hβ0 : β 0 with x | x
      · simp [diracRep, directSumRep]
      · change (1 : SL2C).1 a x = if Sum.inr x = Sum.inr a then 1 else 0
        by_cases hax : x = a
        · subst hax; simp
        · have hne : a ≠ x := Ne.symm hax
          simp [hax, Matrix.one_apply_ne hne]
    have h1 : diracRep.σ (-1, 1) (Sum.inl b) (β 1) =
        if β 1 = Sum.inl b then -1 else 0 := by
      rcases hβ1 : β 1 with y | y
      · change (-1 : SL2C).1 b y = if Sum.inl y = Sum.inl b then -1 else 0
        by_cases hby : y = b
        · subst hby; simp
        · have hne : b ≠ y := Ne.symm hby
          simp [hby, Matrix.one_apply_ne hne]
      · simp [diracRep, directSumRep]
    rw [h0, h1]
    by_cases hβ : β = ![Sum.inr a, Sum.inl b]
    · subst hβ; simp
    · rw [ite_eq_right hβ]
      by_cases h0' : β 0 = Sum.inr a
      · have h1' : β 1 ≠ Sum.inl b := by
          intro hc
          apply hβ
          rw [finTwo_eq_vecCons β, h0', hc]
        simp [h0', h1']
      · simp [h0']
  simp_rw [h_prod, ite_mul, neg_one_mul, zero_mul] at h_cov
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at h_cov
  linear_combination (1 / 2 : ℂ) * h_cov

theorem vladimirov_H_zero_twoPointIndexExchange_diracRep
    (W : WightmanFamily (Fin 2 ⊕ Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant diracRep W)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    vladimirov_H W 2 α 0 = (-1 : ℂ) * vladimirov_H W 2 (α ∘ Fin.rev) 0 := by
  have h_inl : ∀ γ : Fin 2 → Fin 2,
      vladimirov_H W 2 (Sum.inl ∘ γ) 0 =
        (-1 : ℂ) * vladimirov_H W 2 (Sum.inl ∘ (γ ∘ Fin.rev)) 0 := by
    refine finTwo_antisymm_of_diagImag_symplectic (fun γ => vladimirov_H W 2 (Sum.inl ∘ γ) 0)
      (fun γ => ?_) (fun γ => ?_)
    · have h := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2
        diagImagSL2C 1 (Sum.inl ∘ γ)
      rw [h]
      exact sum_directSumRep_inl_two leftWeylRep rightWeylRep diagImagSL2C 1
        (fun β => vladimirov_H W 2 β 0) γ
    · have h := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2
        symplecticSL2C 1 (Sum.inl ∘ γ)
      rw [h]
      exact sum_directSumRep_inl_two leftWeylRep rightWeylRep symplecticSL2C 1
        (fun β => vladimirov_H W 2 β 0) γ
  have h_inr : ∀ γ : Fin 2 → Fin 2,
      vladimirov_H W 2 (Sum.inr ∘ γ) 0 =
        (-1 : ℂ) * vladimirov_H W 2 (Sum.inr ∘ (γ ∘ Fin.rev)) 0 := by
    refine finTwo_antisymm_of_diagImag_symplectic (fun γ => vladimirov_H W 2 (Sum.inr ∘ γ) 0)
      (fun γ => ?_) (fun γ => ?_)
    · have h := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2
        1 diagImagSL2C (Sum.inr ∘ γ)
      rw [h]
      exact sum_directSumRep_inr_two leftWeylRep rightWeylRep 1 diagImagSL2C
        (fun β => vladimirov_H W 2 β 0) γ
    · have h := vladimirov_H_zero_complexCovariant diracRep W hspec hP 2
        1 symplecticSL2C (Sum.inr ∘ γ)
      rw [h]
      exact sum_directSumRep_inr_two leftWeylRep rightWeylRep 1 symplecticSL2C
        (fun β => vladimirov_H W 2 β 0) γ
  rw [finTwo_eq_vecCons α, finTwo_comp_rev_vecCons]
  rcases h0 : α 0 with a | a <;> rcases h1 : α 1 with b | b
  · have h := h_inl ![a, b]
    have h_l : ((Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) ∘ (![a, b] : Fin 2 → Fin 2)) =
        ![Sum.inl a, Sum.inl b] := by
      ext i; fin_cases i <;> rfl
    have h_r : ((Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) ∘
        ((![a, b] : Fin 2 → Fin 2) ∘ Fin.rev)) = ![Sum.inl b, Sum.inl a] := by
      ext i; fin_cases i <;> rfl
    rwa [h_l, h_r] at h
  · rw [vladimirov_H_zero_diracRep_inl_inr_eq_zero W hspec hP a b,
        vladimirov_H_zero_diracRep_inr_inl_eq_zero W hspec hP b a, mul_zero]
  · rw [vladimirov_H_zero_diracRep_inr_inl_eq_zero W hspec hP a b,
        vladimirov_H_zero_diracRep_inl_inr_eq_zero W hspec hP b a, mul_zero]
  · have h := h_inr ![a, b]
    have h_l : ((Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) ∘ (![a, b] : Fin 2 → Fin 2)) =
        ![Sum.inr a, Sum.inr b] := by
      ext i; fin_cases i <;> rfl
    have h_r : ((Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) ∘
        ((![a, b] : Fin 2 → Fin 2) ∘ Fin.rev)) = ![Sum.inr b, Sum.inr a] := by
      ext i; fin_cases i <;> rfl
    rwa [h_l, h_r] at h

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_twoPointIndexExchange_of_vladimirov_H_zero
    {W : WightmanFamily ι} {ε : ℂ} (hspec : ZeroMomentumSpectrumCondition W)
    (h_exch : ∀ α : Fin 2 → ι, vladimirov_H W 2 α 0 = ε * vladimirov_H W 2 (α ∘ Fin.rev) 0)
    (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    W 2 α f = ε * W 2 (α ∘ Fin.rev) f := by
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec 2 α f,
      W_n_eq_vladimirov_H_zero_mul_integral hspec 2 (α ∘ Fin.rev) f,
      h_exch α, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange
    {W : WightmanFamily ι} {η ε : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hloc : WeakLocality η W)
    (h_exch : ∀ α : Fin 2 → ι, vladimirov_H W 2 α 0 = ε * vladimirov_H W 2 (α ∘ Fin.rev) 0)
    (h_nondeg : ∃ (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, f, hf⟩
  have hH_ne : vladimirov_H W 2 α 0 ≠ 0 := by
    intro h0
    apply hf
    rw [W_n_eq_vladimirov_H_zero_mul_integral hspec 2 α f, h0, zero_mul]
  have h_loc := vladimirov_H_zero_weakLocality hspec hloc 2 (α ∘ Fin.rev)
  rw [two_mul_two_sub_one_div_two, pow_one] at h_loc
  have h_rev : (α ∘ Fin.rev) ∘ Fin.rev = α := by
    ext i; simp [Fin.rev_rev]
  rw [h_rev] at h_loc
  have h_sp := h_exch (α ∘ Fin.rev)
  rw [h_rev] at h_sp
  exact mul_right_cancel₀ hH_ne (h_loc.symm.trans h_sp)

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_twoPoint_eq_zero_of_vladimirov_H_zero_twoPointIndexExchange
    {W : WightmanFamily ι} {η ε : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hloc : WeakLocality η W)
    (h_exch : ∀ α : Fin 2 → ι, vladimirov_H W 2 α 0 = ε * vladimirov_H W 2 (α ∘ Fin.rev) 0)
    (h_wrong : η ≠ ε)
    (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    W 2 α f = 0 := by
  by_contra h_ne
  exact h_wrong
    (spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc h_exch ⟨α, f, h_ne⟩)

theorem leftWeyl_wightman_spin_statistics_unconditional
    (W : WightmanFamily (Fin 2)) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant leftWeylRep W)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2)
      (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = -1 :=
  spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc
    (vladimirov_H_zero_twoPointIndexExchange_leftWeylRep W hspec hP) h_nondeg

theorem rightWeyl_wightman_spin_statistics_unconditional
    (W : WightmanFamily (Fin 2)) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant rightWeylRep W)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2)
      (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = -1 :=
  spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc
    (vladimirov_H_zero_twoPointIndexExchange_rightWeylRep W hspec hP) h_nondeg

theorem dirac_wightman_spin_statistics_unconditional
    (W : WightmanFamily (Fin 2 ⊕ Fin 2)) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant diracRep W)
    (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2 ⊕ Fin 2)
      (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 α f ≠ 0) :
    η = -1 :=
  spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc
    (vladimirov_H_zero_twoPointIndexExchange_diracRep W hspec hP) h_nondeg

theorem dirac_os_spin_statistics_unconditional
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2 ⊕ Fin 2)
      (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = -1 :=
  dirac_wightman_spin_statistics_unconditional P.W P.spectrum P.poincare P.weakLocality h_nondeg

def finAppendRevEquiv (j k : ℕ) :
    ((Fin j → Fin 4 → ℝ) × (Fin k → Fin 4 → ℝ)) ≃ᵐ (Fin (j + k) → Fin 4 → ℝ) where
  toEquiv := {
    toFun := fun p m => Fin.addCases (fun i => p.1 (Fin.rev i)) p.2 m
    invFun := fun x => (fun i => x (Fin.castAdd k (Fin.rev i)), fun i => x (Fin.natAdd j i))
    left_inv := fun ⟨y, z⟩ => by
      ext i m
      · simp [Fin.addCases_left, Fin.rev_rev]
      · simp [Fin.addCases_right]
    right_inv := fun x => by
      ext m
      refine Fin.addCases (fun i => ?_) (fun i => ?_) m
      · simp [Fin.addCases_left, Fin.rev_rev]
      · simp [Fin.addCases_right]
  }
  measurable_toFun := by
    refine (continuous_pi fun m => ?_).measurable
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · dsimp
      simp_rw [Fin.addCases_left]
      exact (continuous_apply (Fin.rev i)).comp continuous_fst
    · dsimp
      simp_rw [Fin.addCases_right]
      exact (continuous_apply i).comp continuous_snd
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval (fun i => measurable_pi_apply (Fin.castAdd k (Fin.rev i)))
    · exact Measurable.of_eval (fun i => measurable_pi_apply (Fin.natAdd j i))

lemma continuous_finAppendRevEquiv (j k : ℕ) :
    Continuous (finAppendRevEquiv j k) := by
  refine continuous_pi (fun m => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) m
  · dsimp [finAppendRevEquiv]
    simp_rw [Fin.addCases_left]
    exact (continuous_apply (Fin.rev i)).comp continuous_fst
  · dsimp [finAppendRevEquiv]
    simp_rw [Fin.addCases_right]
    exact (continuous_apply i).comp continuous_snd

lemma measurePreserving_finAppendRevEquiv (j k : ℕ) :
    MeasurePreserving (finAppendRevEquiv j k) volume volume := by
  refine ⟨(finAppendRevEquiv j k).measurable, ?_⟩
  refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
  rw [MeasureTheory.Measure.map_apply (finAppendRevEquiv j k).measurable
    (MeasurableSet.univ_pi hs)]
  have h_pre : (finAppendRevEquiv j k) ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ (fun i : Fin j => s (Fin.castAdd k (Fin.rev i)))) ×ˢ
      (Set.pi Set.univ (fun i : Fin k => s (Fin.natAdd j i))) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa [finAppendRevEquiv, Fin.addCases_left] using h (Fin.castAdd k (Fin.rev i))
      · simpa [finAppendRevEquiv, Fin.addCases_right] using h (Fin.natAdd j i)
    · rintro ⟨h1, h2⟩ m
      refine Fin.addCases (fun i => ?_) (fun i => ?_) m
      · have := h1 (Fin.rev i)
        simpa [finAppendRevEquiv, Fin.addCases_left, Fin.rev_rev] using this
      · simpa [finAppendRevEquiv, Fin.addCases_right] using h2 i
  rw [h_pre, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  have h1 : (volume : MeasureTheory.Measure (Fin j → Fin 4 → ℝ))
      (Set.pi Set.univ (fun i : Fin j => s (Fin.castAdd k (Fin.rev i)))) =
      ∏ i : Fin j, volume (s (Fin.castAdd k (Fin.rev i))) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  have h2 : (volume : MeasureTheory.Measure (Fin k → Fin 4 → ℝ))
      (Set.pi Set.univ (fun i : Fin k => s (Fin.natAdd j i))) =
      ∏ i : Fin k, volume (s (Fin.natAdd j i)) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  rw [h1, h2, Fin.prod_univ_add]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin j => volume (s (Fin.castAdd k i)))

lemma integral_split_rev_mul (j k : ℕ)
    (f : (Fin j → Fin 4 → ℝ) → ℂ) (g : (Fin k → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin (j + k) → Fin 4 → ℝ,
      f (fun i => x (Fin.castAdd k (Fin.rev i))) * g (fun i => x (Fin.natAdd j i))) =
    (∫ y : Fin j → Fin 4 → ℝ, f y) * (∫ z : Fin k → Fin 4 → ℝ, g z) := by
  have h_mp := measurePreserving_finAppendRevEquiv j k
  rw [← h_mp.integral_comp (finAppendRevEquiv j k).measurableEmbedding]
  have h_eq : (fun p : (Fin j → Fin 4 → ℝ) × (Fin k → Fin 4 → ℝ) =>
      f (fun i => finAppendRevEquiv j k p (Fin.castAdd k (Fin.rev i))) *
        g (fun i => finAppendRevEquiv j k p (Fin.natAdd j i))) =
      (fun p => f p.1 * g p.2) := by
    ext ⟨y, z⟩
    have hy : (fun i : Fin j => finAppendRevEquiv j k (y, z) (Fin.castAdd k (Fin.rev i))) = y := by
      ext i m
      simp [finAppendRevEquiv, Fin.addCases_left, Fin.rev_rev]
    have hz : (fun i : Fin k => finAppendRevEquiv j k (y, z) (Fin.natAdd j i)) = z := by
      ext i m
      simp [finAppendRevEquiv, Fin.addCases_right]
    rw [hy, hz]
  rw [h_eq, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_mul]

theorem minkowskiFourier_borchersProduct_eq (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i)))
    (p : Fin (j + k) → Fin 4 → ℝ) :
    minkowskiFourier G p =
      star (minkowskiFourier f (fun i => -p (Fin.castAdd k (Fin.rev i)))) *
        minkowskiFourier g (fun i => p (Fin.natAdd j i)) := by
  let p_left : Fin j → Fin 4 → ℝ := fun i => p (Fin.castAdd k (Fin.rev i))
  let p_right : Fin k → Fin 4 → ℝ := fun i => p (Fin.natAdd j i)
  have h_integrand :
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        G x * Complex.exp
          (-(Complex.I * ((∑ m : Fin (j + k), minkowskiInner (p m) (x m) : ℝ) : ℂ)))) =
      fun x : Fin (j + k) → Fin 4 → ℝ =>
        ((fun y : Fin j → Fin 4 → ℝ =>
          (starRingEnd ℂ) (f y *
            Complex.exp (-(Complex.I * ((∑ i : Fin j, minkowskiInner (-p_left i) (y i) : ℝ) : ℂ)))))
          (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        ((fun z : Fin k → Fin 4 → ℝ =>
          g z * Complex.exp
            (-(Complex.I * ((∑ i : Fin k, minkowskiInner (p_right i) (z i) : ℝ) : ℂ))))
          (fun i => x (Fin.natAdd j i))) := by
    ext x
    rw [hG x]
    have h_sum :
        (∑ m : Fin (j + k), minkowskiInner (p m) (x m)) =
          (∑ i : Fin j, minkowskiInner (p_left i) (x (Fin.castAdd k (Fin.rev i)))) +
          (∑ i : Fin k, minkowskiInner (p_right i) (x (Fin.natAdd j i))) := by
      rw [Fin.sum_univ_add]
      congr 1
      exact (Equiv.sum_comp Fin.revPerm
        (fun i : Fin j => minkowskiInner (p (Fin.castAdd k i)) (x (Fin.castAdd k i)))).symm
    have h_neg :
        (∑ i : Fin j, minkowskiInner (-p_left i) (x (Fin.castAdd k (Fin.rev i)))) =
          -(∑ i : Fin j, minkowskiInner (p_left i) (x (Fin.castAdd k (Fin.rev i)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [minkowskiInner_explicit]
      ring
    dsimp
    rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, h_neg]
    have h_exp_eq :
        -( -Complex.I *
          ((-∑ i : Fin j, minkowskiInner (p_left i) (x (Fin.castAdd k (Fin.rev i))) : ℝ) : ℂ)) +
          -(Complex.I *
            ((∑ i : Fin k, minkowskiInner (p_right i) (x (Fin.natAdd j i)) : ℝ) : ℂ)) =
          -(Complex.I * ((∑ m : Fin (j + k), minkowskiInner (p m) (x m) : ℝ) : ℂ)) := by
      rw [h_sum]
      push_cast
      ring
    calc
      (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          g (fun i => x (Fin.natAdd j i)) *
          Complex.exp (-(Complex.I * ((∑ m : Fin (j + k), minkowskiInner (p m) (x m) : ℝ) : ℂ)))
        = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          g (fun i => x (Fin.natAdd j i)) *
          (Complex.exp
            (-(-Complex.I *
              ((-∑ i : Fin j,
                minkowskiInner (p_left i) (x (Fin.castAdd k (Fin.rev i))) : ℝ) : ℂ))) *
            Complex.exp
              (-(Complex.I *
                ((∑ i : Fin k, minkowskiInner (p_right i) (x (Fin.natAdd j i)) : ℝ) : ℂ)))) := by
          rw [← Complex.exp_add, h_exp_eq]
      _ = ((starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
            Complex.exp
              (-(-Complex.I *
                ((-∑ i : Fin j,
                  minkowskiInner (p_left i) (x (Fin.castAdd k (Fin.rev i))) : ℝ) : ℂ)))) *
          (g (fun i => x (Fin.natAdd j i)) *
            Complex.exp
              (-(Complex.I *
                ((∑ i : Fin k, minkowskiInner (p_right i) (x (Fin.natAdd j i)) : ℝ) : ℂ)))) := by
          ring
  have h_int :
      (∫ x : Fin (j + k) → Fin 4 → ℝ,
        G x * Complex.exp
          (-(Complex.I * ((∑ m : Fin (j + k), minkowskiInner (p m) (x m) : ℝ) : ℂ)))) =
      (∫ y : Fin j → Fin 4 → ℝ,
        (starRingEnd ℂ) (f y *
          Complex.exp (-(Complex.I * ((∑ i : Fin j, minkowskiInner (-p_left i) (y i) : ℝ) : ℂ))))) *
      (∫ z : Fin k → Fin 4 → ℝ,
        g z * Complex.exp
          (-(Complex.I * ((∑ i : Fin k, minkowskiInner (p_right i) (z i) : ℝ) : ℂ)))) := by
    rw [h_integrand]
    exact integral_split_rev_mul j k
      (fun y : Fin j → Fin 4 → ℝ =>
        (starRingEnd ℂ) (f y *
          Complex.exp (-(Complex.I * ((∑ i : Fin j, minkowskiInner (-p_left i) (y i) : ℝ) : ℂ)))))
      (fun z : Fin k → Fin 4 → ℝ =>
        g z * Complex.exp
          (-(Complex.I * ((∑ i : Fin k, minkowskiInner (p_right i) (z i) : ℝ) : ℂ))))
  dsimp [minkowskiFourier]
  rw [h_int, integral_conj, ← Complex.star_def]

def jostProductFun (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) : ℂ :=
  (starRingEnd ℂ) (jostSchwartz j (fun i => x (Fin.castAdd k (Fin.rev i)))) *
    jostSchwartz k (fun i => x (Fin.natAdd j i))

lemma jostProductFun_contDiff (j k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (jostProductFun j k) := by
  have h_left : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        (fun i : Fin j => x (Fin.castAdd k (Fin.rev i)))) :=
    contDiff_pi.mpr
      (fun i => contDiff_apply ℝ (fun _ => Fin 4 → ℝ) (Fin.castAdd k (Fin.rev i)))
  have h_right : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        (fun i : Fin k => x (Fin.natAdd j i))) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => Fin 4 → ℝ) (Fin.natAdd j i))
  exact (Complex.conjCLE.contDiff.comp ((jostBump_complex_contDiff j).comp h_left)).mul
    ((jostBump_complex_contDiff k).comp h_right)

lemma jostProductFun_hasCompactSupport (j k : ℕ) :
    HasCompactSupport (jostProductFun j k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (((jostBump_complex_hasCompactSupport j).isCompact.prod
      (jostBump_complex_hasCompactSupport k).isCompact).image
      (continuous_finAppendRevEquiv j k)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have h_left_ne : jostSchwartz j (fun i => x (Fin.castAdd k (Fin.rev i))) ≠ 0 := by
    intro h0
    apply hx
    simp [jostProductFun, h0]
  have h_right_ne : jostSchwartz k (fun i => x (Fin.natAdd j i)) ≠ 0 := by
    intro h0
    apply hx
    simp [jostProductFun, h0]
  refine ⟨((fun i => x (Fin.castAdd k (Fin.rev i))), (fun i => x (Fin.natAdd j i))),
    ⟨subset_tsupport _ h_left_ne, subset_tsupport _ h_right_ne⟩, ?_⟩
  exact (finAppendRevEquiv j k).toEquiv.right_inv x

def jostProductSchwartz (j k : ℕ) : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
  (jostProductFun_hasCompactSupport j k).toSchwartzMap (jostProductFun_contDiff j k)

@[simp]
lemma jostProductSchwartz_apply (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    jostProductSchwartz j k x =
      (starRingEnd ℂ) (jostSchwartz j (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        jostSchwartz k (fun i => x (Fin.natAdd j i)) := rfl

@[simp]
lemma star_jostSchwartz_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    (starRingEnd ℂ) (jostSchwartz n x) = jostSchwartz n x := by
  rw [jostSchwartz_apply]
  exact Complex.conj_ofReal _

lemma integral_jostProductSchwartz_eq (j k : ℕ) :
    (∫ x : Fin (j + k) → Fin 4 → ℝ, jostProductSchwartz j k x) =
      (∫ y : Fin j → Fin 4 → ℝ, jostSchwartz j y) *
        (∫ z : Fin k → Fin 4 → ℝ, jostSchwartz k z) := by
  have h_eq : (fun x : Fin (j + k) → Fin 4 → ℝ => jostProductSchwartz j k x) =
      fun x => ((fun y => (starRingEnd ℂ) (jostSchwartz j y))
        (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        ((fun z => jostSchwartz k z) (fun i => x (Fin.natAdd j i))) := rfl
  rw [h_eq, integral_split_rev_mul j k
    (fun y => (starRingEnd ℂ) (jostSchwartz j y))
    (fun z => jostSchwartz k z)]
  congr 1

@[simp]
lemma star_integral_jostSchwartz (n : ℕ) :
    (starRingEnd ℂ) (∫ y : Fin n → Fin 4 → ℝ, jostSchwartz n y) =
      ∫ y : Fin n → Fin 4 → ℝ, jostSchwartz n y := by
  rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  exact star_jostSchwartz_apply n y

def vladimirovKernel {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι) : ℂ :=
  ∑ β : Fin j → ι,
    (∏ i : Fin j, S.C (α i) (β i)) *
      vladimirov_H W (j + k) (Fin.append (β ∘ Fin.rev) α') 0

lemma osKernel_vladimirovSchwinger {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W) (A B : OSConfig ι) :
    osKernel S (vladimirovSchwinger W) A B =
      vladimirovKernel S W A.1 B.1 A.2.1 B.2.1 := by
  unfold osKernel vladimirovKernel osConcatIdx
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [vladimirovSchwinger_eq_zero_eval hspec]

def vladimirovSesquilinear {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (N : ℕ)
    (u v : ∀ j : ℕ, (Fin j → ι) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
    ∑ α : Fin j → ι, ∑ α' : Fin k → ι,
      star (u j α) * v k α' * vladimirovKernel S W j k α α'

theorem vladimirov_H_zero_positivity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hpos : Positivity S W)
    (N : ℕ) (u : ∀ j : ℕ, (Fin j → ι) → ℂ) :
    0 ≤ vladimirovSesquilinear S W N u u := by
  let I : ℕ → ℂ := fun j => ∫ y : Fin j → Fin 4 → ℝ, jostSchwartz j y
  let v : ∀ j : ℕ, (Fin j → ι) → ℂ := fun j α => u j α * (I j)⁻¹
  let F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
    fun j α => v j α • jostSchwartz j
  let G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
    fun j k α α' => ((starRingEnd ℂ) (v j α) * v k α') • jostProductSchwartz j k
  have hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F k α' (fun i => x (Fin.natAdd j i)) := by
    intro j k α α' x
    simp only [F, G, _root_.smul_apply, smul_eq_mul, map_mul, jostProductSchwartz_apply]
    ring
  have h_pos := hpos N F G hG
  have h_term : ∀ j k (α : Fin j → ι) (α' : Fin k → ι) (β : Fin j → ι),
      (∏ i, S.C (α i) (β i)) * W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α') =
        star (u j α) * u k α' *
          ((∏ i, S.C (α i) (β i)) *
            vladimirov_H W (j + k) (Fin.append (β ∘ Fin.rev) α') 0) := by
    intro j k α α' β
    rw [W_n_eq_vladimirov_H_zero_mul_integral hspec (j + k) (Fin.append (β ∘ Fin.rev) α')
      (G j k α α')]
    have h_int : (∫ x : Fin (j + k) → Fin 4 → ℝ, G j k α α' x) = star (u j α) * u k α' := by
      change (∫ x : Fin (j + k) → Fin 4 → ℝ,
        ((starRingEnd ℂ) (v j α) * v k α') * jostProductSchwartz j k x) = _
      rw [MeasureTheory.integral_const_mul, integral_jostProductSchwartz_eq]
      dsimp [v, I]
      rw [map_mul, map_inv₀, star_integral_jostSchwartz j, ← Complex.star_def]
      have hj := integral_jostSchwartz_ne_zero j
      have hk := integral_jostSchwartz_ne_zero k
      calc (star (u j α) * (∫ y, jostSchwartz j y)⁻¹ *
            (u k α' * (∫ z, jostSchwartz k z)⁻¹)) *
            ((∫ y, jostSchwartz j y) * ∫ z, jostSchwartz k z)
        _ = star (u j α) * u k α' *
              ((∫ y, jostSchwartz j y)⁻¹ * ∫ y, jostSchwartz j y) *
              ((∫ z, jostSchwartz k z)⁻¹ * ∫ z, jostSchwartz k z) := by ring
        _ = star (u j α) * u k α' := by
              rw [inv_mul_cancel₀ hj, inv_mul_cancel₀ hk, mul_one, mul_one]
    rw [h_int]
    ring
  simp_rw [h_term, ← Finset.mul_sum] at h_pos
  exact h_pos

lemma vladimirovSesquilinear_linear_comb {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (N : ℕ)
    (u v : ∀ j : ℕ, (Fin j → ι) → ℂ) (z : ℂ) :
    vladimirovSesquilinear S W N
      (fun j α => z * u j α + v j α) (fun j α => z * u j α + v j α) =
      (star z * z) * vladimirovSesquilinear S W N u u +
      star z * vladimirovSesquilinear S W N u v +
      z * vladimirovSesquilinear S W N v u +
      vladimirovSesquilinear S W N v v := by
  unfold vladimirovSesquilinear
  have h_inner : ∀ j k (α : Fin j → ι) (α' : Fin k → ι),
      star (z * u j α + v j α) * (z * u k α' + v k α') * vladimirovKernel S W j k α α' =
        (star z * z) * (star (u j α) * u k α' * vladimirovKernel S W j k α α') +
        star z * (star (u j α) * v k α' * vladimirovKernel S W j k α α') +
        z * (star (v j α) * u k α' * vladimirovKernel S W j k α α') +
        (star (v j α) * v k α' * vladimirovKernel S W j k α α') := by
    intro j k α α'
    rw [star_add, star_mul']
    ring
  simp_rw [h_inner, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma complex_eq_zero_of_forall_real_mul_add_nonneg {X D : ℂ}
    (h : ∀ t : ℝ, 0 ≤ (t : ℂ) * X + D) :
    X = 0 := by
  have h0 := Complex.nonneg_iff.mp (h 0)
  have h1 := Complex.nonneg_iff.mp (h 1)
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at h0
  simp only [Complex.ofReal_one, one_mul, Complex.add_im] at h1
  have hD_im : D.im = 0 := h0.2.symm
  have hX_im : X.im = 0 := by linarith [h1.2]
  have hX_re : X.re = 0 := by
    by_contra hne
    have ht := (Complex.nonneg_iff.mp (h (-(D.re + 1) / X.re))).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hX_im, mul_zero, sub_zero] at ht
    rw [div_mul_cancel₀ _ hne] at ht
    linarith
  exact Complex.ext hX_re hX_im

lemma complex_eq_zero_of_forall_star_mul_add_nonneg {A B D : ℂ}
    (h : ∀ z : ℂ, 0 ≤ star z * A + z * B + D) :
    A = 0 := by
  have h1 : A + B = 0 := by
    refine complex_eq_zero_of_forall_real_mul_add_nonneg (D := D) (fun t => ?_)
    have ht := h (t : ℂ)
    have h_eq : star (t : ℂ) * A + (t : ℂ) * B + D = (t : ℂ) * (A + B) + D := by
      rw [Complex.star_def, Complex.conj_ofReal]
      ring
    rwa [h_eq] at ht
  have h2 : Complex.I * (B - A) = 0 := by
    refine complex_eq_zero_of_forall_real_mul_add_nonneg (D := D) (fun t => ?_)
    have ht := h (Complex.I * (t : ℂ))
    have h_eq : star (Complex.I * (t : ℂ)) * A + (Complex.I * (t : ℂ)) * B + D =
        (t : ℂ) * (Complex.I * (B - A)) + D := by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rwa [h_eq] at ht
  have hI : Complex.I * (Complex.I * (B - A)) = -(B - A) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have h2' : -(B - A) = 0 := by
    rw [← hI, h2, mul_zero]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2'

theorem vladimirovSesquilinear_eq_zero_of_diag_eq_zero
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hpos : Positivity S W)
    (N : ℕ) (u v : ∀ j : ℕ, (Fin j → ι) → ℂ)
    (hu : vladimirovSesquilinear S W N u u = 0) :
    vladimirovSesquilinear S W N u v = 0 := by
  refine complex_eq_zero_of_forall_star_mul_add_nonneg
    (B := vladimirovSesquilinear S W N v u)
    (D := vladimirovSesquilinear S W N v v) (fun z => ?_)
  have h := vladimirov_H_zero_positivity S W hspec hpos N (fun j α => z * u j α + v j α)
  rwa [vladimirovSesquilinear_linear_comb, hu, mul_zero, zero_add] at h

def vladimirovDelta (j₀ : ℕ) (α₀ : Fin j₀ → ι) (j : ℕ) (α : Fin j → ι) : ℂ :=
  if h : j = j₀ then (if h ▸ α = α₀ then 1 else 0) else 0

omit [Fintype ι] in
@[simp]
lemma star_vladimirovDelta (j₀ : ℕ) (α₀ : Fin j₀ → ι) (j : ℕ) (α : Fin j → ι) :
    star (vladimirovDelta j₀ α₀ j α) = vladimirovDelta j₀ α₀ j α := by
  dsimp [vladimirovDelta]
  split_ifs <;> simp

lemma sum_vladimirovDelta_mul (N j₀ : ℕ) (hj₀ : j₀ ≤ N) (α₀ : Fin j₀ → ι)
    (F : ∀ j : ℕ, (Fin j → ι) → ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
      vladimirovDelta j₀ α₀ j α * F j α) = F j₀ α₀ := by
  have h_inner : ∀ j : ℕ,
      (∑ α : Fin j → ι, vladimirovDelta j₀ α₀ j α * F j α) =
        if j = j₀ then F j₀ α₀ else 0 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [vladimirovDelta, ↓reduceDIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [vladimirovDelta, hj]
  simp_rw [h_inner]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀))]

lemma vladimirovSesquilinear_delta {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (N j₁ j₂ : ℕ) (hj₁ : j₁ ≤ N) (hj₂ : j₂ ≤ N)
    (α₁ : Fin j₁ → ι) (α₂ : Fin j₂ → ι) :
    vladimirovSesquilinear S W N
      (vladimirovDelta j₁ α₁) (vladimirovDelta j₂ α₂) =
      vladimirovKernel S W j₁ j₂ α₁ α₂ := by
  unfold vladimirovSesquilinear
  simp_rw [star_vladimirovDelta, mul_assoc]
  have h_k : ∀ j (α : Fin j → ι),
      (∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
        vladimirovDelta j₁ α₁ j α *
          (vladimirovDelta j₂ α₂ k α' * vladimirovKernel S W j k α α')) =
      vladimirovDelta j₁ α₁ j α * vladimirovKernel S W j j₂ α α₂ := by
    intro j α
    simp_rw [← Finset.mul_sum]
    congr 1
    exact sum_vladimirovDelta_mul N j₂ hj₂ α₂ (fun k α' => vladimirovKernel S W j k α α')
  have h_j : ∀ j,
      (∑ k ∈ Finset.range (N + 1), ∑ α : Fin j → ι, ∑ α' : Fin k → ι,
        vladimirovDelta j₁ α₁ j α *
          (vladimirovDelta j₂ α₂ k α' * vladimirovKernel S W j k α α')) =
      ∑ α : Fin j → ι, vladimirovDelta j₁ α₁ j α * vladimirovKernel S W j j₂ α α₂ := by
    intro j
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun α _ => h_k j α)
  simp_rw [h_j]
  exact sum_vladimirovDelta_mul N j₁ hj₁ α₁ (fun j α => vladimirovKernel S W j j₂ α α₂)

theorem vladimirovKernel_one_right_eq_zero_of_one_self_eq_zero
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hpos : Positivity S W)
    (c : ι) (hc : vladimirovKernel S W 1 1 (fun _ => c) (fun _ => c) = 0)
    (m : ℕ) (α' : Fin m → ι) :
    vladimirovKernel S W 1 m (fun _ => c) α' = 0 := by
  have h1 : 1 ≤ max 1 m := le_max_left 1 m
  have hm : m ≤ max 1 m := le_max_right 1 m
  rw [← vladimirovSesquilinear_delta S W (max 1 m) 1 m h1 hm (fun _ => c) α']
  refine vladimirovSesquilinear_eq_zero_of_diag_eq_zero S W hspec hpos (max 1 m)
    (vladimirovDelta 1 (fun _ => c)) (vladimirovDelta m α') ?_
  rw [vladimirovSesquilinear_delta S W (max 1 m) 1 1 h1 h1 (fun _ => c) (fun _ => c)]
  exact hc

theorem vladimirov_H_one_add_eq_sum_vladimirovKernel
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W)
    (m : ℕ) (α : Fin (1 + m) → ι) :
    vladimirov_H W (1 + m) α 0 =
      ∑ c : ι, star (S.C (α (Fin.castAdd m 0)) c) *
        vladimirovKernel S W 1 m (fun _ => c) (fun i => α (Fin.natAdd 1 i)) := by
  have hx := euclidOrderedBasePoint_mem_orderedEuclidN (1 + m)
  have h := schwinger_one_add_eq_sum_osKernel S (vladimirovSchwinger W)
    (fun n β y _ a => vladimirovSchwinger_translation_invariant hspec n β y a) m α hx
  rw [vladimirovSchwinger_eq_zero_eval hspec (1 + m) α (euclidOrderedBasePoint (1 + m))] at h
  simp_rw [osKernel_vladimirovSchwinger S hspec] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_zero_congr_n {W : WightmanFamily ι} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (α : Fin n₂ → ι) :
    vladimirov_H W n₁ (α ∘ finCongr h) 0 = vladimirov_H W n₂ α 0 := by
  subst h
  rfl

theorem wightman_eq_zero_of_onePoint_vladimirovKernel_eq_zero
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hpos : Positivity S W)
    (h1 : ∀ c : ι, vladimirovKernel S W 1 1 (fun _ => c) (fun _ => c) = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = 0 := by
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n α f]
  have hn_eq : 1 + (n - 1) = n := Nat.add_sub_of_le hn
  rw [← vladimirov_H_zero_congr_n hn_eq α,
      vladimirov_H_one_add_eq_sum_vladimirovKernel S W hspec (n - 1) (α ∘ finCongr hn_eq)]
  have h_sum : (∑ c : ι, star (S.C ((α ∘ finCongr hn_eq) (Fin.castAdd (n - 1) 0)) c) *
      vladimirovKernel S W 1 (n - 1) (fun _ => c)
        (fun i => (α ∘ finCongr hn_eq) (Fin.natAdd 1 i))) = 0 := by
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [vladimirovKernel_one_right_eq_zero_of_one_self_eq_zero S W hspec hpos c (h1 c), mul_zero]
  rw [h_sum, zero_mul]

theorem wightman_eq_zero_of_twoPoint_eq_zero_of_positivity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (hpos : Positivity S W)
    (hW2 : ∀ (β : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), W 2 β f = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = 0 := by
  refine wightman_eq_zero_of_onePoint_vladimirovKernel_eq_zero S W hspec hpos (fun c => ?_) n hn α f
  unfold vladimirovKernel
  refine Finset.sum_eq_zero (fun β _ => ?_)
  rw [vladimirov_H_eq_zero_of_wightman_eq_zero 2 _ (hW2 _) 0, mul_zero]

theorem spin_statistics_any_nPoint_of_vladimirov_H_zero_twoPointIndexExchange
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) {η ε : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hloc : WeakLocality η W) (hpos : Positivity S W)
    (h_exch : ∀ α : Fin 2 → ι, vladimirov_H W 2 α 0 = ε * vladimirov_H W 2 (α ∘ Fin.rev) 0)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), W n α f ≠ 0) :
    η = ε := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  exact hf (wightman_eq_zero_of_twoPoint_eq_zero_of_positivity S W hspec hpos
    (wightman_twoPoint_eq_zero_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc h_exch h_wrong)
    n hn α f)

theorem dirac_os_spin_statistics_any_nPoint_unconditional
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 2 ⊕ Fin 2)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = -1 :=
  spin_statistics_any_nPoint_of_vladimirov_H_zero_twoPointIndexExchange diracStarStructure P.W
    P.spectrum P.weakLocality P.positivity
    (vladimirov_H_zero_twoPointIndexExchange_diracRep P.W P.spectrum P.poincare) h_nondeg

theorem dirac_os_wrong_statistics_wightman_all_nPoint_eq_zero
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮) (h_wrong : η ≠ -1)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → Fin 2 ⊕ Fin 2)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 := by
  by_contra h_ne
  exact h_wrong (dirac_os_spin_statistics_any_nPoint_unconditional P ⟨n, hn, α, f, h_ne⟩)

lemma sum_ite_two (a₀ a₁ : ι) (G : ι → ι → ℂ) :
    (∑ x₀ : ι, ∑ x₁ : ι, if x₀ = a₀ then if x₁ = a₁ then G x₀ x₁ else 0 else 0) = G a₀ a₁ := by
  have h1 : ∀ x₀ : ι,
      (∑ x₁ : ι, if x₀ = a₀ then if x₁ = a₁ then G x₀ x₁ else 0 else 0) =
      if x₀ = a₀ then G x₀ a₁ else 0 := by
    intro x₀
    by_cases hx₀ : x₀ = a₀ <;> simp [hx₀]
  simp_rw [h1]
  simp

lemma sum_tensorProdRep_left_two {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂)
    (A : SL2C) (hR₂ : R₂.σ (A, 1) = 1)
    (F : (Fin 2 → ι₁ × ι₂) → ℂ) (α₁ : Fin 2 → ι₁) (α₂ : Fin 2 → ι₂) :
    (∑ β : Fin 2 → ι₁ × ι₂,
      (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (A, 1) (α₁ i, α₂ i) (β i)) * F β) =
    ∑ β₁ : Fin 2 → ι₁,
      (∏ i : Fin 2, R₁.σ (A, 1) (α₁ i) (β₁ i)) * F (fun i => (β₁ i, α₂ i)) := by
  rw [sum_fin_two_fun (ι := ι₁ × ι₂), sum_fin_two_fun (ι := ι₁)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b₀ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b₁ _ => ?_)
  let c : ℂ := R₁.σ (A, 1) (α₁ 0) b₀ * R₁.σ (A, 1) (α₁ 1) b₁
  have h_prod : ∀ r₀ r₁ : ι₂,
      (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (A, 1) (α₁ i, α₂ i) (![(b₀, r₀), (b₁, r₁)] i)) *
        F ![(b₀, r₀), (b₁, r₁)] =
      if r₀ = α₂ 0 then
        if r₁ = α₂ 1 then
          c * F ![(b₀, r₀), (b₁, r₁)]
        else 0
      else 0 := by
    intro r₀ r₁
    rw [Fin.prod_univ_two]
    change (R₁.σ (A, 1) (α₁ 0) b₀ * R₂.σ (A, 1) (α₂ 0) r₀) *
        (R₁.σ (A, 1) (α₁ 1) b₁ * R₂.σ (A, 1) (α₂ 1) r₁) * F ![(b₀, r₀), (b₁, r₁)] = _
    rw [hR₂]
    by_cases h0 : r₀ = α₂ 0
    · subst h0
      by_cases h1 : r₁ = α₂ 1
      · subst h1
        simp [c]
      · have hne : α₂ 1 ≠ r₁ := Ne.symm h1
        simp [h1, Matrix.one_apply_ne hne]
    · have hne : α₂ 0 ≠ r₀ := Ne.symm h0
      simp [h0, Matrix.one_apply_ne hne]
  simp_rw [h_prod]
  refine (sum_ite_two (α₂ 0) (α₂ 1) (fun r₀ r₁ => c * F ![(b₀, r₀), (b₁, r₁)])).trans ?_
  rw [Fin.prod_univ_two]
  have h_arg : (![(b₀, α₂ 0), (b₁, α₂ 1)] : Fin 2 → ι₁ × ι₂) =
      fun i => (![b₀, b₁] i, α₂ i) := by
    ext i <;> fin_cases i <;> rfl
  rw [h_arg]
  rfl

lemma sum_tensorProdRep_right_two {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : HolomorphicLorentzRep ι₁) (R₂ : HolomorphicLorentzRep ι₂)
    (B : SL2C) (hR₁ : R₁.σ (1, B) = 1)
    (F : (Fin 2 → ι₁ × ι₂) → ℂ) (α₁ : Fin 2 → ι₁) (α₂ : Fin 2 → ι₂) :
    (∑ β : Fin 2 → ι₁ × ι₂,
      (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (1, B) (α₁ i, α₂ i) (β i)) * F β) =
    ∑ β₂ : Fin 2 → ι₂,
      (∏ i : Fin 2, R₂.σ (1, B) (α₂ i) (β₂ i)) * F (fun i => (α₁ i, β₂ i)) := by
  rw [sum_fin_two_fun (ι := ι₁ × ι₂), sum_fin_two_fun (ι := ι₂)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b₀ _ => ?_)
  have h_swap : ∀ l₀ : ι₁,
      (∑ l₁ : ι₁, ∑ b₁ : ι₂,
        (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (1, B) (α₁ i, α₂ i) (![(l₀, b₀), (l₁, b₁)] i)) *
          F ![(l₀, b₀), (l₁, b₁)]) =
      ∑ b₁ : ι₂, ∑ l₁ : ι₁,
        (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (1, B) (α₁ i, α₂ i) (![(l₀, b₀), (l₁, b₁)] i)) *
          F ![(l₀, b₀), (l₁, b₁)] :=
    fun _ => Finset.sum_comm
  simp_rw [h_swap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b₁ _ => ?_)
  let c : ℂ := R₂.σ (1, B) (α₂ 0) b₀ * R₂.σ (1, B) (α₂ 1) b₁
  have h_prod : ∀ l₀ l₁ : ι₁,
      (∏ i : Fin 2, (tensorProdRep R₁ R₂).σ (1, B) (α₁ i, α₂ i) (![(l₀, b₀), (l₁, b₁)] i)) *
        F ![(l₀, b₀), (l₁, b₁)] =
      if l₀ = α₁ 0 then
        if l₁ = α₁ 1 then
          c * F ![(l₀, b₀), (l₁, b₁)]
        else 0
      else 0 := by
    intro l₀ l₁
    rw [Fin.prod_univ_two]
    change (R₁.σ (1, B) (α₁ 0) l₀ * R₂.σ (1, B) (α₂ 0) b₀) *
        (R₁.σ (1, B) (α₁ 1) l₁ * R₂.σ (1, B) (α₂ 1) b₁) * F ![(l₀, b₀), (l₁, b₁)] = _
    rw [hR₁]
    by_cases h0 : l₀ = α₁ 0
    · subst h0
      by_cases h1 : l₁ = α₁ 1
      · subst h1
        simp [c]
      · have hne : α₁ 1 ≠ l₁ := Ne.symm h1
        simp [h1, Matrix.one_apply_ne hne]
    · have hne : α₁ 0 ≠ l₀ := Ne.symm h0
      simp [h0, Matrix.one_apply_ne hne]
  simp_rw [h_prod]
  refine (sum_ite_two (α₁ 0) (α₁ 1) (fun l₀ l₁ => c * F ![(l₀, b₀), (l₁, b₁)])).trans ?_
  rw [Fin.prod_univ_two]
  have h_arg : (![(α₁ 0, b₀), (α₁ 1, b₁)] : Fin 2 → ι₁ × ι₂) =
      fun i => (α₁ i, ![b₀, b₁] i) := by
    ext i <;> fin_cases i <;> rfl
  rw [h_arg]
  rfl

theorem vladimirov_H_zero_twoPointIndexExchange_tensorProd_weyl
    (W : WightmanFamily (Fin 2 × Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W)
    (hP : PoincareCovariant (tensorProdRep leftWeylRep rightWeylRep) W)
    (α : Fin 2 → Fin 2 × Fin 2) :
    vladimirov_H W 2 α 0 = (1 : ℂ) * vladimirov_H W 2 (α ∘ Fin.rev) 0 := by
  have h_left : ∀ (α₂ : Fin 2 → Fin 2) (α₁ : Fin 2 → Fin 2),
      vladimirov_H W 2 (fun i => (α₁ i, α₂ i)) 0 =
        (-1 : ℂ) * vladimirov_H W 2 (fun i => (α₁ (Fin.rev i), α₂ i)) 0 := by
    intro α₂
    refine finTwo_antisymm_of_diagImag_symplectic
      (fun α₁ => vladimirov_H W 2 (fun i => (α₁ i, α₂ i)) 0)
      (fun α₁ => ?_) (fun α₁ => ?_)
    · have h := vladimirov_H_zero_complexCovariant
        (tensorProdRep leftWeylRep rightWeylRep) W hspec hP 2 diagImagSL2C 1
        (fun i => (α₁ i, α₂ i))
      rw [h]
      exact sum_tensorProdRep_left_two leftWeylRep rightWeylRep diagImagSL2C rfl
        (fun β => vladimirov_H W 2 β 0) α₁ α₂
    · have h := vladimirov_H_zero_complexCovariant
        (tensorProdRep leftWeylRep rightWeylRep) W hspec hP 2 symplecticSL2C 1
        (fun i => (α₁ i, α₂ i))
      rw [h]
      exact sum_tensorProdRep_left_two leftWeylRep rightWeylRep symplecticSL2C rfl
        (fun β => vladimirov_H W 2 β 0) α₁ α₂
  have h_right : ∀ (α₁ : Fin 2 → Fin 2) (α₂ : Fin 2 → Fin 2),
      vladimirov_H W 2 (fun i => (α₁ i, α₂ i)) 0 =
        (-1 : ℂ) * vladimirov_H W 2 (fun i => (α₁ i, α₂ (Fin.rev i))) 0 := by
    intro α₁
    refine finTwo_antisymm_of_diagImag_symplectic
      (fun α₂ => vladimirov_H W 2 (fun i => (α₁ i, α₂ i)) 0)
      (fun α₂ => ?_) (fun α₂ => ?_)
    · have h := vladimirov_H_zero_complexCovariant
        (tensorProdRep leftWeylRep rightWeylRep) W hspec hP 2 1 diagImagSL2C
        (fun i => (α₁ i, α₂ i))
      rw [h]
      exact sum_tensorProdRep_right_two leftWeylRep rightWeylRep diagImagSL2C rfl
        (fun β => vladimirov_H W 2 β 0) α₁ α₂
    · have h := vladimirov_H_zero_complexCovariant
        (tensorProdRep leftWeylRep rightWeylRep) W hspec hP 2 1 symplecticSL2C
        (fun i => (α₁ i, α₂ i))
      rw [h]
      exact sum_tensorProdRep_right_two leftWeylRep rightWeylRep symplecticSL2C rfl
        (fun β => vladimirov_H W 2 β 0) α₁ α₂
  have hα : α = fun i => ((α i).1, (α i).2) := rfl
  have h1 := h_left (fun i => (α i).2) (fun i => (α i).1)
  have h2 := h_right (fun i => (α (Fin.rev i)).1) (fun i => (α i).2)
  rw [hα, h1, h2]
  have h_rev : (fun i : Fin 2 => ((α (Fin.rev i)).1, (α (Fin.rev i)).2)) = α ∘ Fin.rev := rfl
  rw [h_rev]
  ring

theorem fourVectorSpinor_wightman_spin_statistics_unconditional
    (W : WightmanFamily (Fin 2 × Fin 2))
    (hspec : ZeroMomentumSpectrumCondition W)
    (hP : PoincareCovariant (tensorProdRep leftWeylRep rightWeylRep) W)
    {η : ℂ} (hloc : WeakLocality η W)
    (h_nondeg : ∃ (α : Fin 2 → Fin 2 × Fin 2) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ),
      W 2 α f ≠ 0) :
    η = 1 :=
  spin_statistics_of_vladimirov_H_zero_twoPointIndexExchange hspec hloc
    (vladimirov_H_zero_twoPointIndexExchange_tensorProd_weyl W hspec hP) h_nondeg

theorem fourVectorSpinor_os_spin_statistics_any_nPoint_unconditional
    {S : StarStructure (tensorProdRep leftWeylRep rightWeylRep)}
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 × Fin 2)}
    (P : OSReconstructedWightman (tensorProdRep leftWeylRep rightWeylRep) S η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 2 × Fin 2)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  have h2_zero : ∀ (β : Fin 2 → Fin 2 × Fin 2) (g : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ),
      P.W 2 β g = 0 :=
    wightman_twoPoint_eq_zero_of_vladimirov_H_zero_twoPointIndexExchange
      P.spectrum P.weakLocality
      (vladimirov_H_zero_twoPointIndexExchange_tensorProd_weyl P.W P.spectrum P.poincare)
      h_wrong
  exact hf (wightman_eq_zero_of_twoPoint_eq_zero_of_positivity
    S P.W P.spectrum P.positivity h2_zero n hn α f)

theorem OSAxioms.twoPoint_eq_eta_mul_rev
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) {δ : ℂ} (hδ : R.HasPTScalar δ)
    (α : Fin 2 → ι) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    𝒮 2 α x = η * 𝒮 2 (α ∘ Fin.rev) x := by
  rw [← osTranslationInvariant_neg_rev_two hOS.os1_translation α x hx]
  have h := hOS.os3_symmetry 2 α x hx
  rw [two_mul_two_sub_one_div_two, pow_one] at h
  have hsq : R.σ (-1, 1) * R.σ (-1, 1) = (1 : Matrix ι ι ℂ) := by
    rw [← map_mul]
    have h1 : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = 1 :=
      Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
    rw [h1, map_one]
  have h00 := congr_fun (congr_fun hsq (α 0)) (α 0)
  rw [hδ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at h00
  have h_prod : ∀ β : Fin 2 → ι,
      (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) = if α = β then 1 else 0 := by
    intro β
    rw [hδ]
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, h00]
    · rw [ite_eq_right hab]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact hab (funext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
  simp_rw [h_prod] at h
  simpa using h

lemma osKernel_onePoint_chiralDoubleStarStructure_inl
    {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj)
    (𝒮 : SchwingerFamily (ι ⊕ ι)) (c : ι) (y : posOrderedEuclidN 1) :
    osKernel (chiralDoubleStarStructure R hR) 𝒮
      ⟨1, (fun _ => Sum.inl c, y)⟩ ⟨1, (fun _ => Sum.inl c, y)⟩ =
      𝒮 2 ![Sum.inr c, Sum.inl c] (osConcatPoint 1 1 y.val y.val) := by
  unfold osKernel
  dsimp only
  have h_term : ∀ β : Fin 1 → ι ⊕ ι,
      (∏ i : Fin 1, (chiralDoubleStarStructure R hR).C (Sum.inl c) (β i)) *
        𝒮 (1 + 1) (osConcatIdx 1 1 β (fun _ => Sum.inl c))
          (osConcatPoint 1 1 y.val y.val) =
      if β = (fun _ => Sum.inr c) then
        𝒮 2 ![Sum.inr c, Sum.inl c] (osConcatPoint 1 1 y.val y.val)
      else 0 := by
    intro β
    rw [Fin.prod_univ_one]
    by_cases hβ : β = fun _ => Sum.inr c
    · subst hβ
      simp only [↓reduceIte, chiralDoubleStarStructure, Matrix.fromBlocks_apply₁₂,
        Matrix.one_apply_eq, one_mul]
      congr 1
      ext i
      fin_cases i <;> rfl
    · rw [ite_eq_right hβ]
      have hβ0 : β 0 ≠ Sum.inr c := by
        intro hc
        apply hβ
        ext i
        rw [Subsingleton.elim i 0, hc]
      have hC : (chiralDoubleStarStructure R hR).C (Sum.inl c) (β 0) = 0 := by
        rcases h0 : β 0 with a | a
        · rfl
        · change (1 : Matrix ι ι ℂ) c a = 0
          refine Matrix.one_apply_ne (fun hca => hβ0 ?_)
          rw [h0, hca]
      rw [hC, zero_mul]
  simp_rw [h_term]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

lemma osKernel_onePoint_chiralDoubleStarStructure_inr
    {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj)
    (𝒮 : SchwingerFamily (ι ⊕ ι)) (c : ι) (y : posOrderedEuclidN 1) :
    osKernel (chiralDoubleStarStructure R hR) 𝒮
      ⟨1, (fun _ => Sum.inr c, y)⟩ ⟨1, (fun _ => Sum.inr c, y)⟩ =
      𝒮 2 ![Sum.inl c, Sum.inr c] (osConcatPoint 1 1 y.val y.val) := by
  unfold osKernel
  dsimp only
  have h_term : ∀ β : Fin 1 → ι ⊕ ι,
      (∏ i : Fin 1, (chiralDoubleStarStructure R hR).C (Sum.inr c) (β i)) *
        𝒮 (1 + 1) (osConcatIdx 1 1 β (fun _ => Sum.inr c))
          (osConcatPoint 1 1 y.val y.val) =
      if β = (fun _ => Sum.inl c) then
        𝒮 2 ![Sum.inl c, Sum.inr c] (osConcatPoint 1 1 y.val y.val)
      else 0 := by
    intro β
    rw [Fin.prod_univ_one]
    by_cases hβ : β = fun _ => Sum.inl c
    · subst hβ
      simp only [↓reduceIte, chiralDoubleStarStructure, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply_eq, one_mul]
      congr 1
      ext i
      fin_cases i <;> rfl
    · rw [ite_eq_right hβ]
      have hβ0 : β 0 ≠ Sum.inl c := by
        intro hc
        apply hβ
        ext i
        rw [Subsingleton.elim i 0, hc]
      have hC : (chiralDoubleStarStructure R hR).C (Sum.inr c) (β 0) = 0 := by
        rcases h0 : β 0 with a | a
        · change (1 : Matrix ι ι ℂ) c a = 0
          refine Matrix.one_apply_ne (fun hca => hβ0 ?_)
          rw [h0, hca]
        · rfl
      rw [hC, zero_mul]
  simp_rw [h_term]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

lemma osKernel_self_re_nonneg_and_eq_ofReal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) :
    0 ≤ (osKernel S D.𝒮 A A).re ∧ osKernel S D.𝒮 A A = ((osKernel S D.𝒮 A A).re : ℂ) := by
  have h_pos := D.positivity (Finsupp.single A 1)
  have h_single : osPreInner S D.𝒮 (Finsupp.single A 1) (Finsupp.single A 1) =
      osKernel S D.𝒮 A A := by
    unfold osPreInner
    simp
  rw [h_single] at h_pos
  have h_symm := osKernel_conj_symm S D.𝒮 D.hermiticity A A
  refine ⟨h_pos, ?_⟩
  exact (Complex.conj_eq_iff_re.mp h_symm).symm

theorem osKernel_onePoint_eq_zero_of_chiralDoubleStarStructure_of_eta_ne_one
    {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj)
    {δ : ℂ} (hδ : R.HasPTScalar δ) (hε : R.HasSpinParity 1)
    {η : ℂ} {𝒮 : SchwingerFamily (ι ⊕ ι)}
    (hOS : OSAxioms (directSumRep R (chiralSwapRep R)) (chiralDoubleStarStructure R hR) η 𝒮)
    (hη : η ≠ 1) (γ : ι ⊕ ι) (y : posOrderedEuclidN 1) :
    osKernel (chiralDoubleStarStructure R hR) 𝒮 ⟨1, (fun _ => γ, y)⟩ ⟨1, (fun _ => γ, y)⟩ = 0 := by
  have h_pair : ∀ c : ι,
      osKernel (chiralDoubleStarStructure R hR) 𝒮
        ⟨1, (fun _ => Sum.inl c, y)⟩ ⟨1, (fun _ => Sum.inl c, y)⟩ = 0 ∧
      osKernel (chiralDoubleStarStructure R hR) 𝒮
        ⟨1, (fun _ => Sum.inr c, y)⟩ ⟨1, (fun _ => Sum.inr c, y)⟩ = 0 := by
    intro c
    have hsq : R.σ (-1, 1) * R.σ (-1, 1) = (1 : Matrix ι ι ℂ) := by
      rw [← map_mul]
      have h1 : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = 1 :=
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      rw [h1, map_one]
    have hcc := congr_fun (congr_fun hsq c) c
    rw [hδ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at hcc
    have h_inv : R.σ (1, -1) = δ • (1 : Matrix ι ι ℂ) := by
      have h_mul : R.σ (-1, 1) * R.σ (1, -1) = (1 : Matrix ι ι ℂ) := by
        rw [← map_mul]
        have h11 : ((-1 : SL2C), (1 : SL2C)) * (1, -1) = (-1, -1) :=
          Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        rw [h11, hε.1, one_smul]
      calc R.σ (1, -1) = ((δ * δ) • (1 : Matrix ι ι ℂ)) * R.σ (1, -1) := by
            rw [← sq, hcc, one_smul, Matrix.one_mul]
        _ = (δ • (1 : Matrix ι ι ℂ)) * ((δ • (1 : Matrix ι ι ℂ)) * R.σ (1, -1)) := by
            simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, mul_smul]
        _ = (δ • (1 : Matrix ι ι ℂ)) * (1 : Matrix ι ι ℂ) := by
            rw [← hδ, h_mul]
        _ = δ • (1 : Matrix ι ι ℂ) := Matrix.mul_one _
    have h_pt_direct : (directSumRep R (chiralSwapRep R)).HasPTScalar δ := by
      ext (a₁ | a₂) (b₁ | b₂)
      · change Matrix.fromBlocks (R.σ (-1, 1)) 0 0 (R.σ (1, -1))
          (Sum.inl a₁) (Sum.inl b₁) = _
        rw [hδ]
        simp [Matrix.one_apply]
      · change Matrix.fromBlocks (R.σ (-1, 1)) 0 0 (R.σ (1, -1))
          (Sum.inl a₁) (Sum.inr b₂) = _
        simp
      · change Matrix.fromBlocks (R.σ (-1, 1)) 0 0 (R.σ (1, -1))
          (Sum.inr a₂) (Sum.inl b₁) = _
        simp
      · change Matrix.fromBlocks (R.σ (-1, 1)) 0 0 (R.σ (1, -1))
          (Sum.inr a₂) (Sum.inr b₂) = _
        rw [h_inv]
        simp [Matrix.one_apply]
    set u := osKernel (chiralDoubleStarStructure R hR) 𝒮
      ⟨1, (fun _ => Sum.inl c, y)⟩ ⟨1, (fun _ => Sum.inl c, y)⟩
    set v := osKernel (chiralDoubleStarStructure R hR) 𝒮
      ⟨1, (fun _ => Sum.inr c, y)⟩ ⟨1, (fun _ => Sum.inr c, y)⟩
    have hu := osKernel_self_re_nonneg_and_eq_ofReal hOS.toReflectionPositiveData
      ⟨1, (fun _ => Sum.inl c, y)⟩
    have hv := osKernel_self_re_nonneg_and_eq_ofReal hOS.toReflectionPositiveData
      ⟨1, (fun _ => Sum.inr c, y)⟩
    change 0 ≤ u.re ∧ u = (u.re : ℂ) at hu
    change 0 ≤ v.re ∧ v = (v.re : ℂ) at hv
    have h_ord : osConcatPoint 1 1 y.val y.val ∈ orderedEuclidN 2 :=
      osConcatPoint_mem_orderedEuclidN 1 1 y.property y.property
    have huv : u = η * v := by
      change osKernel (chiralDoubleStarStructure R hR) 𝒮
        ⟨1, (fun _ => Sum.inl c, y)⟩ ⟨1, (fun _ => Sum.inl c, y)⟩ =
        η * osKernel (chiralDoubleStarStructure R hR) 𝒮
          ⟨1, (fun _ => Sum.inr c, y)⟩ ⟨1, (fun _ => Sum.inr c, y)⟩
      rw [osKernel_onePoint_chiralDoubleStarStructure_inl,
          osKernel_onePoint_chiralDoubleStarStructure_inr]
      have h_rev : (![Sum.inr c, Sum.inl c] : Fin 2 → ι ⊕ ι) ∘ Fin.rev =
          ![Sum.inl c, Sum.inr c] := finTwo_comp_rev_vecCons (Sum.inr c) (Sum.inl c)
      rw [← h_rev]
      exact hOS.twoPoint_eq_eta_mul_rev h_pt_direct ![Sum.inr c, Sum.inl c] h_ord
    have hvu : v = η * u := by
      change osKernel (chiralDoubleStarStructure R hR) 𝒮
        ⟨1, (fun _ => Sum.inr c, y)⟩ ⟨1, (fun _ => Sum.inr c, y)⟩ =
        η * osKernel (chiralDoubleStarStructure R hR) 𝒮
          ⟨1, (fun _ => Sum.inl c, y)⟩ ⟨1, (fun _ => Sum.inl c, y)⟩
      rw [osKernel_onePoint_chiralDoubleStarStructure_inr,
          osKernel_onePoint_chiralDoubleStarStructure_inl]
      have h_rev : (![Sum.inl c, Sum.inr c] : Fin 2 → ι ⊕ ι) ∘ Fin.rev =
          ![Sum.inr c, Sum.inl c] := finTwo_comp_rev_vecCons (Sum.inl c) (Sum.inr c)
      rw [← h_rev]
      exact hOS.twoPoint_eq_eta_mul_rev h_pt_direct ![Sum.inl c, Sum.inr c] h_ord
    by_cases hη_neg : η = -1
    · have h_re : u.re = -v.re := by
        rw [huv, hη_neg]
        simp
      have hu_re : u.re = 0 := by linarith [hu.1, hv.1, h_re]
      have hv_re : v.re = 0 := by linarith [hu.1, hv.1, h_re]
      exact ⟨by rw [hu.2, hu_re, Complex.ofReal_zero],
             by rw [hv.2, hv_re, Complex.ofReal_zero]⟩
    · have h_sq : (1 - η ^ 2) * u = 0 := by
        calc (1 - η ^ 2) * u = u - η * (η * u) := by ring
          _ = u - η * v := by rw [← hvu]
          _ = 0 := by rw [← huv, sub_self]
      have h_ne : 1 - η ^ 2 ≠ 0 := by
        intro h0
        have h_eq : η ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        rcases sq_eq_one_iff.mp h_eq with h1 | h2
        · exact hη h1
        · exact hη_neg h2
      have hu0 : u = 0 := (mul_eq_zero.mp h_sq).resolve_left h_ne
      have hv0 : v = 0 := by rw [hvu, hu0, mul_zero]
      exact ⟨hu0, hv0⟩
  rcases γ with c | c
  · exact (h_pair c).1
  · exact (h_pair c).2

theorem all_nPoint_eq_zero_of_chiralDoubleStarStructure_of_eta_ne_one
    {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj)
    {δ : ℂ} (hδ : R.HasPTScalar δ) (hε : R.HasSpinParity 1)
    {η : ℂ} {𝒮 : SchwingerFamily (ι ⊕ ι)}
    (P : OSReconstructedWightman (directSumRep R (chiralSwapRep R))
      (chiralDoubleStarStructure R hR) η 𝒮)
    (hη : η ≠ 1) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι ⊕ ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι ⊕ ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι ⊕ ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h1 : ∀ (γ : ι ⊕ ι) (y : posOrderedEuclidN 1),
      osKernel (chiralDoubleStarStructure R hR) 𝒮 ⟨1, (fun _ => γ, y)⟩ ⟨1, (fun _ => γ, y)⟩ = 0 :=
    osKernel_onePoint_eq_zero_of_chiralDoubleStarStructure_of_eta_ne_one hR hδ hε P.osAxioms hη
  have h_schw : ∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι ⊕ ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0 :=
    fun n hn α x hx =>
      schwinger_eq_zero_of_onePoint_osKernel_eq_zero P.osData P.osAxioms.os1_translation h1
        n hn α hx
  have h2 : ∀ (β : Fin 2 → ι ⊕ ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 :=
    fun β y hy => h_schw 2 (by omega) β y hy
  exact ⟨h_schw,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

lemma spinorTensorRep_sigma_neg_one_one (m₁ m₂ : ℕ)
    (a b : (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
    (spinorTensorRep m₁ m₂).σ (-1, 1) a b =
      if b = a then (-1 : ℂ) ^ m₁ else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  change (∏ k : Fin m₁, (-1 : SL2C).1 (a₁ k) (b₁ k)) *
      (∏ k : Fin m₂, (1 : SL2C).1 (a₂ k) (b₂ k)) =
    if (b₁, b₂) = (a₁, a₂) then (-1 : ℂ) ^ m₁ else 0
  have h1 : (∏ k : Fin m₁, (-1 : SL2C).1 (a₁ k) (b₁ k)) =
      if b₁ = a₁ then (-1 : ℂ) ^ m₁ else 0 := by
    by_cases h : b₁ = a₁
    · subst h
      simp [Finset.prod_const]
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, a₁ k ≠ b₁ k := by
        by_contra hc
        push Not at hc
        exact h (funext hc).symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      change -((1 : Matrix (Fin 2) (Fin 2) ℂ) (a₁ k) (b₁ k)) = 0
      rw [Matrix.one_apply_ne hk, neg_zero]
  have h2 : (∏ k : Fin m₂, (1 : SL2C).1 (a₂ k) (b₂ k)) =
      if b₂ = a₂ then 1 else 0 := by
    by_cases h : b₂ = a₂
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, a₂ k ≠ b₂ k := by
        by_contra hc
        push Not at hc
        exact h (funext hc).symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      exact Matrix.one_apply_ne hk
  rw [h1, h2]
  by_cases h₁ : b₁ = a₁ <;> by_cases h₂ : b₂ = a₂ <;> simp [h₁, h₂, Prod.ext_iff]

lemma chiralSwap_spinorTensorRep_sigma_neg_one_one (m₁ m₂ : ℕ)
    (a b : (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
    (chiralSwapRep (spinorTensorRep m₁ m₂)).σ (-1, 1) a b =
      if b = a then (-1 : ℂ) ^ m₂ else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  change (∏ k : Fin m₁, (1 : SL2C).1 (a₁ k) (b₁ k)) *
      (∏ k : Fin m₂, (-1 : SL2C).1 (a₂ k) (b₂ k)) =
    if (b₁, b₂) = (a₁, a₂) then (-1 : ℂ) ^ m₂ else 0
  have h1 : (∏ k : Fin m₁, (1 : SL2C).1 (a₁ k) (b₁ k)) =
      if b₁ = a₁ then 1 else 0 := by
    by_cases h : b₁ = a₁
    · subst h; simp
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, a₁ k ≠ b₁ k := by
        by_contra hc; push Not at hc; exact h (funext hc).symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  have h2 : (∏ k : Fin m₂, (-1 : SL2C).1 (a₂ k) (b₂ k)) =
      if b₂ = a₂ then (-1 : ℂ) ^ m₂ else 0 := by
    by_cases h : b₂ = a₂
    · subst h; simp [Finset.prod_const]
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, a₂ k ≠ b₂ k := by
        by_contra hc; push Not at hc; exact h (funext hc).symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      change -((1 : Matrix (Fin 2) (Fin 2) ℂ) (a₂ k) (b₂ k)) = 0
      rw [Matrix.one_apply_ne hk, neg_zero]
  rw [h1, h2]
  by_cases h₁ : b₁ = a₁ <;> by_cases h₂ : b₂ = a₂ <;> simp [h₁, h₂, Prod.ext_iff]

theorem vladimirov_H_zero_spinorTensorBispinor_mixed_eq_zero_of_odd
    (m₁ m₂ : ℕ) (hm : Odd (m₁ + m₂))
    (W : WightmanFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2))))
    (hspec : ZeroMomentumSpectrumCondition W)
    (hP : PoincareCovariant
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂))) W)
    (a b : (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
    vladimirov_H W 2 ![Sum.inl a, Sum.inr b] 0 = 0 ∧
    vladimirov_H W 2 ![Sum.inr a, Sum.inl b] 0 = 0 := by
  let R := directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂))
  have h_pow : (-1 : ℂ) ^ m₁ * (-1 : ℂ) ^ m₂ = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow hm
  have h_pow' : (-1 : ℂ) ^ m₂ * (-1 : ℂ) ^ m₁ = -1 := by
    rw [mul_comm, h_pow]
  constructor
  · have h_cov := vladimirov_H_zero_complexCovariant R W hspec hP 2 (-1) 1
      ![Sum.inl a, Sum.inr b]
    have h_prod : ∀ β : Fin 2 → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
        ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)),
        (∏ i : Fin 2, R.σ (-1, 1) (![Sum.inl a, Sum.inr b] i) (β i)) =
          if β = ![Sum.inl a, Sum.inr b] then -1 else 0 := by
      intro β
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : R.σ (-1, 1) (Sum.inl a) (β 0) =
          if β 0 = Sum.inl a then (-1 : ℂ) ^ m₁ else 0 := by
        rcases hβ0 : β 0 with x | x
        · change (spinorTensorRep m₁ m₂).σ (-1, 1) a x =
            if Sum.inl x = Sum.inl a then (-1 : ℂ) ^ m₁ else 0
          rw [spinorTensorRep_sigma_neg_one_one]
          by_cases hax : x = a <;> simp [hax]
        · simp [R, directSumRep]
      have h1 : R.σ (-1, 1) (Sum.inr b) (β 1) =
          if β 1 = Sum.inr b then (-1 : ℂ) ^ m₂ else 0 := by
        rcases hβ1 : β 1 with y | y
        · simp [R, directSumRep]
        · change (chiralSwapRep (spinorTensorRep m₁ m₂)).σ (-1, 1) b y =
            if Sum.inr y = Sum.inr b then (-1 : ℂ) ^ m₂ else 0
          rw [chiralSwap_spinorTensorRep_sigma_neg_one_one]
          by_cases hby : y = b <;> simp [hby]
      rw [h0, h1]
      by_cases hβ : β = ![Sum.inl a, Sum.inr b]
      · subst hβ; simp [h_pow]
      · rw [ite_eq_right hβ]
        by_cases h0' : β 0 = Sum.inl a
        · have h1' : β 1 ≠ Sum.inr b := by
            intro hc; apply hβ; rw [finTwo_eq_vecCons β, h0', hc]
          simp [h0', h1']
        · simp [h0']
    simp_rw [h_prod, ite_mul, neg_one_mul, zero_mul] at h_cov
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at h_cov
    linear_combination (1 / 2 : ℂ) * h_cov
  · have h_cov := vladimirov_H_zero_complexCovariant R W hspec hP 2 (-1) 1
      ![Sum.inr a, Sum.inl b]
    have h_prod : ∀ β : Fin 2 → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
        ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)),
        (∏ i : Fin 2, R.σ (-1, 1) (![Sum.inr a, Sum.inl b] i) (β i)) =
          if β = ![Sum.inr a, Sum.inl b] then -1 else 0 := by
      intro β
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : R.σ (-1, 1) (Sum.inr a) (β 0) =
          if β 0 = Sum.inr a then (-1 : ℂ) ^ m₂ else 0 := by
        rcases hβ0 : β 0 with x | x
        · simp [R, directSumRep]
        · change (chiralSwapRep (spinorTensorRep m₁ m₂)).σ (-1, 1) a x =
            if Sum.inr x = Sum.inr a then (-1 : ℂ) ^ m₂ else 0
          rw [chiralSwap_spinorTensorRep_sigma_neg_one_one]
          by_cases hax : x = a <;> simp [hax]
      have h1 : R.σ (-1, 1) (Sum.inl b) (β 1) =
          if β 1 = Sum.inl b then (-1 : ℂ) ^ m₁ else 0 := by
        rcases hβ1 : β 1 with y | y
        · change (spinorTensorRep m₁ m₂).σ (-1, 1) b y =
            if Sum.inl y = Sum.inl b then (-1 : ℂ) ^ m₁ else 0
          rw [spinorTensorRep_sigma_neg_one_one]
          by_cases hby : y = b <;> simp [hby]
        · simp [R, directSumRep]
      rw [h0, h1]
      by_cases hβ : β = ![Sum.inr a, Sum.inl b]
      · subst hβ; simp [h_pow']
      · rw [ite_eq_right hβ]
        by_cases h0' : β 0 = Sum.inr a
        · have h1' : β 1 ≠ Sum.inl b := by
            intro hc; apply hβ; rw [finTwo_eq_vecCons β, h0', hc]
          simp [h0', h1']
        · simp [h0']
    simp_rw [h_prod, ite_mul, neg_one_mul, zero_mul] at h_cov
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at h_cov
    linear_combination (1 / 2 : ℂ) * h_cov

lemma vladimirovKernel_onePoint_chiralDoubleStarStructure
    {R : HolomorphicLorentzRep ι} (hR : R.HasRealConj)
    {W : WightmanFamily (ι ⊕ ι)} (hspec : ZeroMomentumSpectrumCondition W) (c : ι) :
    vladimirovKernel (chiralDoubleStarStructure R hR) W 1 1
      (fun _ => Sum.inl c) (fun _ => Sum.inl c) =
      vladimirov_H W 2 ![Sum.inr c, Sum.inl c] 0 ∧
    vladimirovKernel (chiralDoubleStarStructure R hR) W 1 1
      (fun _ => Sum.inr c) (fun _ => Sum.inr c) =
      vladimirov_H W 2 ![Sum.inl c, Sum.inr c] 0 := by
  let y0 : posOrderedEuclidN 1 :=
    ⟨euclidOrderedBasePoint 1, euclidOrderedBasePoint_mem_posOrderedEuclidN 1⟩
  let A_inl : OSConfig (ι ⊕ ι) := ⟨1, (fun _ => Sum.inl c, y0)⟩
  let A_inr : OSConfig (ι ⊕ ι) := ⟨1, (fun _ => Sum.inr c, y0)⟩
  constructor
  · have h_kern := (osKernel_vladimirovSchwinger (chiralDoubleStarStructure R hR)
      hspec A_inl A_inl).symm
    have h_inl := osKernel_onePoint_chiralDoubleStarStructure_inl hR
      (vladimirovSchwinger W) c y0
    exact h_kern.trans (h_inl.trans (vladimirovSchwinger_eq_zero_eval hspec 2 _ _))
  · have h_kern := (osKernel_vladimirovSchwinger (chiralDoubleStarStructure R hR)
      hspec A_inr A_inr).symm
    have h_inr := osKernel_onePoint_chiralDoubleStarStructure_inr hR
      (vladimirovSchwinger W) c y0
    exact h_kern.trans (h_inr.trans (vladimirovSchwinger_eq_zero_eval hspec 2 _ _))

theorem spinorTensorBispinor_os_spin_statistics_any_nPoint_unconditional
    (m₁ m₂ : ℕ) {η : ℂ}
    {𝒮 : SchwingerFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))}
    (P : SpinorTensorBispinorOSReconstructedWightman m₁ m₂ η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n)
      (α : Fin n → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
        ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) := by
  rcases Nat.even_or_odd (m₁ + m₂) with heven | hodd
  · rw [Even.neg_one_pow heven]
    by_contra hη
    rcases h_nondeg with ⟨n, hn, α, f, hf⟩
    exact hf ((all_nPoint_eq_zero_of_chiralDoubleStarStructure_of_eta_ne_one
      (spinorTensorRep_hasRealConj m₁ m₂) (spinorTensorRep_hasPTScalar m₁ m₂)
      (by simpa only [Even.neg_one_pow heven] using spinorTensorRep_spinParity m₁ m₂)
      P hη).2.2.1 n hn α f)
  · exfalso
    rcases h_nondeg with ⟨n, hn, α, f, hf⟩
    refine hf (wightman_eq_zero_of_onePoint_vladimirovKernel_eq_zero
      (spinorTensorBispinorStarStructure m₁ m₂) P.W P.spectrum P.positivity (fun γ => ?_) n hn α f)
    unfold spinorTensorBispinorStarStructure
    rcases γ with c | c
    · rw [(vladimirovKernel_onePoint_chiralDoubleStarStructure
          (spinorTensorRep_hasRealConj m₁ m₂) P.spectrum c).1]
      exact (vladimirov_H_zero_spinorTensorBispinor_mixed_eq_zero_of_odd
        m₁ m₂ hodd P.W P.spectrum P.poincare c c).2
    · rw [(vladimirovKernel_onePoint_chiralDoubleStarStructure
          (spinorTensorRep_hasRealConj m₁ m₂) P.spectrum c).2]
      exact (vladimirov_H_zero_spinorTensorBispinor_mixed_eq_zero_of_odd
        m₁ m₂ hodd P.W P.spectrum P.poincare c c).1

theorem spinorTensorBispinor_os_spin_statistics_unconditional
    (m₁ m₂ : ℕ) {η : ℂ}
    {𝒮 : SchwingerFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))}
    (P : SpinorTensorBispinorOSReconstructedWightman m₁ m₂ η 𝒮)
    (h_nondeg : ∃ (α : Fin 2 → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
      (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) := by
  rcases h_nondeg with ⟨α, f, hf⟩
  exact spinorTensorBispinor_os_spin_statistics_any_nPoint_unconditional m₁ m₂ P
    ⟨2, by omega, α, f, hf⟩

omit [Fintype ι] [DecidableEq ι] in
lemma osConfig_mk_eq {n : ℕ} {α₁ α₂ : Fin n → ι}
    {x₁ x₂ : posOrderedEuclidN n} (hα : α₁ = α₂) (hx : x₁.val = x₂.val) :
    (⟨n, (α₁, x₁)⟩ : OSConfig ι) = ⟨n, (α₂, x₂)⟩ := by
  subst hα
  exact osConfig_mk_eq_of_val_eq hx

lemma osPrependPoint_timeShift (n : ℕ) (x₀ : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) (τ : ℝ) :
    (fun k => osPrependPoint n x₀ x k + euclidTimeVec τ) =
      osPrependPoint n (x₀ + euclidTimeVec τ) x := by
  ext k μ
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [osPrependPoint]
  · simp only [osPrependPoint, Fin.cons_succ, Pi.add_apply]
    have h0 : euclidTimeVec τ 0 = τ := by simp [euclidTimeVec]
    rw [h0, euclidTimeVec_add]
    simp only [Pi.add_apply]
    ring

lemma osPrependPoint_spatialShift (n : ℕ) (x₀ : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ)
    (a : Fin 3 → ℝ) :
    (fun k => osPrependPoint n x₀ x k + euclidSpatialVec a) =
      osPrependPoint n (x₀ + euclidSpatialVec a) (fun i => x i + euclidSpatialVec a) := by
  ext k μ
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [osPrependPoint]
  · simp only [osPrependPoint, Fin.cons_succ, Pi.add_apply, euclidSpatialVec_zero_apply, add_zero]
    ring

lemma time_pos_of_add_euclidTimeVec {x₀ : Fin 4 → ℝ} (hx₀ : 0 < x₀ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < (x₀ + euclidTimeVec τ) 0 := by
  simp only [Pi.add_apply, euclidTimeVec, ↓reduceIte]
  linarith

lemma time_pos_of_add_euclidSpatialVec {x₀ : Fin 4 → ℝ} (hx₀ : 0 < x₀ 0) (a : Fin 3 → ℝ) :
    0 < (x₀ + euclidSpatialVec a) 0 := by
  simpa [euclidSpatialVec] using hx₀

omit [Fintype ι] [DecidableEq ι] in
theorem osConfigTimeShift_osFieldPrependConfig (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig ι) :
    osConfigTimeShift τ hτ (osFieldPrependConfig α₀ x₀ hx₀ A) =
      osFieldPrependConfig α₀ (x₀ + euclidTimeVec τ)
        (time_pos_of_add_euclidTimeVec hx₀ hτ) A := by
  rcases A with ⟨n, α, x, hx⟩
  dsimp [osConfigTimeShift, osFieldPrependConfig]
  apply osConfig_mk_eq_of_val_eq
  exact osPrependPoint_timeShift n x₀ x τ

omit [Fintype ι] [DecidableEq ι] in
theorem osConfigSpatialShift_osFieldPrependConfig (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (a : Fin 3 → ℝ) (A : OSConfig ι) :
    osConfigSpatialShift a (osFieldPrependConfig α₀ x₀ hx₀ A) =
      osFieldPrependConfig α₀ (x₀ + euclidSpatialVec a)
        (time_pos_of_add_euclidSpatialVec hx₀ a) (osConfigSpatialShift a A) := by
  rcases A with ⟨n, α, x, hx⟩
  dsimp [osConfigSpatialShift, osFieldPrependConfig]
  apply osConfig_mk_eq_of_val_eq
  exact osPrependPoint_spatialShift n x₀ x a

theorem osTimeShiftLM_comp_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (osTimeShiftLM D τ hτ).comp (osFieldPrependLM D α₀ x₀ hx₀) =
      osFieldPrependLM D α₀ (x₀ + euclidTimeVec τ)
        (time_pos_of_add_euclidTimeVec hx₀ hτ) := by
  unfold osTimeShiftLM osFieldPrependLM
  rw [← osLiftConfigMap_comp]
  congr 1
  ext A : 1
  exact osConfigTimeShift_osFieldPrependConfig α₀ x₀ hx₀ τ hτ A

theorem osTimeShiftLM_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    osTimeShiftLM D τ hτ (osFieldPrependLM D α₀ x₀ hx₀ Ψ) =
      osFieldPrependLM D α₀ (x₀ + euclidTimeVec τ)
        (time_pos_of_add_euclidTimeVec hx₀ hτ) Ψ := by
  rw [← LinearMap.comp_apply, osTimeShiftLM_comp_osFieldPrependLM]

theorem osSpatialTranslateLM_comp_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (a : Fin 3 → ℝ) :
    (osSpatialTranslateLM D a).comp (osFieldPrependLM D α₀ x₀ hx₀) =
      (osFieldPrependLM D α₀ (x₀ + euclidSpatialVec a)
        (time_pos_of_add_euclidSpatialVec hx₀ a)).comp (osSpatialTranslateLM D a) := by
  unfold osSpatialTranslateLM osFieldPrependLM
  rw [← osLiftConfigMap_comp, ← osLiftConfigMap_comp]
  congr 1
  ext A : 1
  exact osConfigSpatialShift_osFieldPrependConfig α₀ x₀ hx₀ a A

theorem osSpatialTranslateLM_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (a : Fin 3 → ℝ) (Ψ : OSPreHilbertSpace D) :
    osSpatialTranslateLM D a (osFieldPrependLM D α₀ x₀ hx₀ Ψ) =
      osFieldPrependLM D α₀ (x₀ + euclidSpatialVec a)
        (time_pos_of_add_euclidSpatialVec hx₀ a) (osSpatialTranslateLM D a Ψ) := by
  rw [← LinearMap.comp_apply, osSpatialTranslateLM_comp_osFieldPrependLM, LinearMap.comp_apply]

theorem osContractionSemigroup_toOSHilbert_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    osContractionSemigroup D hcontr τ hτ
      (toOSHilbert D (osFieldPrependLM D α₀ x₀ hx₀ Ψ)) =
      toOSHilbert D (osFieldPrependLM D α₀ (x₀ + euclidTimeVec τ)
        (time_pos_of_add_euclidTimeVec hx₀ hτ) Ψ) := by
  rw [osContractionSemigroup_toOSHilbert, osTimeShiftLM_osFieldPrependLM]

theorem osSpatialTranslate_toOSHilbert_osFieldPrependLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0)
    (a : Fin 3 → ℝ) (Ψ : OSPreHilbertSpace D) :
    osSpatialTranslate D htrans a
      (toOSHilbert D (osFieldPrependLM D α₀ x₀ hx₀ Ψ)) =
      toOSHilbert D (osFieldPrependLM D α₀ (x₀ + euclidSpatialVec a)
        (time_pos_of_add_euclidSpatialVec hx₀ a) (osSpatialTranslateLM D a Ψ)) := by
  rw [osSpatialTranslate_toOSHilbert, osSpatialTranslateLM_osFieldPrependLM]

def osTailPoint (n : ℕ) (x : Fin (n + 1) → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i => x (Fin.succ i) - euclidTimeVec (x 0 0)

@[simp]
lemma osPrependPoint_osTailPoint (n : ℕ) (x : Fin (n + 1) → Fin 4 → ℝ) :
    osPrependPoint n (x 0) (osTailPoint n x) = x := by
  ext k μ
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [osPrependPoint]
  · simp [osPrependPoint, osTailPoint]

@[simp]
lemma osTailPoint_osPrependPoint (n : ℕ) (x₀ : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) :
    osTailPoint n (osPrependPoint n x₀ x) = x := by
  ext i μ
  simp [osTailPoint, osPrependPoint]

lemma osTailPoint_mem_posOrderedEuclidN (n : ℕ)
    {x : Fin (n + 1) → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN (n + 1)) :
    osTailPoint n x ∈ posOrderedEuclidN n := by
  refine orderedEuclidN_pos_of_zero_pos n (fun i hi => ?_) (fun hn => ?_)
  · simp only [osTailPoint, Pi.sub_apply, euclidTimeVec, ↓reduceIte]
    have hlt : (Fin.succ i).val + 1 < n + 1 := by
      dsimp
      omega
    have h_eq : (⟨(Fin.succ i).val + 1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨i.val + 1, hi⟩ := by
      ext
      rfl
    have hstep := hx.2 (Fin.succ i) hlt
    rw [h_eq] at hstep
    linarith
  · simp only [osTailPoint, Pi.sub_apply, euclidTimeVec, ↓reduceIte]
    have hlt : (0 : Fin (n + 1)).val + 1 < n + 1 := by
      dsimp
      omega
    have h_eq : (⟨(0 : Fin (n + 1)).val + 1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨0, hn⟩ := by
      ext
      rfl
    have hstep := hx.2 0 hlt
    rw [h_eq] at hstep
    linarith

def osIteratedFieldPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    ∀ (n : ℕ) (_ : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → OSPreHilbertSpace D
  | 0, _, _, _ => osVacuumPre D
  | n + 1, α, x, hx =>
      osFieldPrependLM D (α 0) (x 0) (hx.1 0)
        (osIteratedFieldPre D n (Fin.tail α) (osTailPoint n x)
          (osTailPoint_mem_posOrderedEuclidN n hx))

@[simp]
lemma osIteratedFieldPre_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α : Fin 0 → ι) (x : Fin 0 → Fin 4 → ℝ)
    (hx : x ∈ posOrderedEuclidN 0) :
    osIteratedFieldPre D 0 α x hx = osVacuumPre D := rfl

@[simp]
lemma osIteratedFieldPre_succ {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (n : ℕ) (α : Fin (n + 1) → ι)
    (x : Fin (n + 1) → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN (n + 1)) :
    osIteratedFieldPre D (n + 1) α x hx =
      osFieldPrependLM D (α 0) (x 0) (hx.1 0)
        (osIteratedFieldPre D n (Fin.tail α) (osTailPoint n x)
          (osTailPoint_mem_posOrderedEuclidN n hx)) := rfl

theorem osIteratedFieldPre_eq_osBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n),
      osIteratedFieldPre D n α x hx = osBasisPre D ⟨n, (α, ⟨x, hx⟩)⟩
  | 0, α, x, hx => by
      dsimp [osIteratedFieldPre, osVacuumPre]
      congr 1
      unfold osVacuumConfig
      apply osConfig_mk_eq
      · ext i
        exact Fin.elim0 i
      · ext i μ
        exact Fin.elim0 i
  | n + 1, α, x, hx => by
      rw [osIteratedFieldPre_succ,
          osIteratedFieldPre_eq_osBasisPre D n (Fin.tail α) (osTailPoint n x)
            (osTailPoint_mem_posOrderedEuclidN n hx)]
      unfold osFieldPrependLM
      have h_lift := osLiftConfigMap_osBasisPre D
        (osFieldPrependConfig (α 0) (x 0) (hx.1 0))
        (⟨n, (Fin.tail α, ⟨osTailPoint n x, osTailPoint_mem_posOrderedEuclidN n hx⟩)⟩ :
          OSConfig ι)
      rw [h_lift]
      congr 1
      unfold osFieldPrependConfig
      dsimp only
      exact osConfig_mk_eq (Fin.cons_self_tail α) (osPrependPoint_osTailPoint n x)

def osIteratedFieldState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n) :
    OSHilbert D :=
  toOSHilbert D (osIteratedFieldPre D n α x hx)

theorem osIteratedFieldState_eq_osBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n) :
    osIteratedFieldState D n α x hx = osBasis D ⟨n, (α, ⟨x, hx⟩)⟩ := by
  unfold osIteratedFieldState osBasis
  rw [osIteratedFieldPre_eq_osBasisPre]

@[simp]
theorem inner_osVacuumPre_osIteratedFieldPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n) :
    ⟪osVacuumPre D, osIteratedFieldPre D n α x hx⟫_ℂ = D.𝒮 n α x := by
  rw [osIteratedFieldPre_eq_osBasisPre]
  exact inner_osVacuumPre_osBasisPre D ⟨n, (α, ⟨x, hx⟩)⟩

@[simp]
theorem inner_osVacuum_osIteratedFieldState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n) :
    ⟪osVacuum D, osIteratedFieldState D n α x hx⟫_ℂ = D.𝒮 n α x := by
  rw [osIteratedFieldState_eq_osBasis]
  exact inner_osVacuum_osBasis D ⟨n, (α, ⟨x, hx⟩)⟩

theorem osContractionSemigroup_osIteratedFieldState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup D hcontr τ hτ (osIteratedFieldState D n α x hx) =
      osIteratedFieldState D n α (fun i => x i + euclidTimeVec τ)
        (timeShift_mem_posOrderedEuclidN n hx hτ) := by
  rw [osIteratedFieldState_eq_osBasis, osIteratedFieldState_eq_osBasis]
  dsimp [osBasis]
  rw [osContractionSemigroup_toOSHilbert]
  unfold osTimeShiftLM
  rw [osLiftConfigMap_osBasisPre D _ (⟨n, (α, ⟨x, hx⟩)⟩ : OSConfig ι)]
  rfl

theorem osSpatialTranslate_osIteratedFieldState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n)
    (a : Fin 3 → ℝ) :
    osSpatialTranslate D htrans a (osIteratedFieldState D n α x hx) =
      osIteratedFieldState D n α (fun i => x i + euclidSpatialVec a)
        (spatialShift_mem_posOrderedEuclidN n hx a) := by
  rw [osIteratedFieldState_eq_osBasis, osIteratedFieldState_eq_osBasis]
  dsimp [osBasis]
  rw [osSpatialTranslate_toOSHilbert]
  unfold osSpatialTranslateLM
  rw [osLiftConfigMap_osBasisPre D _ (⟨n, (α, ⟨x, hx⟩)⟩ : OSConfig ι)]
  rfl

def osOneParticleState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    OSHilbert D :=
  toOSHilbert D (osFieldPrependLM D α₀ x₀ hx₀ (osVacuumPre D))

theorem osOneParticleState_eq_osBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    osOneParticleState D α₀ x₀ hx₀ =
      osBasis D ⟨1, (fun _ => α₀, ⟨fun _ => x₀, constOne_mem_posOrderedEuclidN hx₀⟩)⟩ := by
  unfold osOneParticleState osBasis
  rw [osFieldPrependLM_osVacuumPre]

@[simp]
theorem inner_osVacuum_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    ⟪osVacuum D, osOneParticleState D α₀ x₀ hx₀⟫_ℂ =
      D.𝒮 1 (fun _ => α₀) (fun _ => x₀) := by
  rw [osOneParticleState_eq_osBasis]
  exact inner_osVacuum_osBasis D
    ⟨1, (fun _ => α₀, ⟨fun _ => x₀, constOne_mem_posOrderedEuclidN hx₀⟩)⟩

theorem osContractionSemigroup_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup D hcontr τ hτ (osOneParticleState D α₀ x₀ hx₀) =
      osOneParticleState D α₀ (x₀ + euclidTimeVec τ)
        (time_pos_of_add_euclidTimeVec hx₀ hτ) :=
  osContractionSemigroup_toOSHilbert_osFieldPrependLM D hcontr α₀ x₀ hx₀ τ hτ (osVacuumPre D)

theorem osSpatialTranslate_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (a : Fin 3 → ℝ) :
    osSpatialTranslate D htrans a (osOneParticleState D α₀ x₀ hx₀) =
      osOneParticleState D α₀ (x₀ + euclidSpatialVec a)
        (time_pos_of_add_euclidSpatialVec hx₀ a) := by
  unfold osOneParticleState
  rw [osSpatialTranslate_toOSHilbert_osFieldPrependLM, osSpatialTranslateLM_vacuumPre]

theorem osSpinorRot_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSSpinorRotCovariant R D.𝒮)
    (U : SU2) (α₀ : ι) (x₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) :
    osSpinorRot D hrot U (osOneParticleState D α₀ x₀ hx₀) =
      ∑ β₀ : ι, osSpinorRotMatrix R U⁻¹ α₀ β₀ •
        osOneParticleState D β₀ (euclidRotApply U (su2Conj U) x₀)
          (by rw [euclidRotApply_su2Conj_time]; exact hx₀) := by
  unfold osOneParticleState
  rw [osSpinorRot_toOSHilbert, osSpinorRotLM_osFieldPrependLM, osSpinorRotLM_osVacuumPre,
      map_sum]
  refine Finset.sum_congr rfl (fun β₀ _ => ?_)
  exact (toOSHilbert D).map_smul _ _

theorem inner_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (α₀ α₁ : ι) (x₀ y₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (hy₀ : 0 < y₀ 0) :
    ⟪osOneParticleState D α₀ x₀ hx₀, osOneParticleState D α₁ y₀ hy₀⟫_ℂ =
      ∑ β₀ : ι, S.C α₀ β₀ *
        D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α₁))
          (osConcatPoint 1 1 (fun _ => x₀) (fun _ => y₀)) := by
  rw [osOneParticleState_eq_osBasis, osOneParticleState_eq_osBasis]
  rw [inner_osBasis D
    ⟨1, (fun _ => α₀, ⟨fun _ => x₀, constOne_mem_posOrderedEuclidN hx₀⟩)⟩
    ⟨1, (fun _ => α₁, ⟨fun _ => y₀, constOne_mem_posOrderedEuclidN hy₀⟩)⟩]
  unfold osKernel
  dsimp only
  rw [← (Equiv.funUnique (Fin 1) ι).sum_comp]
  refine Finset.sum_congr rfl (fun β₀ _ => ?_)
  rw [Fin.prod_univ_one]
  have hβ : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) ι) β₀) = β₀ := by
    ext i
    fin_cases i
    rfl
  rw [hβ]
  rfl

namespace OSHolomorphicSemigroup

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}

theorem complexSpacetimeStep_add (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮)
    (z₁ z₂ : ℂ) (h₁ : z₁ ∈ rightHalfPlane) (h₂ : z₂ ∈ rightHalfPlane)
    (a₁ a₂ : Fin 3 → ℝ) :
    ℰ.complexSpacetimeStep htrans (z₁ + z₂) (add_mem_rightHalfPlane h₁ h₂) (a₁ + a₂) =
      (ℰ.complexSpacetimeStep htrans z₁ h₁ a₁).comp
        (ℰ.complexSpacetimeStep htrans z₂ h₂ a₂) := by
  unfold complexSpacetimeStep
  rw [ℰ.map_add z₁ z₂ h₁ h₂, osSpatialTranslate_add]
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h_comm := ℰ.comm_spatial htrans a₁ z₂ h₂
  have h_comm_x := congrArg (fun L => L (osSpatialTranslate D htrans a₂ x)) h_comm
  dsimp at h_comm_x
  rw [← h_comm_x]

@[simp]
theorem complexSpacetimeStep_vacuum (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮)
    (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) :
    ℰ.complexSpacetimeStep htrans z hz a (osVacuum D) = osVacuum D := by
  unfold complexSpacetimeStep
  simp [osSpatialTranslate_vacuum, ℰ.vacuum]

theorem complexSpacetimeStep_real_eq (ℰ : OSHolomorphicSemigroup D hcontr)
    (htrans : OSTranslationInvariant D.𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : Fin 3 → ℝ) :
    ℰ.complexSpacetimeStep htrans (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) a =
      (osContractionSemigroup D hcontr τ hτ).comp (osSpatialTranslate D htrans a) := by
  unfold complexSpacetimeStep
  rw [ℰ.real_eq]

end OSHolomorphicSemigroup

def osComplexPropagator {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) : ℂ :=
  ⟪Ψ, ℰ.complexSpacetimeStep htrans z hz a Φ⟫_ℂ

def osMinkowskiPropagator {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (a : Fin 4 → ℝ) : ℂ :=
  ⟪Ψ, ℰ.spacetimeTranslate htrans a Φ⟫_ℂ

theorem osComplexPropagator_imag_eq_osMinkowskiPropagator
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (a : Fin 4 → ℝ) :
    osComplexPropagator ℰ htrans Ψ Φ (Complex.I * (a 0 : ℂ))
      (mul_I_mem_rightHalfPlane (a 0)) (spatialPart a) =
      osMinkowskiPropagator ℰ htrans Ψ Φ a := rfl

theorem norm_osComplexPropagator_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) :
    ‖osComplexPropagator ℰ htrans Ψ Φ z hz a‖ ≤ ‖Ψ‖ * ‖Φ‖ := by
  unfold osComplexPropagator
  calc ‖⟪Ψ, ℰ.complexSpacetimeStep htrans z hz a Φ⟫_ℂ‖
    _ ≤ ‖Ψ‖ * ‖ℰ.complexSpacetimeStep htrans z hz a Φ‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ψ‖ * ‖Φ‖ := mul_le_mul_of_nonneg_left
        (ℰ.norm_complexSpacetimeStep_le htrans z hz a Φ) (norm_nonneg Ψ)

theorem norm_osMinkowskiPropagator_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (a : Fin 4 → ℝ) :
    ‖osMinkowskiPropagator ℰ htrans Ψ Φ a‖ ≤ ‖Ψ‖ * ‖Φ‖ :=
  norm_osComplexPropagator_le ℰ htrans Ψ Φ (Complex.I * (a 0 : ℂ))
    (mul_I_mem_rightHalfPlane (a 0)) (spatialPart a)

@[simp]
theorem osComplexPropagator_vacuum_right
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ : OSHilbert D) (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) :
    osComplexPropagator ℰ htrans Ψ (osVacuum D) z hz a = ⟪Ψ, osVacuum D⟫_ℂ := by
  unfold osComplexPropagator
  rw [ℰ.complexSpacetimeStep_vacuum]

@[simp]
theorem osMinkowskiPropagator_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) :
    osMinkowskiPropagator ℰ htrans Ψ Φ 0 = ⟪Ψ, Φ⟫_ℂ := by
  unfold osMinkowskiPropagator
  rw [ℰ.spacetimeTranslate_zero, ContinuousLinearMap.id_apply]

theorem osComplexPropagator_real_oneParticle_eq_schwinger_twoPoint
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (α₀ α₁ : ι) (x₀ y₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (hy₀ : 0 < y₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : Fin 3 → ℝ) :
    osComplexPropagator ℰ htrans
      (osOneParticleState D α₀ x₀ hx₀)
      (osOneParticleState D α₁ y₀ hy₀)
      (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) a =
      ∑ β₀ : ι, S.C α₀ β₀ *
        D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α₁))
          (osConcatPoint 1 1 (fun _ => x₀)
            (fun _ => y₀ + euclidSpatialVec a + euclidTimeVec τ)) := by
  unfold osComplexPropagator
  rw [ℰ.complexSpacetimeStep_real_eq htrans τ hτ a, ContinuousLinearMap.comp_apply,
      osSpatialTranslate_osOneParticleState D htrans α₁ y₀ hy₀ a,
      osContractionSemigroup_osOneParticleState D hcontr α₁
        (y₀ + euclidSpatialVec a) (time_pos_of_add_euclidSpatialVec hy₀ a) τ hτ,
      inner_osOneParticleState]

theorem osComplexPropagator_real_oneParticle_diag_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S)
    (c : ι) (x₀ y₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (hy₀ : 0 < y₀ 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : Fin 3 → ℝ) :
    osComplexPropagator ℰ htrans
      (osOneParticleState D c x₀ hx₀)
      (osOneParticleState D c y₀ hy₀)
      (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) a =
      S.C c c *
        D.𝒮 2 (fun _ => c)
          (osConcatPoint 1 1 (fun _ => x₀)
            (fun _ => y₀ + euclidSpatialVec a + euclidTimeVec τ)) := by
  rw [osComplexPropagator_real_oneParticle_eq_schwinger_twoPoint ℰ htrans c c x₀ y₀ hx₀ hy₀ τ hτ a]
  refine (Finset.sum_eq_single c (fun b _ hbc => ?_)
    (fun hc => False.elim (hc (Finset.mem_univ c)))).trans ?_
  · rw [hdiag c b (Ne.symm hbc), zero_mul]
  · rw [osConcatIdx_one_one_const]

theorem osMinkowskiPropagator_conj_symm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ Φ : OSHilbert D) (a : Fin 4 → ℝ) :
    star (osMinkowskiPropagator ℰ htrans Ψ Φ a) =
      osMinkowskiPropagator ℰ htrans Φ Ψ (-a) := by
  unfold osMinkowskiPropagator
  rw [← starRingEnd_apply, inner_conj_symm]
  have h_unit := (ℰ.inner_spacetimeTranslate htrans (-a)
    (ℰ.spacetimeTranslate htrans a Φ) Ψ).symm
  rw [← ContinuousLinearMap.comp_apply, ← ℰ.spacetimeTranslate_add,
      neg_add_cancel, ℰ.spacetimeTranslate_zero, ContinuousLinearMap.id_apply] at h_unit
  exact h_unit

theorem osMinkowskiPropagator_sesquilinear_eq_norm_sq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ : OSHilbert D) (m : ℕ) (c : Fin m → ℂ) (a : Fin m → Fin 4 → ℝ) :
    (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k * osMinkowskiPropagator ℰ htrans Ψ Ψ (a k - a j)) =
      (‖∑ k : Fin m, c k • ℰ.spacetimeTranslate htrans (a k) Ψ‖ ^ 2 : ℂ) := by
  refine (?_ : _ = ⟪∑ k : Fin m, c k • ℰ.spacetimeTranslate htrans (a k) Ψ,
      ∑ k : Fin m, c k • ℰ.spacetimeTranslate htrans (a k) Ψ⟫_ℂ).trans
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _)
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [inner_smul_left, inner_smul_right, mul_assoc]
  congr 2
  unfold osMinkowskiPropagator
  have h_unit := (ℰ.inner_spacetimeTranslate htrans (-a j)
    (ℰ.spacetimeTranslate htrans (a j) Ψ)
    (ℰ.spacetimeTranslate htrans (a k) Ψ)).symm
  rw [← ContinuousLinearMap.comp_apply, ← ℰ.spacetimeTranslate_add, neg_add_cancel,
      ℰ.spacetimeTranslate_zero, ContinuousLinearMap.id_apply,
      ← ContinuousLinearMap.comp_apply, ← ℰ.spacetimeTranslate_add] at h_unit
  have h_sub : -a j + a k = a k - a j := by
    ext μ
    simp [sub_eq_add_neg, add_comm]
  rw [h_sub] at h_unit
  exact h_unit.symm

theorem osMinkowskiPropagator_posDef
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) (htrans : OSTranslationInvariant D.𝒮)
    (Ψ : OSHilbert D) (m : ℕ) (c : Fin m → ℂ) (a : Fin m → Fin 4 → ℝ) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k * osMinkowskiPropagator ℰ htrans Ψ Ψ (a k - a j)) := by
  rw [osMinkowskiPropagator_sesquilinear_eq_norm_sq]
  have h_re : RCLike.re (‖∑ k : Fin m, c k • ℰ.spacetimeTranslate htrans (a k) Ψ‖ ^ 2 : ℂ) =
      ‖∑ k : Fin m, c k • ℰ.spacetimeTranslate htrans (a k) Ψ‖ ^ 2 := by
    norm_cast
  rw [h_re]
  exact sq_nonneg _

structure OSEuclideanTubeBridge (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) where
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

def osReconstructedWightmanOfTimeCluster
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge R S η 𝒮) :
    OSReconstructedWightman R S η 𝒮 where
  osAxioms := hOS
  contraction := osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
    hOS.os1_translation hcluster
  semigroup := ℰ
  W := bridge.W
  E := bridge.E
  schwinger_eq := bridge.schwinger_eq
  tube_covariant := bridge.tube_covariant
  tube_pct := bridge.tube_pct
  spectrum := bridge.spectrum
  poincare := bridge.poincare
  weakLocality := bridge.weakLocality
  positivity := bridge.positivity

def osReconstructedWightmanOfDiagonalBounded
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
        hOS.os1_translation hdiag))
    (bridge : OSEuclideanTubeBridge R S η 𝒮) :
    OSReconstructedWightman R S η 𝒮 where
  osAxioms := hOS
  contraction := osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
    hOS.os1_translation hdiag
  semigroup := ℰ
  W := bridge.W
  E := bridge.E
  schwinger_eq := bridge.schwinger_eq
  tube_covariant := bridge.tube_covariant
  tube_pct := bridge.tube_pct
  spectrum := bridge.spectrum
  poincare := bridge.poincare
  weakLocality := bridge.weakLocality
  positivity := bridge.positivity

theorem euclid_to_minkowski_master_of_timeCluster
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge R S η 𝒮) :
    ComplexCovariant R bridge.E ∧
    WightmanPCT η R bridge.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n),
      ⟪osVacuum hOS.toReflectionPositiveData,
        osIteratedFieldState hOS.toReflectionPositiveData n α x hx⟫_ℂ =
        schwingerFromTube bridge.E n α x) ∧
    (∀ (Ψ : OSHilbert hOS.toReflectionPositiveData) (m : ℕ) (c : Fin m → ℂ)
        (a : Fin m → Fin 4 → ℝ),
      0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
        star (c j) * c k *
          osMinkowskiPropagator ℰ hOS.os1_translation Ψ Ψ (a k - a j))) := by
  let P := osReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster ℰ bridge
  refine ⟨P.complexCovariant, P.wightman_pct, fun n α x hx => ?_, fun Ψ m c a => ?_⟩
  · rw [inner_osVacuum_osIteratedFieldState]
    exact bridge.schwinger_eq n α x (posOrderedEuclidN_subset_orderedEuclidN n hx)
  · exact osMinkowskiPropagator_posDef ℰ hOS.os1_translation Ψ m c a

theorem euclid_to_minkowski_spin_statistics_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hε : R.HasSpinParity ε)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge R S η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), bridge.W n α f ≠ 0) :
    η = ε :=
  (osReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster ℰ bridge
    ).spin_statistics_of_any_wightman_ne_zero hε h_nondeg

theorem euclid_to_minkowski_scalar_spin_statistics_of_timeCluster
    {η : ℂ} {𝒮 : SchwingerFamily Unit}
    (hOS : OSAxioms trivialRep trivialStarStructure η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge trivialRep trivialStarStructure η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Unit)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), bridge.W n α f ≠ 0) :
    η = 1 :=
  scalar_os_spin_statistics_any_nPoint
    (osReconstructedWightmanOfTimeCluster trivialRep trivialStarStructure
      η 𝒮 hOS hcluster ℰ bridge)
    h_nondeg

theorem euclid_to_minkowski_dirac_spin_statistics_of_timeCluster
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (hOS : OSAxioms diracRep diracStarStructure η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge diracRep diracStarStructure η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 2 ⊕ Fin 2)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), bridge.W n α f ≠ 0) :
    η = -1 :=
  dirac_os_spin_statistics_any_nPoint_unconditional
    (osReconstructedWightmanOfTimeCluster diracRep diracStarStructure
      η 𝒮 hOS hcluster ℰ bridge)
    h_nondeg

theorem euclid_to_minkowski_spinorTensorBispinor_spin_statistics_of_timeCluster
    (m₁ m₂ : ℕ) {η : ℂ}
    {𝒮 : SchwingerFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))}
    (hOS : OSAxioms
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
      (spinorTensorBispinorStarStructure m₁ m₂) η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : OSEuclideanTubeBridge
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
      (spinorTensorBispinorStarStructure m₁ m₂) η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n)
      (α : Fin n → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
        ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), bridge.W n α f ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) :=
  spinorTensorBispinor_os_spin_statistics_any_nPoint_unconditional m₁ m₂
    (osReconstructedWightmanOfTimeCluster
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
      (spinorTensorBispinorStarStructure m₁ m₂)
      η 𝒮 hOS hcluster ℰ bridge)
    h_nondeg

noncomputable def laplaceExp (E : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z * (E : ℂ))

@[simp]
lemma laplaceExp_zero_left (z : ℂ) :
    laplaceExp 0 z = 1 := by
  simp [laplaceExp]

@[simp]
lemma laplaceExp_zero_right (E : ℝ) :
    laplaceExp E 0 = 1 := by
  simp [laplaceExp]

lemma laplaceExp_add (E : ℝ) (z₁ z₂ : ℂ) :
    laplaceExp E (z₁ + z₂) = laplaceExp E z₁ * laplaceExp E z₂ := by
  unfold laplaceExp
  rw [← Complex.exp_add]
  congr 1
  ring

lemma laplaceExp_star (E : ℝ) (z : ℂ) :
    laplaceExp E (star z) = star (laplaceExp E z) := by
  unfold laplaceExp
  change Complex.exp (-(starRingEnd ℂ z) * (E : ℂ)) =
    (starRingEnd ℂ) (Complex.exp (-z * (E : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma laplaceExp_ofReal (E τ : ℝ) :
    laplaceExp E (τ : ℂ) = ((Real.exp (-τ * E) : ℝ) : ℂ) := by
  unfold laplaceExp
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma norm_laplaceExp (E : ℝ) (z : ℂ) :
    ‖laplaceExp E z‖ = Real.exp (-z.re * E) := by
  unfold laplaceExp
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem norm_laplaceExp_le_one {E : ℝ} (hE : 0 ≤ E) {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ‖laplaceExp E z‖ ≤ 1 := by
  rw [norm_laplaceExp, Real.exp_le_one_iff]
  have hz_re : 0 ≤ z.re := hz
  nlinarith

@[simp]
theorem norm_laplaceExp_mul_I (E t : ℝ) :
    ‖laplaceExp E (Complex.I * (t : ℂ))‖ = 1 := by
  rw [norm_laplaceExp]
  have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
  rw [hre, neg_zero, zero_mul, Real.exp_zero]

theorem differentiable_laplaceExp (E : ℝ) :
    Differentiable ℂ (laplaceExp E) := by
  unfold laplaceExp
  fun_prop

theorem analyticAt_laplaceExp (E : ℝ) (z : ℂ) :
    AnalyticAt ℂ (laplaceExp E) z :=
  (differentiable_laplaceExp E).analyticAt z

theorem analyticOnNhd_laplaceExp (E : ℝ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (laplaceExp E) s :=
  fun z _ => analyticAt_laplaceExp E z

theorem analyticOn_laplaceExp (E : ℝ) (s : Set ℂ) :
    AnalyticOn ℂ (laplaceExp E) s :=
  (analyticOnNhd_laplaceExp E s).analyticOn

structure OSSpectralDecomposition {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D) (m : ℕ) where
  E : Fin m → ℝ
  energy_nonneg : ∀ k : Fin m, 0 ≤ E k
  P : Fin m → (OSHilbert D →L[ℂ] OSHilbert D)
  proj_selfAdjoint : ∀ (k : Fin m) (x y : OSHilbert D),
    ⟪P k x, y⟫_ℂ = ⟪x, P k y⟫_ℂ
  proj_mul : ∀ (j k : Fin m),
    (P j).comp (P k) = if j = k then P j else 0
  sum_proj : ∀ x : OSHilbert D, ∑ k : Fin m, P k x = x
  semigroup_eq : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (x : OSHilbert D),
    osContractionSemigroup D hcontr τ hτ x =
      ∑ k : Fin m, laplaceExp (E k) (τ : ℂ) • P k x
  vacuum_eq : ∀ z : ℂ,
    ∑ k : Fin m, laplaceExp (E k) z • P k (osVacuum D) = osVacuum D
  comm_spatial : ∀ (htrans : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ) (k : Fin m),
    (osSpatialTranslate D htrans a).comp (P k) =
      (P k).comp (osSpatialTranslate D htrans a)


end

end QFT
