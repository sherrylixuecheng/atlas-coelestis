import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution

namespace QFT

open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compactSchwartzZero (n : ℕ) : CompactSchwartz n :=
  ⟨0, HasCompactSupport.zero⟩

def compactSchwartzAdd (n : ℕ) (f g : CompactSchwartz n) : CompactSchwartz n :=
  ⟨f.val + g.val, f.property.add g.property⟩

def compactSchwartzSMul (n : ℕ) (c : ℂ) (f : CompactSchwartz n) : CompactSchwartz n :=
  ⟨c • f.val, f.property.smul_left⟩

@[simp]
lemma compactSchwartzZero_val (n : ℕ) :
    (compactSchwartzZero n).val = 0 := rfl

@[simp]
lemma compactSchwartzAdd_val (n : ℕ) (f g : CompactSchwartz n) :
    (compactSchwartzAdd n f g).val = f.val + g.val := rfl

@[simp]
lemma compactSchwartzSMul_val (n : ℕ) (c : ℂ) (f : CompactSchwartz n) :
    (compactSchwartzSMul n c f).val = c • f.val := rfl

lemma hasCompactSupport_sum_compactSchwartz {α : Type*} (n : ℕ)
    (s : Finset α) (f : α → CompactSchwartz n) :
    HasCompactSupport ((∑ a ∈ s, (f a).val : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
      (Fin n → Fin 4 → ℝ) → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (f a).property.add ih

def compactSchwartzSum {α : Type*} (n : ℕ)
    (s : Finset α) (f : α → CompactSchwartz n) : CompactSchwartz n :=
  ⟨∑ a ∈ s, (f a).val, hasCompactSupport_sum_compactSchwartz n s f⟩

@[simp]
lemma compactSchwartzSum_val {α : Type*} (n : ℕ)
    (s : Finset α) (f : α → CompactSchwartz n) :
    (compactSchwartzSum n s f).val = ∑ a ∈ s, (f a).val := rfl

lemma schwartzMap_sum_apply {α : Type*} (n : ℕ)
    (s : Finset α) (f : α → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

@[simp]
lemma wightmanConcatSchwartz_zero_left (j k : ℕ) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k (compactSchwartzZero j) g = 0 := by
  ext x
  simp [wightmanConcatSchwartz_apply]

@[simp]
lemma wightmanConcatSchwartz_zero_right (j k : ℕ) (f : CompactSchwartz j) :
    wightmanConcatSchwartz j k f (compactSchwartzZero k) = 0 := by
  ext x
  simp [wightmanConcatSchwartz_apply]

lemma wightmanConcatSchwartz_add_left (j k : ℕ)
    (f₁ f₂ : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k (compactSchwartzAdd j f₁ f₂) g =
      wightmanConcatSchwartz j k f₁ g + wightmanConcatSchwartz j k f₂ g := by
  ext x
  change (starRingEnd ℂ)
      ((f₁.val (fun i => x (Fin.castAdd k (Fin.rev i))) +
        f₂.val (fun i => x (Fin.castAdd k (Fin.rev i))))) *
      g.val (fun i => x (Fin.natAdd j i)) =
    wightmanConcatSchwartz j k f₁ g x + wightmanConcatSchwartz j k f₂ g x
  rw [map_add, add_mul]
  rfl

lemma wightmanConcatSchwartz_add_right (j k : ℕ)
    (f : CompactSchwartz j) (g₁ g₂ : CompactSchwartz k) :
    wightmanConcatSchwartz j k f (compactSchwartzAdd k g₁ g₂) =
      wightmanConcatSchwartz j k f g₁ + wightmanConcatSchwartz j k f g₂ := by
  ext x
  change (starRingEnd ℂ) (f.val (fun i => x (Fin.castAdd k (Fin.rev i)))) *
      (g₁.val (fun i => x (Fin.natAdd j i)) + g₂.val (fun i => x (Fin.natAdd j i))) =
    wightmanConcatSchwartz j k f g₁ x + wightmanConcatSchwartz j k f g₂ x
  rw [mul_add]
  rfl

lemma wightmanConcatSchwartz_smul_left (j k : ℕ) (c : ℂ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k (compactSchwartzSMul j c f) g =
      star c • wightmanConcatSchwartz j k f g := by
  ext x
  change (starRingEnd ℂ) (c * f.val (fun i => x (Fin.castAdd k (Fin.rev i)))) *
      g.val (fun i => x (Fin.natAdd j i)) =
    star c * wightmanConcatSchwartz j k f g x
  rw [map_mul, ← Complex.star_def, mul_assoc]
  rfl

lemma wightmanConcatSchwartz_smul_right (j k : ℕ) (c : ℂ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k f (compactSchwartzSMul k c g) =
      c • wightmanConcatSchwartz j k f g := by
  ext x
  change (starRingEnd ℂ) (f.val (fun i => x (Fin.castAdd k (Fin.rev i)))) *
      (c * g.val (fun i => x (Fin.natAdd j i))) =
    c * wightmanConcatSchwartz j k f g x
  rw [mul_left_comm]
  rfl

lemma wightmanConcatSchwartz_smul_smul (j k : ℕ) (cA cB : ℂ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanConcatSchwartz j k (compactSchwartzSMul j cA f) (compactSchwartzSMul k cB g) =
      (star cA * cB) • wightmanConcatSchwartz j k f g := by
  rw [wightmanConcatSchwartz_smul_left, wightmanConcatSchwartz_smul_right, smul_smul]

lemma wightmanConcatSchwartz_sum_sum {α β : Type*}
    (j k : ℕ) (s : Finset α) (t : Finset β)
    (f : α → CompactSchwartz j) (g : β → CompactSchwartz k) :
    wightmanConcatSchwartz j k (compactSchwartzSum j s f) (compactSchwartzSum k t g) =
      ∑ a ∈ s, ∑ b ∈ t, wightmanConcatSchwartz j k (f a) (g b) := by
  ext x
  rw [wightmanConcatSchwartz_apply, compactSchwartzSum_val, compactSchwartzSum_val,
      schwartzMap_sum_apply, schwartzMap_sum_apply,
      schwartzMap_sum_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [schwartzMap_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rfl

lemma sum_comm_finset_double {γ δ₁ δ₂ : Type*} (u : Finset γ) (s : Finset δ₁) (t : Finset δ₂)
    (f : γ → δ₁ → δ₂ → ℂ) :
    (∑ x ∈ u, ∑ a ∈ s, ∑ b ∈ t, f x a b) =
      ∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, f x a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

def wightmanSingleDelta (A : WightmanConfig ι) (c : ℂ)
    (j : ℕ) (α : Fin j → ι) : CompactSchwartz j :=
  if h : j = A.1 then
    if h ▸ α = A.2.1 then
      h ▸ compactSchwartzSMul A.1 c A.2.2
    else
      compactSchwartzZero j
  else
    compactSchwartzZero j

omit [Fintype ι] in
@[simp]
lemma wightmanSingleDelta_eq_deg (j : ℕ) (α₀ α : Fin j → ι)
    (f₀ : CompactSchwartz j) (c : ℂ) :
    wightmanSingleDelta ⟨j, (α₀, f₀)⟩ c j α =
      if α = α₀ then compactSchwartzSMul j c f₀ else compactSchwartzZero j := by
  simp [wightmanSingleDelta]

omit [Fintype ι] in
lemma wightmanSingleDelta_ne_deg (A : WightmanConfig ι) (c : ℂ) {j : ℕ}
    (hj : j ≠ A.1) (α : Fin j → ι) :
    wightmanSingleDelta A c j α = compactSchwartzZero j := by
  simp [wightmanSingleDelta, hj]

lemma wightmanKernel_mk
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    wightmanKernel S W ⟨j, (α, f)⟩ ⟨k, (α', g)⟩ =
      ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k f g) := rfl

lemma inner_sum_wightmanSingleDelta
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (A B : WightmanConfig ι) (cA cB : ℂ) (j k : ℕ) :
    (∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) *
        W (j + k) (Fin.append (β ∘ Fin.rev) α')
          (wightmanConcatSchwartz j k
            (wightmanSingleDelta A cA j α)
            (wightmanSingleDelta B cB k α'))) =
      if j = A.1 then
        if k = B.1 then
          star cA * cB * wightmanKernel S W A B
        else 0
      else 0 := by
  rcases A with ⟨j₀, α₀, f₀⟩
  rcases B with ⟨k₀, α₀', g₀⟩
  change (∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) *
        W (j + k) (Fin.append (β ∘ Fin.rev) α')
          (wightmanConcatSchwartz j k
            (wightmanSingleDelta ⟨j₀, (α₀, f₀)⟩ cA j α)
            (wightmanSingleDelta ⟨k₀, (α₀', g₀)⟩ cB k α'))) =
      if j = j₀ then
        if k = k₀ then
          star cA * cB * wightmanKernel S W ⟨j₀, (α₀, f₀)⟩ ⟨k₀, (α₀', g₀)⟩
        else 0
      else 0
  by_cases hj : j = j₀
  · subst hj
    rw [ite_eq_left rfl]
    by_cases hk : k = k₀
    · subst hk
      rw [ite_eq_left rfl]
      have h_term : ∀ (α : Fin j → ι) (α' : Fin k → ι),
          (∑ β : Fin j → ι,
            (∏ i : Fin j, S.C (α i) (β i)) *
              W (j + k) (Fin.append (β ∘ Fin.rev) α')
                (wightmanConcatSchwartz j k
                  (wightmanSingleDelta ⟨j, (α₀, f₀)⟩ cA j α)
                  (wightmanSingleDelta ⟨k, (α₀', g₀)⟩ cB k α'))) =
            if α = α₀ then
              if α' = α₀' then
                star cA * cB * wightmanKernel S W ⟨j, (α₀, f₀)⟩ ⟨k, (α₀', g₀)⟩
              else 0
            else 0 := by
        intro α α'
        rw [wightmanSingleDelta_eq_deg, wightmanSingleDelta_eq_deg]
        by_cases hα : α = α₀
        · subst hα
          rw [ite_eq_left rfl]
          by_cases hα' : α' = α₀'
          · subst hα'
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, wightmanKernel_mk,
              Finset.mul_sum]
            refine Finset.sum_congr rfl (fun β _ => ?_)
            rw [wightmanConcatSchwartz_smul_smul, map_smul, smul_eq_mul]
            ring
          · rw [ite_eq_right hα', ite_eq_left rfl, ite_eq_right hα']
            refine Finset.sum_eq_zero (fun β _ => ?_)
            rw [wightmanConcatSchwartz_zero_right, map_zero, mul_zero]
        · rw [ite_eq_right hα, ite_eq_right hα]
          refine Finset.sum_eq_zero (fun β _ => ?_)
          rw [wightmanConcatSchwartz_zero_left, map_zero, mul_zero]
      simp_rw [h_term]
      have h_sum_k : ∀ α : Fin j → ι,
          (∑ α' : Fin k → ι,
            if α = α₀ then
              if α' = α₀' then
                star cA * cB * wightmanKernel S W ⟨j, (α₀, f₀)⟩ ⟨k, (α₀', g₀)⟩
              else 0
            else 0) =
          if α = α₀ then
            star cA * cB * wightmanKernel S W ⟨j, (α₀, f₀)⟩ ⟨k, (α₀', g₀)⟩
          else 0 := by
        intro α
        by_cases hα : α = α₀ <;> simp [hα]
      simp_rw [h_sum_k]
      simp
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero (fun α _ => Finset.sum_eq_zero (fun α' _ => ?_))
      refine Finset.sum_eq_zero (fun β _ => ?_)
      rw [wightmanSingleDelta_ne_deg ⟨k₀, (α₀', g₀)⟩ cB hk,
          wightmanConcatSchwartz_zero_right, map_zero, mul_zero]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero (fun α _ => Finset.sum_eq_zero (fun α' _ => ?_))
    refine Finset.sum_eq_zero (fun β _ => ?_)
    rw [wightmanSingleDelta_ne_deg ⟨j₀, (α₀, f₀)⟩ cA hj,
        wightmanConcatSchwartz_zero_left, map_zero, mul_zero]

lemma sum_range_ite_ite
    {N j₀ k₀ : ℕ} (hj : j₀ ≤ N) (hk : k₀ ≤ N) (v : ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if j = j₀ then if k = k₀ then v else 0 else 0) = v := by
  have h_sum_k : ∀ j : ℕ,
      (∑ k ∈ Finset.range (N + 1),
        if j = j₀ then if k = k₀ then v else 0 else 0) =
      if j = j₀ then v else 0 := by
    intro j
    by_cases hj' : j = j₀
    · rw [ite_eq_left hj']
      simp_rw [ite_eq_left hj']
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_right hj']
      simp_rw [ite_eq_right hj']
      exact Finset.sum_const_zero
  simp_rw [h_sum_k]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]

theorem sum_wightmanSingleDelta_borchers
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    {N : ℕ} {A B : WightmanConfig ι} (hA : A.1 ≤ N) (hB : B.1 ≤ N) (cA cB : ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A cA j α)
              (wightmanSingleDelta B cB k α'))) =
      star cA * cB * wightmanKernel S W A B := by
  simp_rw [inner_sum_wightmanSingleDelta]
  exact sum_range_ite_ite hA hB (star cA * cB * wightmanKernel S W A B)

def wightmanCollapsedCompact (Ψ : WightmanConfig ι →₀ ℂ)
    (j : ℕ) (α : Fin j → ι) : CompactSchwartz j :=
  compactSchwartzSum j Ψ.support (fun A => wightmanSingleDelta A (Ψ A) j α)

def wightmanCollapsedSchwartz (Ψ : WightmanConfig ι →₀ ℂ)
    (j : ℕ) (α : Fin j → ι) : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
  (wightmanCollapsedCompact Ψ j α).val

def wightmanSupportMaxDeg (Ψ : WightmanConfig ι →₀ ℂ) : ℕ :=
  Ψ.support.sup Sigma.fst

omit [Fintype ι] [DecidableEq ι] in
lemma deg_le_wightmanSupportMaxDeg {Ψ : WightmanConfig ι →₀ ℂ} {A : WightmanConfig ι}
    (hA : A ∈ Ψ.support) :
    A.1 ≤ wightmanSupportMaxDeg Ψ :=
  Finset.le_sup (f := Sigma.fst) hA

lemma inner_sum_wightmanCollapsedCompact
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (Ψ Φ : WightmanConfig ι →₀ ℂ) (j k : ℕ) :
    (∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) *
        W (j + k) (Fin.append (β ∘ Fin.rev) α')
          (wightmanConcatSchwartz j k
            (wightmanCollapsedCompact Ψ j α)
            (wightmanCollapsedCompact Φ k α'))) =
      ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support,
        if j = A.1 then
          if k = B.1 then
            star (Ψ A) * Φ B * wightmanKernel S W A B
          else 0
        else 0 := by
  have h_expand : ∀ (α : Fin j → ι) (α' : Fin k → ι) (β : Fin j → ι),
      (∏ i : Fin j, S.C (α i) (β i)) *
        W (j + k) (Fin.append (β ∘ Fin.rev) α')
          (wightmanConcatSchwartz j k
            (wightmanCollapsedCompact Ψ j α)
            (wightmanCollapsedCompact Φ k α')) =
      ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A (Ψ A) j α)
              (wightmanSingleDelta B (Φ B) k α')) := by
    intro α α' β
    unfold wightmanCollapsedCompact
    rw [wightmanConcatSchwartz_sum_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_sum, Finset.mul_sum]
  simp_rw [h_expand]
  have h_comm_β : ∀ (α : Fin j → ι) (α' : Fin k → ι),
      (∑ β : Fin j → ι, ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A (Ψ A) j α)
              (wightmanSingleDelta B (Φ B) k α'))) =
      ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A (Ψ A) j α)
              (wightmanSingleDelta B (Φ B) k α')) :=
    fun _ _ => sum_comm_finset_double _ _ _ _
  simp_rw [h_comm_β]
  have h_comm_α' : ∀ (α : Fin j → ι),
      (∑ α' : Fin k → ι, ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A (Ψ A) j α)
              (wightmanSingleDelta B (Φ B) k α'))) =
      ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanSingleDelta A (Ψ A) j α)
              (wightmanSingleDelta B (Φ B) k α')) :=
    fun _ => sum_comm_finset_double _ _ _ _
  simp_rw [h_comm_α']
  rw [sum_comm_finset_double]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  refine Finset.sum_congr rfl (fun B _ => ?_)
  exact inner_sum_wightmanSingleDelta S W A B (Ψ A) (Φ B) j k

theorem wightmanPreInner_eq_borchersSum
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (Ψ Φ : WightmanConfig ι →₀ ℂ) {N : ℕ}
    (hΨ : wightmanSupportMaxDeg Ψ ≤ N) (hΦ : wightmanSupportMaxDeg Φ ≤ N) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (wightmanCollapsedCompact Ψ j α)
              (wightmanCollapsedCompact Φ k α'))) =
      wightmanPreInner S W Ψ Φ := by
  simp_rw [inner_sum_wightmanCollapsedCompact]
  have h_comm_k : ∀ j : ℕ,
      (∑ k ∈ Finset.range (N + 1), ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support,
        if j = A.1 then
          if k = B.1 then
            star (Ψ A) * Φ B * wightmanKernel S W A B
          else 0
        else 0) =
      ∑ A ∈ Ψ.support, ∑ B ∈ Φ.support, ∑ k ∈ Finset.range (N + 1),
        if j = A.1 then
          if k = B.1 then
            star (Ψ A) * Φ B * wightmanKernel S W A B
          else 0
        else 0 :=
    fun _ => sum_comm_finset_double _ _ _ _
  simp_rw [h_comm_k]
  rw [sum_comm_finset_double]
  unfold wightmanPreInner Finsupp.sum
  refine Finset.sum_congr rfl (fun A hA => ?_)
  refine Finset.sum_congr rfl (fun B hB => ?_)
  exact sum_range_ite_ite
    ((deg_le_wightmanSupportMaxDeg hA).trans hΨ)
    ((deg_le_wightmanSupportMaxDeg hB).trans hΦ)
    (star (Ψ A) * Φ B * wightmanKernel S W A B)

def CompactPositivity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) : Prop :=
  ∀ (N : ℕ) (F : ∀ j : ℕ, (Fin j → ι) → CompactSchwartz j),
    0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k (F j α) (F k α'))

theorem compactPositivity_of_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : Positivity S W) :
    CompactPositivity S W := by
  intro N F
  exact hpos N (fun j α => (F j α).val)
    (fun j k α α' => wightmanConcatSchwartz j k (F j α) (F k α'))
    (fun _ _ _ _ _ => rfl)

theorem wightmanPreInner_self_nonneg_of_compactPositivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : CompactPositivity S W) (Ψ : WightmanConfig ι →₀ ℂ) :
    0 ≤ wightmanPreInner S W Ψ Ψ := by
  rw [← wightmanPreInner_eq_borchersSum S W Ψ Ψ le_rfl le_rfl]
  exact hpos (wightmanSupportMaxDeg Ψ) (wightmanCollapsedCompact Ψ)

theorem wightmanPreInner_self_nonneg_of_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : Positivity S W) (Ψ : WightmanConfig ι →₀ ℂ) :
    0 ≤ wightmanPreInner S W Ψ Ψ :=
  wightmanPreInner_self_nonneg_of_compactPositivity (compactPositivity_of_positivity hpos) Ψ

theorem wightmanKernelPositive_of_compactPositivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : CompactPositivity S W) :
    WightmanKernelPositive S W :=
  fun Ψ => (Complex.nonneg_iff.mp (wightmanPreInner_self_nonneg_of_compactPositivity hpos Ψ)).1

theorem wightmanKernelPositive_of_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : Positivity S W) :
    WightmanKernelPositive S W :=
  wightmanKernelPositive_of_compactPositivity (compactPositivity_of_positivity hpos)

theorem star_wightmanPreInner_self_of_compactPositivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : CompactPositivity S W) (Ψ : WightmanConfig ι →₀ ℂ) :
    star (wightmanPreInner S W Ψ Ψ) = wightmanPreInner S W Ψ Ψ := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact (Complex.nonneg_iff.mp (wightmanPreInner_self_nonneg_of_compactPositivity hpos Ψ)).2.symm

theorem star_wightmanPreInner_self_of_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : Positivity S W) (Ψ : WightmanConfig ι →₀ ℂ) :
    star (wightmanPreInner S W Ψ Ψ) = wightmanPreInner S W Ψ Ψ :=
  star_wightmanPreInner_self_of_compactPositivity (compactPositivity_of_positivity hpos) Ψ

@[simp]
lemma wightmanPreInner_zero_left {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W 0 Φ = 0 := by
  simp [wightmanPreInner]

@[simp]
lemma wightmanPreInner_zero_right {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (Ψ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W Ψ 0 = 0 := by
  simp [wightmanPreInner]

lemma wightmanPreInner_add_left_raw {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (Ψ₁ Ψ₂ Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W (Ψ₁ + Ψ₂) Φ =
      wightmanPreInner S W Ψ₁ Φ + wightmanPreInner S W Ψ₂ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.sum_add_index']
  · intro A
    simp
  · intro A c₁ c₂
    simp [add_mul, Finsupp.sum_add]

lemma wightmanPreInner_add_right_raw {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (Ψ Φ₁ Φ₂ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W Ψ (Φ₁ + Φ₂) =
      wightmanPreInner S W Ψ Φ₁ + wightmanPreInner S W Ψ Φ₂ := by
  unfold wightmanPreInner
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.sum_add_index']
  · intro B
    simp
  · intro B c₁ c₂
    ring

lemma wightmanPreInner_smul_left_raw {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (c : ℂ) (Ψ Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W (c • Ψ) Φ =
      star c * wightmanPreInner S W Ψ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.sum_smul_index]
  · rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr (fun A _ => ?_)
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr (fun B _ => ?_)
    rw [star_mul']
    ring
  · intro A
    simp

lemma wightmanPreInner_smul_right_raw {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (c : ℂ) (Ψ Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W Ψ (c • Φ) =
      c * wightmanPreInner S W Ψ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.sum_smul_index, Finsupp.mul_sum]
  · refine Finsupp.sum_congr (fun B _ => ?_)
    ring
  · intro B
    simp

@[simp]
lemma wightmanPreInner_single_single {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (A B : WightmanConfig ι) :
    wightmanPreInner S W (Finsupp.single A 1) (Finsupp.single B 1) =
      wightmanKernel S W A B := by
  unfold wightmanPreInner
  simp

lemma wightmanPreInner_sum_left {α : Type*}
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (s : Finset α) (Ψ : α → WightmanConfig ι →₀ ℂ) (Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W (∑ a ∈ s, Ψ a) Φ =
      ∑ a ∈ s, wightmanPreInner S W (Ψ a) Φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, wightmanPreInner_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wightmanPreInner_add_left_raw, ih]

lemma wightmanPreInner_sum_right {α : Type*}
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (Ψ : WightmanConfig ι →₀ ℂ) (s : Finset α) (Φ : α → WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S W Ψ (∑ a ∈ s, Φ a) =
      ∑ a ∈ s, wightmanPreInner S W Ψ (Φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, wightmanPreInner_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wightmanPreInner_add_right_raw, ih]

lemma wightmanPreInner_single_add_smul_single
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (A B : WightmanConfig ι) (c : ℂ) :
    wightmanPreInner S W
      (Finsupp.single A 1 + c • Finsupp.single B 1)
      (Finsupp.single A 1 + c • Finsupp.single B 1) =
      wightmanKernel S W A A +
        c * wightmanKernel S W A B +
        star c * wightmanKernel S W B A +
        (star c * c) * wightmanKernel S W B B := by
  rw [wightmanPreInner_add_left_raw, wightmanPreInner_add_right_raw,
      wightmanPreInner_add_right_raw, wightmanPreInner_smul_left_raw,
      wightmanPreInner_smul_left_raw, wightmanPreInner_smul_right_raw,
      wightmanPreInner_smul_right_raw, wightmanPreInner_single_single,
      wightmanPreInner_single_single, wightmanPreInner_single_single,
      wightmanPreInner_single_single]
  ring

theorem wightmanKernelHermiticity_of_compactPositivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : CompactPositivity S W) :
    WightmanKernelHermiticity S W := by
  intro A B
  have hAA : star (wightmanKernel S W A A) = wightmanKernel S W A A := by
    simpa using star_wightmanPreInner_self_of_compactPositivity hpos (Finsupp.single A 1)
  have hBB : star (wightmanKernel S W B B) = wightmanKernel S W B B := by
    simpa using star_wightmanPreInner_self_of_compactPositivity hpos (Finsupp.single B 1)
  have h_one := star_wightmanPreInner_self_of_compactPositivity hpos
    (Finsupp.single A 1 + (1 : ℂ) • Finsupp.single B 1)
  rw [wightmanPreInner_single_add_smul_single] at h_one
  simp only [star_one, one_mul, star_add, hAA, hBB] at h_one
  have h1 : star (wightmanKernel S W A B) + star (wightmanKernel S W B A) =
      wightmanKernel S W A B + wightmanKernel S W B A := by
    linear_combination h_one
  have h_I := star_wightmanPreInner_self_of_compactPositivity hpos
    (Finsupp.single A 1 + Complex.I • Finsupp.single B 1)
  rw [wightmanPreInner_single_add_smul_single] at h_I
  have h_star_I : star Complex.I = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have h_I_norm : star Complex.I * Complex.I = 1 := by
    rw [h_star_I, neg_mul, Complex.I_mul_I, neg_neg]
  rw [h_I_norm, one_mul, h_star_I] at h_I
  simp only [star_add, star_mul', star_neg, h_star_I, neg_neg, hAA, hBB] at h_I
  have h2_I : Complex.I * (-Complex.I * star (wightmanKernel S W A B) +
      Complex.I * star (wightmanKernel S W B A)) =
      Complex.I * (Complex.I * wightmanKernel S W A B +
        -Complex.I * wightmanKernel S W B A) := by
    linear_combination Complex.I * h_I
  have h2 : star (wightmanKernel S W A B) - star (wightmanKernel S W B A) =
      -wightmanKernel S W A B + wightmanKernel S W B A := by
    calc star (wightmanKernel S W A B) - star (wightmanKernel S W B A)
      _ = -(Complex.I * Complex.I) * star (wightmanKernel S W A B) +
            (Complex.I * Complex.I) * star (wightmanKernel S W B A) := by
            rw [Complex.I_mul_I]
            ring
      _ = Complex.I * (-Complex.I * star (wightmanKernel S W A B) +
            Complex.I * star (wightmanKernel S W B A)) := by ring
      _ = Complex.I * (Complex.I * wightmanKernel S W A B +
            -Complex.I * wightmanKernel S W B A) := h2_I
      _ = (Complex.I * Complex.I) * wightmanKernel S W A B -
            (Complex.I * Complex.I) * wightmanKernel S W B A := by ring
      _ = -wightmanKernel S W A B + wightmanKernel S W B A := by
            rw [Complex.I_mul_I]
            ring
  linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

theorem wightmanKernelHermiticity_of_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hpos : Positivity S W) :
    WightmanKernelHermiticity S W :=
  wightmanKernelHermiticity_of_compactPositivity (compactPositivity_of_positivity hpos)

def wightmanPositiveDataOfCompactPositivity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (hpos : CompactPositivity S W) :
    WightmanPositiveData R S where
  W := W
  hermiticity := wightmanKernelHermiticity_of_compactPositivity hpos
  positivity := wightmanKernelPositive_of_compactPositivity hpos

def wightmanPositiveDataOfPositivity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (hpos : Positivity S W) :
    WightmanPositiveData R S where
  W := W
  hermiticity := wightmanKernelHermiticity_of_positivity hpos
  positivity := wightmanKernelPositive_of_positivity hpos

@[simp]
lemma wightmanPositiveDataOfPositivity_W
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (hpos : Positivity S W) :
    (wightmanPositiveDataOfPositivity S W hpos).W = W := rfl

@[ext]
lemma wightmanPositiveData_ext {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {WData₁ WData₂ : WightmanPositiveData R S} (hW : WData₁.W = WData₂.W) :
    WData₁ = WData₂ := by
  cases WData₁
  cases WData₂
  congr

lemma wightmanPositiveDataOfPositivity_eq_wightmanPositiveDataOfOSData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hpos : Positivity S W) (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    wightmanPositiveDataOfPositivity S W hpos =
      wightmanPositiveDataOfOSData D W hspec h_schw :=
  rfl

def wightmanCompactBorchersFinsupp (N : ℕ)
    (F : ∀ j : ℕ, (Fin j → ι) → CompactSchwartz j) :
    WightmanConfig ι →₀ ℂ :=
  ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
    Finsupp.single ⟨j, (α, F j α)⟩ 1

theorem wightmanPreInner_wightmanCompactBorchersFinsupp
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (N : ℕ) (F F' : ∀ j : ℕ, (Fin j → ι) → CompactSchwartz j) :
    wightmanPreInner S W
      (wightmanCompactBorchersFinsupp N F)
      (wightmanCompactBorchersFinsupp N F') =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            W (j + k) (Fin.append (β ∘ Fin.rev) α')
              (wightmanConcatSchwartz j k (F j α) (F' k α')) := by
  unfold wightmanCompactBorchersFinsupp
  rw [wightmanPreInner_sum_left]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [wightmanPreInner_sum_left]
  have h_comm :
      (∑ α : Fin j → ι,
        wightmanPreInner S W (Finsupp.single ⟨j, (α, F j α)⟩ 1)
          (∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
            Finsupp.single ⟨k, (α', F' k α')⟩ 1)) =
      ∑ k ∈ Finset.range (N + 1), ∑ α : Fin j → ι, ∑ α' : Fin k → ι,
        wightmanKernel S W ⟨j, (α, F j α)⟩ ⟨k, (α', F' k α')⟩ := by
    have h_inner : ∀ α : Fin j → ι,
        wightmanPreInner S W (Finsupp.single ⟨j, (α, F j α)⟩ 1)
          (∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
            Finsupp.single ⟨k, (α', F' k α')⟩ 1) =
        ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι,
          wightmanKernel S W ⟨j, (α, F j α)⟩ ⟨k, (α', F' k α')⟩ := by
      intro α
      rw [wightmanPreInner_sum_right]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [wightmanPreInner_sum_right]
      refine Finset.sum_congr rfl (fun α' _ => ?_)
      exact wightmanPreInner_single_single S W _ _
    simp_rw [h_inner]
    exact Finset.sum_comm
  rw [h_comm]
  rfl

theorem wightmanPreInner_self_nonneg_of_wightmanPositiveData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ : WightmanConfig ι →₀ ℂ) :
    0 ≤ wightmanPreInner S WData.W Ψ Ψ := by
  rw [Complex.nonneg_iff]
  refine ⟨WData.positivity Ψ, ?_⟩
  have h_conj := wightmanPreInner_conj_symm WData Ψ Ψ
  rw [Complex.star_def, Complex.conj_eq_iff_im] at h_conj
  exact h_conj.symm

theorem compactPositivity_of_wightmanPositiveData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    CompactPositivity S WData.W := by
  intro N F
  rw [← wightmanPreInner_wightmanCompactBorchersFinsupp S WData.W N F F]
  exact wightmanPreInner_self_nonneg_of_wightmanPositiveData WData
    (wightmanCompactBorchersFinsupp N F)

theorem compactPositivity_iff_wightmanKernelPositive_and_hermiticity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι) :
    CompactPositivity S W ↔
      (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W) :=
  ⟨fun hpos =>
    ⟨wightmanKernelPositive_of_compactPositivity hpos,
     wightmanKernelHermiticity_of_compactPositivity hpos⟩,
   fun ⟨hpos, hherm⟩ =>
    compactPositivity_of_wightmanPositiveData
      { W := W, hermiticity := hherm, positivity := hpos }⟩

theorem positivity_of_compactPositivity_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W) (hcpos : CompactPositivity S W) :
    Positivity S W := by
  intro N F G hG
  let Fc : ∀ j : ℕ, (Fin j → ι) → CompactSchwartz j := fun j α =>
    compactSchwartzSMul j (∫ y : Fin j → Fin 4 → ℝ, F j α y)
      (momentumWavepacketCompactSchwartz j 0)
  have h_int : ∀ (j : ℕ) (α : Fin j → ι),
      (∫ y : Fin j → Fin 4 → ℝ, (Fc j α).val y) =
        ∫ y : Fin j → Fin 4 → ℝ, F j α y := by
    intro j α
    change (∫ y : Fin j → Fin 4 → ℝ,
        (∫ z : Fin j → Fin 4 → ℝ, F j α z) * momentumWavepacketSchwartz j 0 y) =
      ∫ y : Fin j → Fin 4 → ℝ, F j α y
    rw [MeasureTheory.integral_const_mul, integral_momentumWavepacketSchwartz_zero, mul_one]
  have h_eq1 := wightmanSesquilinear_eq_vladimirovSesquilinear S W hspec N F F G hG
  have h_eq2 := wightmanSesquilinear_eq_vladimirovSesquilinear S W hspec N
    (fun j α => (Fc j α).val) (fun k α' => (Fc k α').val)
    (fun j k α α' => wightmanConcatSchwartz j k (Fc j α) (Fc k α'))
    (fun _ _ _ _ _ => rfl)
  simp_rw [h_int] at h_eq2
  rw [h_eq1, ← h_eq2]
  exact hcpos N Fc

theorem positivity_iff_compactPositivity_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W) :
    Positivity S W ↔ CompactPositivity S W :=
  ⟨compactPositivity_of_positivity,
   positivity_of_compactPositivity_of_zeroMomentumSpectrumCondition hspec⟩

theorem positivity_iff_wightmanKernelPositive_and_hermiticity_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W) :
    Positivity S W ↔
      (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W) :=
  (positivity_iff_compactPositivity_of_zeroMomentumSpectrumCondition S hspec).trans
    (compactPositivity_iff_wightmanKernelPositive_and_hermiticity S W)

namespace OSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def toWightmanPositiveData (B : OSEuclideanTubeBridge R S η 𝒮) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfPositivity S B.W B.positivity

@[simp]
lemma toWightmanPositiveData_W (B : OSEuclideanTubeBridge R S η 𝒮) :
    B.toWightmanPositiveData.W = B.W := rfl

abbrev WightmanHilbertSpace (B : OSEuclideanTubeBridge R S η 𝒮) : Type _ :=
  WightmanHilbert B.toWightmanPositiveData

def wightmanVacuumVec (B : OSEuclideanTubeBridge R S η 𝒮) : B.WightmanHilbertSpace :=
  wightmanVacuum B.toWightmanPositiveData

def wightmanBasisVec (B : OSEuclideanTubeBridge R S η 𝒮) (A : WightmanConfig ι) :
    B.WightmanHilbertSpace :=
  wightmanBasis B.toWightmanPositiveData A

end OSEuclideanTubeBridge

namespace ForwardConeOSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def toWightmanPositiveData (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfPositivity S B.W B.positivity

@[simp]
lemma toWightmanPositiveData_W (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    B.toWightmanPositiveData.W = B.W := rfl

abbrev WightmanHilbertSpace (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) : Type _ :=
  WightmanHilbert B.toWightmanPositiveData

def wightmanVacuumVec (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    B.WightmanHilbertSpace :=
  wightmanVacuum B.toWightmanPositiveData

def wightmanBasisVec (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) (A : WightmanConfig ι) :
    B.WightmanHilbertSpace :=
  wightmanBasis B.toWightmanPositiveData A

end ForwardConeOSEuclideanTubeBridge

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def toWightmanPositiveData (P : OSReconstructedWightman R S η 𝒮) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfPositivity S P.W P.positivity

@[simp]
lemma toWightmanPositiveData_W (P : OSReconstructedWightman R S η 𝒮) :
    P.toWightmanPositiveData.W = P.W := rfl

abbrev WightmanHilbertSpace (P : OSReconstructedWightman R S η 𝒮) : Type _ :=
  WightmanHilbert P.toWightmanPositiveData

def wightmanVacuumVec (P : OSReconstructedWightman R S η 𝒮) : P.WightmanHilbertSpace :=
  wightmanVacuum P.toWightmanPositiveData

def wightmanBasisVec (P : OSReconstructedWightman R S η 𝒮) (A : WightmanConfig ι) :
    P.WightmanHilbertSpace :=
  wightmanBasis P.toWightmanPositiveData A

def osWightmanLinearIsometryEquiv (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x) :
    P.Hilbert ≃ₗᵢ[ℂ] P.WightmanHilbertSpace :=
  vladimirovOSWightmanLinearIsometryEquiv P.osData P.W P.spectrum h_schw

@[simp]
theorem osWightmanLinearIsometryEquiv_vacuum (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x) :
    P.osWightmanLinearIsometryEquiv h_schw P.vacuum = P.wightmanVacuumVec :=
  vladimirovOSWightmanLinearIsometryEquiv_osVacuum P.osData P.W P.spectrum h_schw

@[simp]
theorem osWightmanLinearIsometryEquiv_symm_wightmanVacuum
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x) :
    (P.osWightmanLinearIsometryEquiv h_schw).symm P.wightmanVacuumVec = P.vacuum :=
  vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum P.osData P.W P.spectrum h_schw

end OSReconstructedWightman

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def toWightmanPositiveData (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfPositivity S P.W P.positivity

@[simp]
lemma toWightmanPositiveData_W (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.toWightmanPositiveData.W = P.W := rfl

abbrev WightmanHilbertSpace (P : ForwardConeOSReconstructedWightman R S η 𝒮) : Type _ :=
  WightmanHilbert P.toWightmanPositiveData

def wightmanVacuumVec (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.WightmanHilbertSpace :=
  wightmanVacuum P.toWightmanPositiveData

def wightmanBasisVec (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A : WightmanConfig ι) :
    P.WightmanHilbertSpace :=
  wightmanBasis P.toWightmanPositiveData A

end ForwardConeOSReconstructedWightman

namespace ForwardConeSpectralFamily

def toWightmanPositiveData (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (hpos : Positivity S F.toWightmanFamily) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfPositivity S F.toWightmanFamily hpos

@[simp]
lemma toWightmanPositiveData_W (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (hpos : Positivity S F.toWightmanFamily) :
    (F.toWightmanPositiveData S hpos).W = F.toWightmanFamily := rfl

end ForwardConeSpectralFamily

theorem phase1_wightman_positivity_bridge_master
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι) :
    (CompactPositivity S W ↔
      (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W)) ∧
    (Positivity S W → CompactPositivity S W) ∧
    (Positivity S W → WightmanKernelPositive S W) ∧
    (Positivity S W → WightmanKernelHermiticity S W) ∧
    (ZeroMomentumSpectrumCondition W →
      (Positivity S W ↔
        (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W))) :=
  ⟨compactPositivity_iff_wightmanKernelPositive_and_hermiticity S W,
   compactPositivity_of_positivity,
   wightmanKernelPositive_of_positivity,
   wightmanKernelHermiticity_of_positivity,
   positivity_iff_wightmanKernelPositive_and_hermiticity_of_zeroMomentumSpectrumCondition S⟩

omit [Fintype ι] [DecidableEq ι] in
noncomputable def schwartzDiagTranslateN (n : ℕ) (a : Fin 4 → ℝ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (hasTemperateGrowth_sub_const_n n (fun _ => a))
    (antilipschitzWith_sub_const_n n (fun _ => a))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma schwartzDiagTranslateN_apply (n : ℕ) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzDiagTranslateN n a f x = f (fun i => x i - a) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma schwartzDiagTranslateN_shift (n : ℕ) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzDiagTranslateN n a f (fun i => x i + a) = f x := by
  rw [schwartzDiagTranslateN_apply]
  have h_sub : (fun i : Fin n => x i + a - a) = x := by
    ext i μ
    simp
  rw [h_sub]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma schwartzDiagTranslateN_zero (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN n 0 f = f := by
  ext x
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzDiagTranslateN_add (n : ℕ) (a b : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN n (a + b) f =
      schwartzDiagTranslateN n a (schwartzDiagTranslateN n b f) := by
  ext x
  simp only [schwartzDiagTranslateN_apply]
  congr 1
  ext i μ
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma schwartzDiagTranslateN_fin0 (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    schwartzDiagTranslateN 0 a f = f := by
  ext x
  rw [schwartzDiagTranslateN_apply]
  congr 1
  ext i
  exact Fin.elim0 i

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_schwartzDiagTranslateN (n : ℕ) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, schwartzDiagTranslateN n a f x) =
      ∫ x : Fin n → Fin 4 → ℝ, f x :=
  MeasureTheory.integral_sub_right_eq_self (fun x => f x) (fun _ : Fin n => a)

omit [Fintype ι] [DecidableEq ι] in
lemma hasCompactSupport_schwartzDiagTranslateN (n : ℕ) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :
    HasCompactSupport (schwartzDiagTranslateN n a f : (Fin n → Fin 4 → ℝ) → ℂ) := by
  let v0 : Fin n → Fin 4 → ℝ := fun _ => a
  have hK : IsCompact
      ((fun y : Fin n → Fin 4 → ℝ => y + v0) ''
        tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :=
    hf.isCompact.image (continuous_id.add continuous_const)
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨x - v0, subset_tsupport _ (Function.mem_support.mpr hx), ?_⟩
  ext i μ
  simp [v0]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def compactSchwartzTranslate (n : ℕ) (a : Fin 4 → ℝ)
    (f : CompactSchwartz n) : CompactSchwartz n :=
  ⟨schwartzDiagTranslateN n a f.val,
   hasCompactSupport_schwartzDiagTranslateN n a f.val f.property⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTranslate_val (n : ℕ) (a : Fin 4 → ℝ) (f : CompactSchwartz n) :
    (compactSchwartzTranslate n a f).val = schwartzDiagTranslateN n a f.val := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTranslate_zero (n : ℕ) (f : CompactSchwartz n) :
    compactSchwartzTranslate n 0 f = f := by
  ext x
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma compactSchwartzTranslate_add (n : ℕ) (a b : Fin 4 → ℝ)
    (f : CompactSchwartz n) :
    compactSchwartzTranslate n (a + b) f =
      compactSchwartzTranslate n a (compactSchwartzTranslate n b f) := by
  apply Subtype.ext
  exact schwartzDiagTranslateN_add n a b f.val

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzTranslate_fin0 (a : Fin 4 → ℝ) (f : CompactSchwartz 0) :
    compactSchwartzTranslate 0 a f = f := by
  apply Subtype.ext
  exact schwartzDiagTranslateN_fin0 a f.val

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConcatSchwartz_translate_shift (j k : ℕ) (a : Fin 4 → ℝ)
    (f : CompactSchwartz j) (g : CompactSchwartz k)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    wightmanConcatSchwartz j k
      (compactSchwartzTranslate j a f) (compactSchwartzTranslate k a g)
      (fun i => x i + a) =
    wightmanConcatSchwartz j k f g x := by
  simp only [wightmanConcatSchwartz_apply, compactSchwartzTranslate_val,
    schwartzDiagTranslateN_apply, add_sub_cancel_right]

omit [Fintype ι] [DecidableEq ι] in
lemma sum_minkowskiInner_left {n : ℕ} (p : Fin n → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    (∑ k : Fin n, minkowskiInner (p k) a) =
      minkowskiInner (∑ k : Fin n, p k) a := by
  simp only [minkowskiInner_explicit, Finset.sum_apply, Finset.sum_mul,
    Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_shift_n {n : ℕ}
    (h h' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (a : Fin 4 → ℝ)
    (h_shift : ∀ x, h' (fun i => x i + a) = h x)
    (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier h' p =
      Complex.exp
        (-(Complex.I * ((minkowskiInner (∑ k : Fin n, p k) a : ℝ) : ℂ))) *
        minkowskiFourier h p := by
  dsimp [minkowskiFourier]
  let v0 : Fin n → Fin 4 → ℝ := fun _ => a
  have h_int := MeasureTheory.integral_add_right_eq_self
    (μ := (MeasureTheory.MeasureSpace.volume :
      MeasureTheory.Measure (Fin n → Fin 4 → ℝ)))
    (fun y : Fin n → Fin 4 → ℝ =>
      h' y * Complex.exp
        (-(Complex.I * ((∑ k, minkowskiInner (p k) (y k) : ℝ) : ℂ)))) v0
  rw [← h_int, ← MeasureTheory.integral_const_mul]
  congr 1
  ext x
  have hx_add : x + v0 = fun i => x i + a := rfl
  have h_h' : h' (x + v0) = h x := by
    rw [hx_add]
    exact h_shift x
  dsimp
  rw [h_h']
  have h_sum : (∑ k : Fin n, minkowskiInner (p k) (x k + v0 k)) =
      (∑ k : Fin n, minkowskiInner (p k) (x k)) +
        minkowskiInner (∑ k : Fin n, p k) a := by
    have h_add := (minkowskiPhaseLM n p).map_add x v0
    change (∑ k : Fin n, minkowskiInner (p k) (x k + v0 k)) =
      (∑ k : Fin n, minkowskiInner (p k) (x k)) +
        (∑ k : Fin n, minkowskiInner (p k) a) at h_add
    rw [h_add, sum_minkowskiInner_left]
  have h_exp :
      -(Complex.I * (((∑ k : Fin n, minkowskiInner (p k) (x k)) +
        minkowskiInner (∑ k : Fin n, p k) a : ℝ) : ℂ)) =
      (-(Complex.I * ((minkowskiInner (∑ k : Fin n, p k) a : ℝ) : ℂ))) +
        (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [h_sum, h_exp, Complex.exp_add]
  ring

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma minkowskiFourier_schwartzDiagTranslateN (n : ℕ) (a : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (schwartzDiagTranslateN n a f) p =
      Complex.exp
        (-(Complex.I * ((minkowskiInner (∑ k : Fin n, p k) a : ℝ) : ℂ))) *
        minkowskiFourier f p :=
  minkowskiFourier_shift_n f (schwartzDiagTranslateN n a f) a
    (schwartzDiagTranslateN_shift n a f) p

omit [Fintype ι] [DecidableEq ι] in
def WightmanTranslationInvariant (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    (∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) →
    W n α f' = W n α f

theorem wightmanTranslationInvariant_of_poincare
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (hP : PoincareCovariant R W) :
    WightmanTranslationInvariant W :=
  fun n α a f f' hf' => translationInvariant_of_poincare R W hP n a α f f' hf'

omit [Fintype ι] [DecidableEq ι] in
theorem wightmanTranslationInvariant_of_tubeTranslationInvariant
    {W : WightmanFamily ι} (E : TubeExtension W)
    (htrans : TubeTranslationInvariant E) :
    WightmanTranslationInvariant W :=
  wightman_translationInvariant_of_tubeTranslationInvariant E htrans

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wightmanConfigTranslate (a : Fin 4 → ℝ)
    (A : WightmanConfig ι) : WightmanConfig ι :=
  ⟨A.1, (A.2.1, compactSchwartzTranslate A.1 a A.2.2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigTranslate_zero_apply (A : WightmanConfig ι) :
    wightmanConfigTranslate 0 A = A := by
  rcases A with ⟨n, α, f⟩
  dsimp [wightmanConfigTranslate]
  rw [compactSchwartzTranslate_zero]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigTranslate_zero :
    wightmanConfigTranslate (ι := ι) 0 = id := by
  ext A : 1
  exact wightmanConfigTranslate_zero_apply A

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConfigTranslate_add_apply (a b : Fin 4 → ℝ)
    (A : WightmanConfig ι) :
    wightmanConfigTranslate (a + b) A =
      wightmanConfigTranslate a (wightmanConfigTranslate b A) := by
  rcases A with ⟨n, α, f⟩
  dsimp [wightmanConfigTranslate]
  rw [compactSchwartzTranslate_add]

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConfigTranslate_add (a b : Fin 4 → ℝ) :
    wightmanConfigTranslate (ι := ι) (a + b) =
      wightmanConfigTranslate a ∘ wightmanConfigTranslate b := by
  ext A : 1
  exact wightmanConfigTranslate_add_apply a b A

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigTranslate_vacuum (a : Fin 4 → ℝ) :
    wightmanConfigTranslate a (wightmanVacuumConfig ι) =
      wightmanVacuumConfig ι := by
  dsimp [wightmanConfigTranslate, wightmanVacuumConfig, wightmanBaseConfig]
  rw [compactSchwartzTranslate_fin0]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_wightmanConfigTranslate (a : Fin 4 → ℝ)
    (A : WightmanConfig ι) :
    (∫ y : Fin (wightmanConfigTranslate a A).1 → Fin 4 → ℝ,
      (wightmanConfigTranslate a A).2.2.val y) =
      ∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y :=
  integral_schwartzDiagTranslateN A.1 a A.2.2.val

theorem wightmanKernel_translate_invariant
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (htrans : WightmanTranslationInvariant W)
    (a : Fin 4 → ℝ) (A B : WightmanConfig ι) :
    wightmanKernel S W
      (wightmanConfigTranslate a A) (wightmanConfigTranslate a B) =
    wightmanKernel S W A B := by
  rcases A with ⟨j, α, f⟩
  rcases B with ⟨k, α', g⟩
  dsimp [wightmanKernel, wightmanConfigTranslate]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  exact htrans (j + k) (osConcatIdx j k β α') a
    (wightmanConcatSchwartz j k f g)
    (wightmanConcatSchwartz j k
      (compactSchwartzTranslate j a f) (compactSchwartzTranslate k a g))
    (wightmanConcatSchwartz_translate_shift j k a f g)

theorem wightmanKernel_translate_symm
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (htrans : WightmanTranslationInvariant W)
    (a : Fin 4 → ℝ) (A B : WightmanConfig ι) :
    wightmanKernel S W (wightmanConfigTranslate a A) B =
      wightmanKernel S W A (wightmanConfigTranslate (-a) B) := by
  have h := wightmanKernel_translate_invariant S htrans (-a)
    (wightmanConfigTranslate a A) B
  rw [← wightmanConfigTranslate_add_apply, neg_add_cancel,
      wightmanConfigTranslate_zero_apply] at h
  exact h.symm

noncomputable def wightmanLiftConfigMap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (g : WightmanConfig ι → WightmanConfig ι) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  (WightmanPreHilbertSpace.equivFinsupp WData).symm.toLinearMap.comp
    ((Finsupp.lmapDomain ℂ ℂ g).comp
      (WightmanPreHilbertSpace.equivFinsupp WData).toLinearMap)

@[simp]
lemma toFinsupp_wightmanLiftConfigMap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (g : WightmanConfig ι → WightmanConfig ι)
    (Ψ : WightmanPreHilbertSpace WData) :
    (wightmanLiftConfigMap WData g Ψ).toFinsupp =
      Finsupp.mapDomain g Ψ.toFinsupp := rfl

@[simp]
lemma wightmanLiftConfigMap_id
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanLiftConfigMap WData id = LinearMap.id := by
  ext Ψ : 1
  apply WightmanPreHilbertSpace.ext
  simp

lemma wightmanLiftConfigMap_comp
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (g₁ g₂ : WightmanConfig ι → WightmanConfig ι) :
    wightmanLiftConfigMap WData (g₁ ∘ g₂) =
      (wightmanLiftConfigMap WData g₁).comp
        (wightmanLiftConfigMap WData g₂) := by
  ext Ψ : 1
  apply WightmanPreHilbertSpace.ext
  exact Finsupp.mapDomain_comp (f := g₂) (g := g₁) (v := Ψ.toFinsupp)

@[simp]
lemma wightmanLiftConfigMap_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (g : WightmanConfig ι → WightmanConfig ι) (A : WightmanConfig ι) :
    wightmanLiftConfigMap WData g (wightmanBasisPre WData A) =
      wightmanBasisPre WData (g A) := by
  apply WightmanPreHilbertSpace.ext
  simp [wightmanBasisPre]

lemma inner_wightmanLiftConfigMap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (g₁ g₂ : WightmanConfig ι → WightmanConfig ι)
    (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanLiftConfigMap WData g₁ Ψ,
      wightmanLiftConfigMap WData g₂ Φ⟫_ℂ =
      Ψ.toFinsupp.sum fun A cA =>
        Φ.toFinsupp.sum fun B cB =>
          star cA * cB * wightmanKernel S WData.W (g₁ A) (g₂ B) := by
  rw [WightmanPreHilbertSpace.inner_def, toFinsupp_wightmanLiftConfigMap,
      toFinsupp_wightmanLiftConfigMap]
  unfold wightmanPreInner
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by ring)]

noncomputable def wightmanTranslateLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  wightmanLiftConfigMap WData (wightmanConfigTranslate a)

@[simp]
lemma wightmanTranslateLM_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanTranslateLM WData 0 = LinearMap.id := by
  unfold wightmanTranslateLM
  rw [wightmanConfigTranslate_zero, wightmanLiftConfigMap_id]

lemma wightmanTranslateLM_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a b : Fin 4 → ℝ) :
    wightmanTranslateLM WData (a + b) =
      (wightmanTranslateLM WData a).comp (wightmanTranslateLM WData b) := by
  unfold wightmanTranslateLM
  rw [wightmanConfigTranslate_add, wightmanLiftConfigMap_comp]

@[simp]
lemma wightmanTranslateLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ)
    (A : WightmanConfig ι) :
    wightmanTranslateLM WData a (wightmanBasisPre WData A) =
      wightmanBasisPre WData (wightmanConfigTranslate a A) :=
  wightmanLiftConfigMap_wightmanBasisPre WData (wightmanConfigTranslate a) A

@[simp]
lemma wightmanTranslateLM_vacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (a : Fin 4 → ℝ) :
    wightmanTranslateLM WData a (wightmanVacuumPre WData) =
      wightmanVacuumPre WData := by
  unfold wightmanVacuumPre
  rw [wightmanTranslateLM_wightmanBasisPre, wightmanConfigTranslate_vacuum]

theorem inner_wightmanTranslateLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (a : Fin 4 → ℝ) (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanTranslateLM WData a Ψ, wightmanTranslateLM WData a Φ⟫_ℂ =
      ⟪Ψ, Φ⟫_ℂ := by
  unfold wightmanTranslateLM
  rw [inner_wightmanLiftConfigMap WData
      (wightmanConfigTranslate a) (wightmanConfigTranslate a) Ψ Φ,
      WightmanPreHilbertSpace.inner_def]
  unfold wightmanPreInner
  refine Finsupp.sum_congr (fun A _ => Finsupp.sum_congr (fun B _ => ?_))
  rw [wightmanKernel_translate_invariant S htrans a A B]

theorem norm_wightmanTranslateLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (a : Fin 4 → ℝ) (Ψ : WightmanPreHilbertSpace WData) :
    ‖wightmanTranslateLM WData a Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanTranslateLM WData htrans a Ψ Ψ]

noncomputable def wightmanTranslatePreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    WightmanPreHilbertSpace WData →L[ℂ] WightmanPreHilbertSpace WData :=
  (wightmanTranslateLM WData a).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_wightmanTranslateLM WData htrans a Ψ])

noncomputable def wightmanTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    WightmanHilbert WData →L[ℂ] WightmanHilbert WData :=
  (wightmanTranslatePreCLM WData htrans a).completion

@[simp]
lemma wightmanTranslate_toWightmanHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanTranslate WData htrans a (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData (wightmanTranslateLM WData a Ψ) :=
  ContinuousLinearMap.completion_apply_coe
    (wightmanTranslatePreCLM WData htrans a) Ψ

@[simp]
theorem wightmanTranslate_wightmanBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ)
    (A : WightmanConfig ι) :
    wightmanTranslate WData htrans a (wightmanBasis WData A) =
      wightmanBasis WData (wightmanConfigTranslate a A) := by
  dsimp [wightmanBasis]
  rw [wightmanTranslate_toWightmanHilbert,
      wightmanTranslateLM_wightmanBasisPre]

@[simp]
theorem wightmanTranslate_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    wightmanTranslate WData htrans a (wightmanVacuum WData) =
      wightmanVacuum WData := by
  dsimp [wightmanVacuum]
  rw [wightmanTranslate_toWightmanHilbert, wightmanTranslateLM_vacuumPre]

@[simp]
theorem wightmanTranslate_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) :
    wightmanTranslate WData htrans 0 =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanTranslate WData htrans 0 (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData Ψ
    rw [wightmanTranslate_toWightmanHilbert, wightmanTranslateLM_zero,
        LinearMap.id_apply]

theorem wightmanTranslate_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a b : Fin 4 → ℝ) :
    wightmanTranslate WData htrans (a + b) =
      (wightmanTranslate WData htrans a).comp
        (wightmanTranslate WData htrans b) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanTranslate WData htrans (a + b)
        (toWightmanHilbert WData Ψ) =
      wightmanTranslate WData htrans a
        (wightmanTranslate WData htrans b (toWightmanHilbert WData Ψ))
    rw [wightmanTranslate_toWightmanHilbert,
        wightmanTranslate_toWightmanHilbert,
        wightmanTranslate_toWightmanHilbert,
        wightmanTranslateLM_add, LinearMap.comp_apply]

theorem wightmanTranslate_neg_comp
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    (wightmanTranslate WData htrans (-a)).comp
      (wightmanTranslate WData htrans a) =
    ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  rw [← wightmanTranslate_add, neg_add_cancel, wightmanTranslate_zero]

theorem wightmanTranslate_comp_neg
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    (wightmanTranslate WData htrans a).comp
      (wightmanTranslate WData htrans (-a)) =
    ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  rw [← wightmanTranslate_add, add_neg_cancel, wightmanTranslate_zero]

theorem inner_wightmanTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ)
    (x y : WightmanHilbert WData) :
    ⟪wightmanTranslate WData htrans a x,
      wightmanTranslate WData htrans a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪wightmanTranslate WData htrans a (toWightmanHilbert WData Ψ),
        wightmanTranslate WData htrans a (toWightmanHilbert WData Φ)⟫_ℂ =
      ⟪toWightmanHilbert WData Ψ, toWightmanHilbert WData Φ⟫_ℂ
    rw [wightmanTranslate_toWightmanHilbert,
        wightmanTranslate_toWightmanHilbert,
        inner_toWightmanHilbert, inner_toWightmanHilbert,
        inner_wightmanTranslateLM WData htrans a Ψ Φ]

@[simp]
theorem norm_wightmanTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ)
    (x : WightmanHilbert WData) :
    ‖wightmanTranslate WData htrans a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanTranslate WData htrans a x x]

theorem inner_wightmanTranslate_adjoint
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ)
    (x y : WightmanHilbert WData) :
    ⟪wightmanTranslate WData htrans a x, y⟫_ℂ =
      ⟪x, wightmanTranslate WData htrans (-a) y⟫_ℂ := by
  rw [← inner_wightmanTranslate WData htrans (-a)
      (wightmanTranslate WData htrans a x) y]
  change ⟪((wightmanTranslate WData htrans (-a)).comp
      (wightmanTranslate WData htrans a)) x,
    wightmanTranslate WData htrans (-a) y⟫_ℂ = _
  rw [wightmanTranslate_neg_comp, ContinuousLinearMap.id_apply]

noncomputable def wightmanTranslateLinearIsometryEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    WightmanHilbert WData ≃ₗᵢ[ℂ] WightmanHilbert WData where
  toFun := wightmanTranslate WData htrans a
  map_add' := (wightmanTranslate WData htrans a).map_add
  map_smul' := (wightmanTranslate WData htrans a).map_smul
  invFun := wightmanTranslate WData htrans (-a)
  left_inv x := by
    change ((wightmanTranslate WData htrans (-a)).comp
      (wightmanTranslate WData htrans a)) x = x
    rw [wightmanTranslate_neg_comp, ContinuousLinearMap.id_apply]
  right_inv x := by
    change ((wightmanTranslate WData htrans a).comp
      (wightmanTranslate WData htrans (-a))) x = x
    rw [wightmanTranslate_comp_neg, ContinuousLinearMap.id_apply]
  norm_map' := norm_wightmanTranslate WData htrans a

noncomputable def wightmanSpatialTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 3 → ℝ) :
    WightmanHilbert WData →L[ℂ] WightmanHilbert WData :=
  wightmanTranslate WData htrans (euclidSpatialVec a)

noncomputable def wightmanTimeTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (t : ℝ) :
    WightmanHilbert WData →L[ℂ] WightmanHilbert WData :=
  wightmanTranslate WData htrans (euclidTimeVec t)

@[simp]
theorem wightmanSpatialTranslate_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) :
    wightmanSpatialTranslate WData htrans 0 =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  unfold wightmanSpatialTranslate
  rw [euclidSpatialVec_zero, wightmanTranslate_zero]

theorem wightmanSpatialTranslate_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a b : Fin 3 → ℝ) :
    wightmanSpatialTranslate WData htrans (a + b) =
      (wightmanSpatialTranslate WData htrans a).comp
        (wightmanSpatialTranslate WData htrans b) := by
  unfold wightmanSpatialTranslate
  rw [euclidSpatialVec_add, wightmanTranslate_add]

@[simp]
theorem wightmanSpatialTranslate_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 3 → ℝ) :
    wightmanSpatialTranslate WData htrans a (wightmanVacuum WData) =
      wightmanVacuum WData :=
  wightmanTranslate_vacuum WData htrans (euclidSpatialVec a)

@[simp]
theorem wightmanTimeTranslate_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) :
    wightmanTimeTranslate WData htrans 0 =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  unfold wightmanTimeTranslate
  rw [euclidTimeVec_zero, wightmanTranslate_zero]

theorem wightmanTimeTranslate_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (t₁ t₂ : ℝ) :
    wightmanTimeTranslate WData htrans (t₁ + t₂) =
      (wightmanTimeTranslate WData htrans t₁).comp
        (wightmanTimeTranslate WData htrans t₂) := by
  unfold wightmanTimeTranslate
  rw [euclidTimeVec_add, wightmanTranslate_add]

@[simp]
theorem wightmanTimeTranslate_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (t : ℝ) :
    wightmanTimeTranslate WData htrans t (wightmanVacuum WData) =
      wightmanVacuum WData :=
  wightmanTranslate_vacuum WData htrans (euclidTimeVec t)

omit [Fintype ι] [DecidableEq ι] in
lemma euclidTimeVec_add_euclidSpatialVec (a : Fin 4 → ℝ) :
    euclidTimeVec (a 0) + euclidSpatialVec (spatialPart a) = a := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [euclidTimeVec, euclidSpatialVec]
  · intro i
    simp [euclidTimeVec, euclidSpatialVec, spatialPart]

theorem wightmanTranslate_eq_time_comp_spatial
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    wightmanTranslate WData htrans a =
      (wightmanTimeTranslate WData htrans (a 0)).comp
        (wightmanSpatialTranslate WData htrans (spatialPart a)) := by
  unfold wightmanTimeTranslate wightmanSpatialTranslate
  rw [← wightmanTranslate_add, euclidTimeVec_add_euclidSpatialVec]

theorem wightmanSpatialTranslate_comm_wightmanTimeTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (a : Fin 3 → ℝ) (t : ℝ) :
    (wightmanSpatialTranslate WData htrans a).comp
      (wightmanTimeTranslate WData htrans t) =
    (wightmanTimeTranslate WData htrans t).comp
      (wightmanSpatialTranslate WData htrans a) := by
  unfold wightmanSpatialTranslate wightmanTimeTranslate
  rw [← wightmanTranslate_add, ← wightmanTranslate_add,
      add_comm (euclidSpatialVec a) (euclidTimeVec t)]

omit [Fintype ι] [DecidableEq ι] in
lemma hasCompactSupport_schwartzLorentzCLM (n : ℕ) (A : SL2C)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :
    HasCompactSupport (schwartzLorentzCLM n A f : (Fin n → Fin 4 → ℝ) → ℂ) := by
  have hK : IsCompact
      ((lorentzEquiv n A⁻¹) ''
        tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :=
    hf.isCompact.image (lorentzEquiv n A⁻¹).continuous
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨lorentzEquiv n A x, subset_tsupport _ (Function.mem_support.mpr hx), ?_⟩
  change lorentzActLM n A⁻¹ (lorentzActLM n A x) = x
  rw [lorentzActLM_mul, inv_mul_cancel, lorentzActLM_one]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def compactSchwartzLorentz (n : ℕ) (A : SL2C)
    (f : CompactSchwartz n) : CompactSchwartz n :=
  ⟨schwartzLorentzCLM n A⁻¹ f.val,
   hasCompactSupport_schwartzLorentzCLM n A⁻¹ f.val f.property⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzLorentz_val (n : ℕ) (A : SL2C) (f : CompactSchwartz n) :
    (compactSchwartzLorentz n A f).val = schwartzLorentzCLM n A⁻¹ f.val := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzLorentz_one (n : ℕ) (f : CompactSchwartz n) :
    compactSchwartzLorentz n 1 f = f := by
  ext x
  change f.val (lorentzActLM n (1 : SL2C)⁻¹ x) = f.val x
  rw [inv_one, lorentzActLM_one]

omit [Fintype ι] [DecidableEq ι] in
lemma compactSchwartzLorentz_mul (n : ℕ) (A B : SL2C) (f : CompactSchwartz n) :
    compactSchwartzLorentz n (A * B) f =
      compactSchwartzLorentz n A (compactSchwartzLorentz n B f) := by
  ext x
  change f.val (lorentzActLM n (A * B)⁻¹ x) =
    f.val (lorentzActLM n B⁻¹ (lorentzActLM n A⁻¹ x))
  rw [lorentzActLM_mul, _root_.mul_inv_rev]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzLorentz_fin0 (A : SL2C) (f : CompactSchwartz 0) :
    compactSchwartzLorentz 0 A f = f := by
  ext x
  change f.val (fun i => (lorentzOfSL2C A⁻¹).mulVec (x i)) = f.val x
  congr 1
  ext i
  exact Fin.elim0 i

omit [Fintype ι] [DecidableEq ι] in
lemma compactSchwartzLorentz_translate (n : ℕ) (A : SL2C) (a : Fin 4 → ℝ)
    (f : CompactSchwartz n) :
    compactSchwartzLorentz n A (compactSchwartzTranslate n a f) =
      compactSchwartzTranslate n ((lorentzOfSL2C A).mulVec a)
        (compactSchwartzLorentz n A f) := by
  ext x
  change f.val (fun i => (lorentzOfSL2C A⁻¹).mulVec (x i) - a) =
    f.val (fun i =>
      (lorentzOfSL2C A⁻¹).mulVec (x i - (lorentzOfSL2C A).mulVec a))
  congr 1
  ext i μ
  have h_sub : (lorentzOfSL2C A⁻¹).mulVec (x i - (lorentzOfSL2C A).mulVec a) =
      (lorentzOfSL2C A⁻¹).mulVec (x i) -
        (lorentzOfSL2C A⁻¹).mulVec ((lorentzOfSL2C A).mulVec a) :=
    Matrix.mulVec_sub (lorentzOfSL2C A⁻¹) (x i) ((lorentzOfSL2C A).mulVec a)
  have h_inv : (lorentzOfSL2C A⁻¹).mulVec ((lorentzOfSL2C A).mulVec a) = a := by
    rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, inv_mul_cancel,
        lorentzOfSL2C_one, Matrix.one_mulVec]
  rw [h_sub, h_inv]

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConcatSchwartz_lorentz_rel (j k : ℕ) (A : SL2C)
    (f : CompactSchwartz j) (g : CompactSchwartz k)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    wightmanConcatSchwartz j k
      (compactSchwartzLorentz j A f) (compactSchwartzLorentz k A g)
      (fun i => (lorentzOfSL2C A).mulVec (x i)) =
    wightmanConcatSchwartz j k f g x := by
  simp only [wightmanConcatSchwartz_apply, compactSchwartzLorentz_val]
  rw [schwartzLorentz_rel j A f.val (fun i => x (Fin.castAdd k (Fin.rev i))),
      schwartzLorentz_rel k A g.val (fun i => x (Fin.natAdd j i))]

omit [Fintype ι] [DecidableEq ι] in
def WightmanScalarLorentzInvariant (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (A : SL2C)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    (∀ x : Fin n → Fin 4 → ℝ,
      f' (fun i => (lorentzOfSL2C A).mulVec (x i)) = f x) →
    W n α f' = W n α f

theorem wightmanScalarLorentzInvariant_of_poincare_rep_eq_one
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (hP : PoincareCovariant R W) (hrep : ∀ A : SL2C, R.rep A = 1) :
    WightmanScalarLorentzInvariant W := by
  intro n α A f f' hf'
  have h_poinc : ∀ x : Fin n → Fin 4 → ℝ,
      f' (fun i => poincareAct 0 A (x i)) = f x := by
    intro x
    dsimp [poincareAct]
    simp only [add_zero]
    exact hf' x
  have h := hP n 0 A f f' h_poinc α
  have h_prod : ∀ β : Fin n → ι,
      (∏ i : Fin n, R.rep A (α i) (β i)) = if α = β then 1 else 0 := by
    intro β
    simp_rw [hrep A]
    by_cases hαβ : α = β
    · subst hαβ
      simp
    · rw [ite_eq_right hαβ]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact hαβ (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Matrix.one_apply_ne hi])
  simp_rw [h_prod, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  exact h

theorem wightmanScalarLorentzInvariant_of_poincare_trivialRep
    {W : WightmanFamily Unit} (hP : PoincareCovariant trivialRep W) :
    WightmanScalarLorentzInvariant W :=
  wightmanScalarLorentzInvariant_of_poincare_rep_eq_one
    trivialRep hP (fun _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wightmanConfigLorentz (A : SL2C)
    (C : WightmanConfig ι) : WightmanConfig ι :=
  ⟨C.1, (C.2.1, compactSchwartzLorentz C.1 A C.2.2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigLorentz_one_apply (C : WightmanConfig ι) :
    wightmanConfigLorentz 1 C = C := by
  rcases C with ⟨n, α, f⟩
  dsimp [wightmanConfigLorentz]
  rw [compactSchwartzLorentz_one]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigLorentz_one :
    wightmanConfigLorentz (ι := ι) 1 = id := by
  ext C : 1
  exact wightmanConfigLorentz_one_apply C

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConfigLorentz_mul_apply (A B : SL2C) (C : WightmanConfig ι) :
    wightmanConfigLorentz (A * B) C =
      wightmanConfigLorentz A (wightmanConfigLorentz B C) := by
  rcases C with ⟨n, α, f⟩
  dsimp [wightmanConfigLorentz]
  rw [compactSchwartzLorentz_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConfigLorentz_mul (A B : SL2C) :
    wightmanConfigLorentz (ι := ι) (A * B) =
      wightmanConfigLorentz A ∘ wightmanConfigLorentz B := by
  ext C : 1
  exact wightmanConfigLorentz_mul_apply A B C

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanConfigLorentz_vacuum (A : SL2C) :
    wightmanConfigLorentz A (wightmanVacuumConfig ι) =
      wightmanVacuumConfig ι := by
  dsimp [wightmanConfigLorentz, wightmanVacuumConfig, wightmanBaseConfig]
  rw [compactSchwartzLorentz_fin0]

omit [Fintype ι] [DecidableEq ι] in
lemma wightmanConfigLorentz_translate (A : SL2C) (a : Fin 4 → ℝ) :
    wightmanConfigLorentz (ι := ι) A ∘ wightmanConfigTranslate a =
      wightmanConfigTranslate ((lorentzOfSL2C A).mulVec a) ∘
        wightmanConfigLorentz A := by
  ext C : 1
  rcases C with ⟨n, α, f⟩
  dsimp [wightmanConfigLorentz, wightmanConfigTranslate]
  rw [compactSchwartzLorentz_translate]

theorem wightmanKernel_scalarLorentz_invariant
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (hlor : WightmanScalarLorentzInvariant W)
    (A : SL2C) (C₁ C₂ : WightmanConfig ι) :
    wightmanKernel S W
      (wightmanConfigLorentz A C₁) (wightmanConfigLorentz A C₂) =
    wightmanKernel S W C₁ C₂ := by
  rcases C₁ with ⟨j, α, f⟩
  rcases C₂ with ⟨k, α', g⟩
  dsimp [wightmanKernel, wightmanConfigLorentz]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  exact hlor (j + k) (osConcatIdx j k β α') A
    (wightmanConcatSchwartz j k f g)
    (wightmanConcatSchwartz j k
      (compactSchwartzLorentz j A f) (compactSchwartzLorentz k A g))
    (wightmanConcatSchwartz_lorentz_rel j k A f g)

noncomputable def wightmanScalarLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] WightmanPreHilbertSpace WData :=
  wightmanLiftConfigMap WData (wightmanConfigLorentz A)

@[simp]
lemma wightmanScalarLorentzLM_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    wightmanScalarLorentzLM WData 1 = LinearMap.id := by
  unfold wightmanScalarLorentzLM
  rw [wightmanConfigLorentz_one, wightmanLiftConfigMap_id]

lemma wightmanScalarLorentzLM_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : SL2C) :
    wightmanScalarLorentzLM WData (A * B) =
      (wightmanScalarLorentzLM WData A).comp
        (wightmanScalarLorentzLM WData B) := by
  unfold wightmanScalarLorentzLM
  rw [wightmanConfigLorentz_mul, wightmanLiftConfigMap_comp]

@[simp]
lemma wightmanScalarLorentzLM_vacuumPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : SL2C) :
    wightmanScalarLorentzLM WData A (wightmanVacuumPre WData) =
      wightmanVacuumPre WData := by
  dsimp [wightmanScalarLorentzLM, wightmanVacuumPre]
  rw [wightmanLiftConfigMap_wightmanBasisPre, wightmanConfigLorentz_vacuum]

theorem inner_wightmanScalarLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W)
    (A : SL2C) (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪wightmanScalarLorentzLM WData A Ψ,
      wightmanScalarLorentzLM WData A Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  unfold wightmanScalarLorentzLM
  rw [inner_wightmanLiftConfigMap WData
      (wightmanConfigLorentz A) (wightmanConfigLorentz A) Ψ Φ,
      WightmanPreHilbertSpace.inner_def]
  unfold wightmanPreInner
  refine Finsupp.sum_congr (fun C₁ _ => Finsupp.sum_congr (fun C₂ _ => ?_))
  rw [wightmanKernel_scalarLorentz_invariant S hlor A C₁ C₂]

theorem norm_wightmanScalarLorentzLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W)
    (A : SL2C) (Ψ : WightmanPreHilbertSpace WData) :
    ‖wightmanScalarLorentzLM WData A Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanScalarLorentzLM WData hlor A Ψ Ψ]

noncomputable def wightmanScalarLorentzPreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C) :
    WightmanPreHilbertSpace WData →L[ℂ] WightmanPreHilbertSpace WData :=
  (wightmanScalarLorentzLM WData A).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_wightmanScalarLorentzLM WData hlor A Ψ])

noncomputable def wightmanScalarLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C) :
    WightmanHilbert WData →L[ℂ] WightmanHilbert WData :=
  (wightmanScalarLorentzPreCLM WData hlor A).completion

@[simp]
lemma wightmanScalarLorentz_toWightmanHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C)
    (Ψ : WightmanPreHilbertSpace WData) :
    wightmanScalarLorentz WData hlor A (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData (wightmanScalarLorentzLM WData A Ψ) :=
  ContinuousLinearMap.completion_apply_coe
    (wightmanScalarLorentzPreCLM WData hlor A) Ψ

@[simp]
theorem wightmanScalarLorentz_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) :
    wightmanScalarLorentz WData hlor 1 =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanScalarLorentz WData hlor 1
      (toWightmanHilbert WData Ψ) = toWightmanHilbert WData Ψ
    rw [wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentzLM_one, LinearMap.id_apply]

theorem wightmanScalarLorentz_mul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A B : SL2C) :
    wightmanScalarLorentz WData hlor (A * B) =
      (wightmanScalarLorentz WData hlor A).comp
        (wightmanScalarLorentz WData hlor B) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanScalarLorentz WData hlor (A * B)
        (toWightmanHilbert WData Ψ) =
      wightmanScalarLorentz WData hlor A
        (wightmanScalarLorentz WData hlor B (toWightmanHilbert WData Ψ))
    rw [wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentzLM_mul, LinearMap.comp_apply]

@[simp]
theorem wightmanScalarLorentz_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C) :
    wightmanScalarLorentz WData hlor A (wightmanVacuum WData) =
      wightmanVacuum WData := by
  dsimp [wightmanVacuum]
  rw [wightmanScalarLorentz_toWightmanHilbert,
      wightmanScalarLorentzLM_vacuumPre]

theorem inner_wightmanScalarLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C)
    (x y : WightmanHilbert WData) :
    ⟪wightmanScalarLorentz WData hlor A x,
      wightmanScalarLorentz WData hlor A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪wightmanScalarLorentz WData hlor A (toWightmanHilbert WData Ψ),
        wightmanScalarLorentz WData hlor A (toWightmanHilbert WData Φ)⟫_ℂ =
      ⟪toWightmanHilbert WData Ψ, toWightmanHilbert WData Φ⟫_ℂ
    rw [wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentz_toWightmanHilbert,
        inner_toWightmanHilbert, inner_toWightmanHilbert,
        inner_wightmanScalarLorentzLM WData hlor A Ψ Φ]

@[simp]
theorem norm_wightmanScalarLorentz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hlor : WightmanScalarLorentzInvariant WData.W) (A : SL2C)
    (x : WightmanHilbert WData) :
    ‖wightmanScalarLorentz WData hlor A x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanScalarLorentz WData hlor A x x]

theorem wightmanScalarLorentz_comp_wightmanTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (hlor : WightmanScalarLorentzInvariant WData.W)
    (A : SL2C) (a : Fin 4 → ℝ) :
    (wightmanScalarLorentz WData hlor A).comp
      (wightmanTranslate WData htrans a) =
    (wightmanTranslate WData htrans ((lorentzOfSL2C A).mulVec a)).comp
      (wightmanScalarLorentz WData hlor A) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanScalarLorentz WData hlor A
        (wightmanTranslate WData htrans a (toWightmanHilbert WData Ψ)) =
      wightmanTranslate WData htrans ((lorentzOfSL2C A).mulVec a)
        (wightmanScalarLorentz WData hlor A (toWightmanHilbert WData Ψ))
    rw [wightmanTranslate_toWightmanHilbert,
        wightmanScalarLorentz_toWightmanHilbert,
        wightmanScalarLorentz_toWightmanHilbert,
        wightmanTranslate_toWightmanHilbert]
    congr 1
    dsimp [wightmanScalarLorentzLM, wightmanTranslateLM]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← wightmanLiftConfigMap_comp, ← wightmanLiftConfigMap_comp,
        wightmanConfigLorentz_translate]

@[simp]
theorem wightmanBasis_translate_eq_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (a : Fin 4 → ℝ) (A : WightmanConfig ι) :
    wightmanBasis WData (wightmanConfigTranslate a A) =
      wightmanBasis WData A := by
  have h_eq :
      toWightmanHilbert WData
        (wightmanBasisPre WData (wightmanConfigTranslate a A)) =
      toWightmanHilbert WData (wightmanBasisPre WData A) := by
    refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
    · rw [inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          integral_wightmanConfigTranslate]
      rfl
    · rw [inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          integral_wightmanConfigTranslate]
      rfl
    · rw [inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
          integral_wightmanConfigTranslate]
      rfl
  exact h_eq

@[simp]
theorem wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (hspec : ZeroMomentumSpectrumCondition WData.W)
    (htrans : WightmanTranslationInvariant WData.W) (a : Fin 4 → ℝ) :
    wightmanTranslate WData htrans a =
      ContinuousLinearMap.id ℂ (WightmanHilbert WData) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanTranslate WData htrans a (toWightmanHilbert WData Ψ) =
      toWightmanHilbert WData Ψ
    have h_expand : toWightmanHilbert WData Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • wightmanBasis WData A := by
      conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
    rw [h_expand, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul, wightmanTranslate_wightmanBasis,
        wightmanBasis_translate_eq_of_zeroMomentumSpectrumCondition WData hspec a A]

@[simp]
theorem osSpatialTranslate_eq_id_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (htrans : OSTranslationInvariant D.𝒮) (b : Fin 3 → ℝ) :
    osSpatialTranslate D htrans b = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialTranslate D htrans b (toOSHilbert D Ψ) = toOSHilbert D Ψ
    have h_expand : toOSHilbert D Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis D A := by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toOSHilbert D).map_smul _ _)
    rw [h_expand, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul]
    congr 1
    dsimp [osBasis]
    rw [osSpatialTranslate_toOSHilbert]
    unfold osSpatialTranslateLM
    rw [osLiftConfigMap_osBasisPre]
    change osBasis D (osConfigSpatialShift b A) = osBasis D A
    rw [osBasis_eq_osIndexedBaseConfig_of_vladimirov D hspec h_schw (osConfigSpatialShift b A),
        osBasis_eq_osIndexedBaseConfig_of_vladimirov D hspec h_schw A]
    rfl

@[simp]
theorem osContractionSemigroup_eq_id_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (hcontr : OSContractionCondition D) (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup D hcontr τ hτ =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ) =
      toOSHilbert D Ψ
    have h_expand : toOSHilbert D Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis D A := by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toOSHilbert D).map_smul _ _)
    rw [h_expand, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul]
    congr 1
    dsimp [osBasis]
    rw [osContractionSemigroup_toOSHilbert]
    unfold osTimeShiftLM
    rw [osLiftConfigMap_osBasisPre]
    change osBasis D (osConfigTimeShift τ hτ A) = osBasis D A
    rw [osBasis_eq_osIndexedBaseConfig_of_vladimirov D hspec h_schw (osConfigTimeShift τ hτ A),
        osBasis_eq_osIndexedBaseConfig_of_vladimirov D hspec h_schw A]
    rfl

theorem vladimirovOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (htrans_os : OSTranslationInvariant D.𝒮)
    (htrans_W : WightmanTranslationInvariant
      (wightmanPositiveDataOfOSData D W hspec h_schw).W)
    (b : Fin 3 → ℝ) (x : OSHilbert D) :
    vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw
      (osSpatialTranslate D htrans_os b x) =
    wightmanSpatialTranslate (wightmanPositiveDataOfOSData D W hspec h_schw)
      htrans_W b
      (vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw x) := by
  unfold wightmanSpatialTranslate
  rw [osSpatialTranslate_eq_id_of_vladimirov D hspec h_schw htrans_os b,
      wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
        (wightmanPositiveDataOfOSData D W hspec h_schw) hspec htrans_W
        (euclidSpatialVec b),
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem vladimirovOSWightmanLinearIsometryEquiv_intertwines_contraction_timeTranslate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (hcontr : OSContractionCondition D)
    (htrans_W : WightmanTranslationInvariant
      (wightmanPositiveDataOfOSData D W hspec h_schw).W)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : OSHilbert D) :
    vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw
      (osContractionSemigroup D hcontr τ hτ x) =
    wightmanTimeTranslate (wightmanPositiveDataOfOSData D W hspec h_schw)
      htrans_W τ
      (vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw x) := by
  unfold wightmanTimeTranslate
  rw [osContractionSemigroup_eq_id_of_vladimirov D hspec h_schw hcontr τ hτ,
      wightmanTranslate_eq_id_of_zeroMomentumSpectrumCondition
        (wightmanPositiveDataOfOSData D W hspec h_schw) hspec htrans_W
        (euclidTimeVec τ),
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem fourMomentumW_wightmanTranslationInvariant (q : Fin 4 → ℝ) :
    WightmanTranslationInvariant (fourMomentumW q) :=
  wightmanTranslationInvariant_of_tubeTranslationInvariant
    (fourMomentumTubeExtension q) (fourMomentumTubeTranslationInvariant q)

@[simp]
theorem fourMomentumEvenWightmanTerm_translate (q a : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    fourMomentumEvenWightmanTerm q (wightmanConfigTranslate a A) =
      fourMomentumEvenWightmanTerm q A := by
  unfold fourMomentumEvenWightmanTerm wightmanConfigTranslate
  dsimp only [compactSchwartzTranslate_val]
  by_cases hn : A.1 % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_schwartzDiagTranslateN,
        sum_alternatingMomentum_of_even A.1 hn q]
    have h0 : minkowskiInner 0 a = 0 := by
      simp [minkowskiInner_explicit]
    rw [h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  · rw [ite_eq_right hn, ite_eq_right hn]

@[simp]
theorem fourMomentumOddWightmanTerm_translate (q a : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    fourMomentumOddWightmanTerm q (wightmanConfigTranslate a A) =
      Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) *
        fourMomentumOddWightmanTerm q A := by
  unfold fourMomentumOddWightmanTerm wightmanConfigTranslate
  dsimp only [compactSchwartzTranslate_val]
  by_cases hn : A.1 % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_schwartzDiagTranslateN,
        sum_neg_alternatingMomentum_of_odd A.1 hn q]
    congr 2
    have h_neg : minkowskiInner (-q) a = -minkowskiInner q a := by
      simp [minkowskiInner_explicit]
      ring
    rw [h_neg, Complex.ofReal_neg, mul_neg, neg_neg]
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

theorem wightmanBasis_fourMomentumWightmanData_translate
    (q a : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    wightmanBasis (fourMomentumWightmanData q)
      (wightmanConfigTranslate a A) =
      fourMomentumEvenWightmanTerm q A •
        wightmanVacuum (fourMomentumWightmanData q) +
      (Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) *
        fourMomentumOddWightmanTerm q A) •
        fourMomentumWightmanOneParticle q := by
  rw [wightmanBasis_fourMomentumWightmanData_eq,
      fourMomentumEvenWightmanTerm_translate,
      fourMomentumOddWightmanTerm_translate]

@[simp]
theorem wightmanTranslate_fourMomentumWightmanOneParticle
    (q a : Fin 4 → ℝ) :
    wightmanTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) a
      (fourMomentumWightmanOneParticle q) =
    Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) •
      fourMomentumWightmanOneParticle q := by
  let htransW : WightmanTranslationInvariant (fourMomentumWightmanData q).W :=
    fourMomentumW_wightmanTranslationInvariant q
  change wightmanTranslate (fourMomentumWightmanData q) htransW a
      (wightmanBasis (fourMomentumWightmanData q)
        (fourMomentumWightmanOneParticleConfig q)) = _
  rw [wightmanTranslate_wightmanBasis,
      wightmanBasis_fourMomentumWightmanData_translate,
      fourMomentumEvenWightmanTerm_oneParticleConfig,
      fourMomentumOddWightmanTerm_oneParticleConfig,
      zero_smul, zero_add, mul_one]

theorem wightmanTranslate_fourMomentumWightmanData_apply
    (q a : Fin 4 → ℝ) (Φ : WightmanHilbert (fourMomentumWightmanData q)) :
    wightmanTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) a Φ =
    ⟪wightmanVacuum (fourMomentumWightmanData q), Φ⟫_ℂ •
      wightmanVacuum (fourMomentumWightmanData q) +
    Complex.exp (Complex.I * ((minkowskiInner q a : ℝ) : ℂ)) •
      (⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ •
        fourMomentumWightmanOneParticle q) := by
  let htransW : WightmanTranslationInvariant (fourMomentumWightmanData q).W :=
    fourMomentumW_wightmanTranslationInvariant q
  have h1 := wightmanTranslate_fourMomentumWightmanOneParticle q a
  change wightmanTranslate (fourMomentumWightmanData q) htransW a _ = _ at h1
  change wightmanTranslate (fourMomentumWightmanData q) htransW a Φ = _
  conv_lhs => rw [fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [map_add, map_smul, map_smul, wightmanTranslate_vacuum, h1,
      smul_smul, mul_comm ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ, ← smul_smul]

lemma fourMomentumSpatialPhase_eq_exp_minkowskiInner
    (q : Fin 4 → ℝ) (b : Fin 3 → ℝ) :
    fourMomentumSpatialPhase q b =
      Complex.exp
        (Complex.I * ((minkowskiInner q (euclidSpatialVec b) : ℝ) : ℂ)) := by
  unfold fourMomentumSpatialPhase
  rw [minkowskiInner_explicit]
  congr 1
  simp [minkowskiInnerC, wickEmbed, euclidSpatialVec]
  ring

@[simp]
theorem wightmanSpatialTranslate_fourMomentumWightmanOneParticle
    (q : Fin 4 → ℝ) (b : Fin 3 → ℝ) :
    wightmanSpatialTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) b
      (fourMomentumWightmanOneParticle q) =
    fourMomentumSpatialPhase q b • fourMomentumWightmanOneParticle q := by
  unfold wightmanSpatialTranslate
  rw [wightmanTranslate_fourMomentumWightmanOneParticle,
      fourMomentumSpatialPhase_eq_exp_minkowskiInner]

theorem fourMomentumOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
    (q : Fin 4 → ℝ)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (b : Fin 3 → ℝ) (Φ : OSHilbert (fourMomentumOSData q)) :
    fourMomentumOSWightmanLinearIsometryEquiv q
      (osSpatialTranslate (fourMomentumOSData q) htrans b Φ) =
    wightmanSpatialTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) b
      (fourMomentumOSWightmanLinearIsometryEquiv q Φ) := by
  let htransW : WightmanTranslationInvariant (fourMomentumWightmanData q).W :=
    fourMomentumW_wightmanTranslationInvariant q
  have h1 := wightmanSpatialTranslate_fourMomentumWightmanOneParticle q b
  change wightmanSpatialTranslate (fourMomentumWightmanData q) htransW b _ = _ at h1
  change _ = wightmanSpatialTranslate (fourMomentumWightmanData q) htransW b _
  conv_lhs => rw [osSpatialTranslate_fourMomentumOSData_apply q htrans b Φ]
  conv_rhs =>
    rw [fourMomentumHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [map_add, map_smul, map_smul, map_smul,
      map_add, map_smul, map_smul,
      fourMomentumOSWightmanLinearIsometryEquiv_osVacuum,
      fourMomentumOSWightmanLinearIsometryEquiv_oneParticle,
      map_add, map_smul, map_smul,
      wightmanSpatialTranslate_vacuum, h1,
      smul_smul, smul_smul, mul_comm]

lemma laplaceExp_mul_I_neg_eq_exp_minkowskiInner_euclidTimeVec
    (q : Fin 4 → ℝ) (t : ℝ) :
    laplaceExp (q 0) (Complex.I * ((-t : ℝ) : ℂ)) =
      Complex.exp
        (Complex.I * ((minkowskiInner q (euclidTimeVec t) : ℝ) : ℂ)) := by
  unfold laplaceExp
  rw [minkowskiInner_explicit]
  congr 1
  dsimp [euclidTimeVec]
  push_cast
  ring

theorem fourMomentumOSHolomorphicSemigroup_realTimeUnitary_apply
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) (t : ℝ)
    (Φ : OSHilbert (fourMomentumOSData q)) :
    (fourMomentumOSHolomorphicSemigroup hq0).realTimeUnitary (-t) Φ =
      ⟪osVacuum (fourMomentumOSData q), Φ⟫_ℂ •
        osVacuum (fourMomentumOSData q) +
      Complex.exp
        (Complex.I * ((minkowskiInner q (euclidTimeVec t) : ℝ) : ℂ)) •
        (⟪fourMomentumOneParticle q, Φ⟫_ℂ • fourMomentumOneParticle q) := by
  change (fourMomentumOSSpectralDecomposition hq0).entireZ
      (Complex.I * ((-t : ℝ) : ℂ)) Φ = _
  rw [OSSpectralDecomposition.entireZ_apply, Fin.sum_univ_two]
  dsimp [fourMomentumOSSpectralDecomposition]
  rw [laplaceExp_zero_left, one_smul,
      laplaceExp_mul_I_neg_eq_exp_minkowskiInner_euclidTimeVec]

theorem fourMomentumOSWightmanLinearIsometryEquiv_intertwines_realTimeUnitary
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) (t : ℝ)
    (Φ : OSHilbert (fourMomentumOSData q)) :
    fourMomentumOSWightmanLinearIsometryEquiv q
      ((fourMomentumOSHolomorphicSemigroup hq0).realTimeUnitary (-t) Φ) =
    wightmanTimeTranslate (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) t
      (fourMomentumOSWightmanLinearIsometryEquiv q Φ) := by
  let htransW : WightmanTranslationInvariant (fourMomentumWightmanData q).W :=
    fourMomentumW_wightmanTranslationInvariant q
  change _ = wightmanTimeTranslate (fourMomentumWightmanData q) htransW t
    (fourMomentumOSWightmanLinearIsometryEquiv q Φ)
  have h_tt : ∀ ψ : WightmanHilbert (fourMomentumWightmanData q),
      wightmanTranslate (fourMomentumWightmanData q) htransW (euclidTimeVec t) ψ =
      ⟪wightmanVacuum (fourMomentumWightmanData q), ψ⟫_ℂ •
        wightmanVacuum (fourMomentumWightmanData q) +
      Complex.exp (Complex.I * ((minkowskiInner q (euclidTimeVec t) : ℝ) : ℂ)) •
        (⟪fourMomentumWightmanOneParticle q, ψ⟫_ℂ • fourMomentumWightmanOneParticle q) :=
    fun ψ => wightmanTranslate_fourMomentumWightmanData_apply q (euclidTimeVec t) ψ
  rw [fourMomentumOSHolomorphicSemigroup_realTimeUnitary_apply hq0 t Φ]
  conv_rhs =>
    rw [fourMomentumHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [map_add, map_smul, map_smul, map_smul,
      map_add, map_smul, map_smul,
      fourMomentumOSWightmanLinearIsometryEquiv_osVacuum,
      fourMomentumOSWightmanLinearIsometryEquiv_oneParticle]
  unfold wightmanTimeTranslate
  rw [h_tt]
  simp [inner_add_right, inner_smul_right,
    inner_wightmanVacuum_fourMomentumWightmanOneParticle,
    inner_fourMomentumWightmanOneParticle_wightmanVacuum]

namespace OSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanTranslationInvariant (B : OSEuclideanTubeBridge R S η 𝒮) :
    WightmanTranslationInvariant B.toWightmanPositiveData.W :=
  wightmanTranslationInvariant_of_poincare R B.poincare

noncomputable def wightmanTranslateOp (B : OSEuclideanTubeBridge R S η 𝒮)
    (a : Fin 4 → ℝ) :
    B.WightmanHilbertSpace →L[ℂ] B.WightmanHilbertSpace :=
  wightmanTranslate B.toWightmanPositiveData B.wightmanTranslationInvariant a

end OSEuclideanTubeBridge

namespace ForwardConeOSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanTranslationInvariant
    (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    WightmanTranslationInvariant B.toWightmanPositiveData.W :=
  wightmanTranslationInvariant_of_poincare R B.poincare

noncomputable def wightmanTranslateOp
    (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) (a : Fin 4 → ℝ) :
    B.WightmanHilbertSpace →L[ℂ] B.WightmanHilbertSpace :=
  wightmanTranslate B.toWightmanPositiveData B.wightmanTranslationInvariant a

end ForwardConeOSEuclideanTubeBridge

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanTranslationInvariant (P : OSReconstructedWightman R S η 𝒮) :
    WightmanTranslationInvariant P.toWightmanPositiveData.W :=
  wightmanTranslationInvariant_of_poincare R P.poincare

noncomputable def wightmanTranslateOp (P : OSReconstructedWightman R S η 𝒮)
    (a : Fin 4 → ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanTranslate P.toWightmanPositiveData P.wightmanTranslationInvariant a

noncomputable def wightmanSpatialTranslateOp
    (P : OSReconstructedWightman R S η 𝒮) (a : Fin 3 → ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanSpatialTranslate P.toWightmanPositiveData
    P.wightmanTranslationInvariant a

noncomputable def wightmanTimeTranslateOp
    (P : OSReconstructedWightman R S η 𝒮) (t : ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanTimeTranslate P.toWightmanPositiveData
    P.wightmanTranslationInvariant t

theorem osWightmanLinearIsometryEquiv_intertwines_spatialTranslate
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x)
    (a : Fin 3 → ℝ) (x : P.Hilbert) :
    P.osWightmanLinearIsometryEquiv h_schw
      (osSpatialTranslate P.osData P.osAxioms.os1_translation a x) =
    P.wightmanSpatialTranslateOp a
      (P.osWightmanLinearIsometryEquiv h_schw x) :=
  vladimirovOSWightmanLinearIsometryEquiv_intertwines_spatialTranslate
    P.osData P.W P.spectrum h_schw P.osAxioms.os1_translation
    P.wightmanTranslationInvariant a x

theorem osWightmanLinearIsometryEquiv_intertwines_contraction_timeTranslate
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : P.Hilbert) :
    P.osWightmanLinearIsometryEquiv h_schw
      (osContractionSemigroup P.osData P.contraction τ hτ x) =
    P.wightmanTimeTranslateOp τ
      (P.osWightmanLinearIsometryEquiv h_schw x) :=
  vladimirovOSWightmanLinearIsometryEquiv_intertwines_contraction_timeTranslate
    P.osData P.W P.spectrum h_schw P.contraction
    P.wightmanTranslationInvariant τ hτ x

end OSReconstructedWightman

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

theorem wightmanTranslationInvariant
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    WightmanTranslationInvariant P.toWightmanPositiveData.W :=
  wightmanTranslationInvariant_of_poincare R P.poincare

noncomputable def wightmanTranslateOp
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a : Fin 4 → ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanTranslate P.toWightmanPositiveData P.wightmanTranslationInvariant a

noncomputable def wightmanSpatialTranslateOp
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a : Fin 3 → ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanSpatialTranslate P.toWightmanPositiveData
    P.wightmanTranslationInvariant a

noncomputable def wightmanTimeTranslateOp
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (t : ℝ) :
    P.WightmanHilbertSpace →L[ℂ] P.WightmanHilbertSpace :=
  wightmanTimeTranslate P.toWightmanPositiveData
    P.wightmanTranslationInvariant t

@[simp]
theorem wightmanTranslateOp_vacuum
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a : Fin 4 → ℝ) :
    P.wightmanTranslateOp a P.wightmanVacuumVec = P.wightmanVacuumVec :=
  wightmanTranslate_vacuum P.toWightmanPositiveData
    P.wightmanTranslationInvariant a


end ForwardConeOSReconstructedWightman

end

end QFT
