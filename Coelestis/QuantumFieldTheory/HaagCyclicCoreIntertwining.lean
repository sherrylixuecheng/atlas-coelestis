import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

/-!
# Haag equal-time intertwining on invariant cyclic domains (QF-08)

The equal-time fields act as linear endomorphisms of supplied invariant
subspaces of complex Hilbert spaces. The field maps need not be bounded in
the ambient norm. Given a unitary field equivalence, spatial covariance
propagates alignment of the invariant vacua to field words, then linearity
and density extend the symmetry intertwining to the full spaces.
Uniqueness of the target invariant line gives the converse. Two cyclic
coordinate-projection representations with opposite signed swap symmetries
exhibit the failure without vacuum alignment. This concerns the abstract
equal-time step and does not construct a domain for a relativistic field
or assert equivalence under the full Hall–Wightman hypotheses.

Catalogue parent: QF-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The complex span of ordered equal-time field words applied to a core vector. -/
def haagCoreWordSpan {I H : Type*} [AddCommGroup H] [Module ℂ H]
    (D : Submodule ℂ H) (F : I → D →ₗ[ℂ] D) (Ω : D) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun word : List I ↦
    ((word.foldr (fun i x ↦ F i x) Ω : D) : H))

/-- On a cyclic source domain, symmetry intertwining is equivalent to alignment
with the target's unique invariant vacuum line. -/
theorem haag_cyclic_core_spatial_iff_vacuum_line {I S H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D₁ : Submodule ℂ H) (D₂ : Submodule ℂ K)
    (F₁ : I → D₁ →ₗ[ℂ] D₁) (F₂ : I → D₂ →ₗ[ℂ] D₂)
    (U : H ≃ₗᵢ[ℂ] K) (action : S → I → I)
    (V₁ : S → H ≃ₗᵢ[ℂ] H) (V₂ : S → K ≃ₗᵢ[ℂ] K)
    (Ω₁ : D₁) (Ω₂ : K)
    (hUDomain : ∀ x : D₁, U (x : H) ∈ D₂)
    (hDomain₁ : ∀ s (x : D₁), V₁ s (x : H) ∈ D₁)
    (hDomain₂ : ∀ s (x : D₂), V₂ s (x : K) ∈ D₂)
    (hField : ∀ i (x : D₁), U ((F₁ i x : D₁) : H) =
      (F₂ i ⟨U (x : H), hUDomain x⟩ : K))
    (hCov₁ : ∀ s i (x : D₁), V₁ s ((F₁ i x : D₁) : H) =
      (F₁ (action s i) ⟨V₁ s (x : H), hDomain₁ s x⟩ : H))
    (hCov₂ : ∀ s i (x : D₂), V₂ s ((F₂ i x : D₂) : K) =
      (F₂ (action s i) ⟨V₂ s (x : K), hDomain₂ s x⟩ : K))
    (hFixed₁ : ∀ s, V₁ s (Ω₁ : H) = Ω₁)
    (hFixed₂ : ∀ s, V₂ s Ω₂ = Ω₂)
    (hFixedLine₂ : ∀ y : K, (∀ s, V₂ s y = y) → ∃ z : ℂ, y = z • Ω₂)
    (hCyclic : Dense (haagCoreWordSpan D₁ F₁ Ω₁ : Set H)) :
    (∀ s x, U (V₁ s x) = V₂ s (U x)) ↔ ∃ z : ℂ, U (Ω₁ : H) = z • Ω₂ := by
  constructor
  · intro hIntertwines
    apply hFixedLine₂
    intro s
    rw [← hIntertwines, hFixed₁]
  · rintro ⟨z, hz⟩ s x
    have hVacuum : U (V₁ s (Ω₁ : H)) = V₂ s (U (Ω₁ : H)) := by
      rw [hFixed₁, hz, map_smul, hFixed₂]
    have hStep (i : I) (y : D₁)
        (hy : U (V₁ s (y : H)) = V₂ s (U (y : H))) :
        U (V₁ s ((F₁ i y : D₁) : H)) = V₂ s (U ((F₁ i y : D₁) : H)) := by
      have hCore :
          (⟨U (V₁ s (y : H)), hUDomain ⟨V₁ s (y : H), hDomain₁ s y⟩⟩ : D₂) =
            ⟨V₂ s (U (y : H)), hDomain₂ s ⟨U (y : H), hUDomain y⟩⟩ :=
        Subtype.ext hy
      simp only [hCov₁, hField, hCov₂]
      rw [hCore]
    have hWords (word : List I) :
        U (V₁ s (word.foldr (fun i y ↦ F₁ i y) Ω₁ : D₁)) =
          V₂ s (U (word.foldr (fun i y ↦ F₁ i y) Ω₁ : D₁)) := by
      induction word with
      | nil => exact hVacuum
      | cons i rest ih => exact hStep i _ ih
    let agreement : Set H := {y | U (V₁ s y) = V₂ s (U y)}
    have hClosed : IsClosed agreement :=
      isClosed_eq (U.continuous.comp (V₁ s).continuous) ((V₂ s).continuous.comp U.continuous)
    have hSpan : (haagCoreWordSpan D₁ F₁ Ω₁ : Set H) ⊆ agreement := by
      intro y hy
      change y ∈ Submodule.span ℂ (Set.range fun word : List I ↦
        ((word.foldr (fun i v ↦ F₁ i v) Ω₁ : D₁) : H)) at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨word, rfl⟩ := hy
        exact hWords word
      | zero => simp [agreement]
      | add y w _ _ hy hw =>
        change U (V₁ s y) = V₂ s (U y) at hy
        change U (V₁ s w) = V₂ s (U w) at hw
        simp [agreement, map_add, hy, hw]
      | smul a y _ hy =>
        change U (V₁ s y) = V₂ s (U y) at hy
        simp [agreement, map_smul, hy]
    exact closure_minimal hSpan hClosed (hCyclic x)

/-- Both invariant vectors can be cyclic with unique fixed lines while
the identity field equivalence fails to intertwine the spatial actions. -/
theorem haag_cyclicity_without_vacuum_alignment_counterexample :
    let H := WithLp 2 (ℂ × ℂ)
    ∃ (F : Bool → H →ₗ[ℂ] H) (V W : Bool → H ≃ₗᵢ[ℂ] H) (Ω₁ Ω₂ : H),
      (∀ s i x, V s (F i x) = F (if s then !i else i) (V s x)) ∧
      (∀ s i x, W s (F i x) = F (if s then !i else i) (W s x)) ∧
      (∀ s, V s Ω₁ = Ω₁) ∧ (∀ s, W s Ω₂ = Ω₂) ∧
      (∀ x, (∀ s, V s x = x) → ∃ z : ℂ, x = z • Ω₁) ∧
      (∀ x, (∀ s, W s x = x) → ∃ z : ℂ, x = z • Ω₂) ∧
      (Submodule.span ℂ (Set.range fun word : List Bool ↦
        word.foldr (fun i x ↦ F i x) Ω₁) = ⊤) ∧
      (Submodule.span ℂ (Set.range fun word : List Bool ↦
        word.foldr (fun i x ↦ F i x) Ω₂) = ⊤) ∧
      (∃ s x, V s x ≠ W s x) := by
  dsimp only
  let H := WithLp 2 (ℂ × ℂ)
  let coords := WithLp.linearEquiv 2 ℂ (ℂ × ℂ)
  let swap := LinearIsometryEquiv.withLpProdComm 2 ℂ ℂ ℂ
  let F : Bool → H →ₗ[ℂ] H := fun i ↦
    coords.symm.toLinearMap.comp ((if i then
      (0 : ℂ × ℂ →ₗ[ℂ] ℂ).prod (LinearMap.snd ℂ ℂ ℂ)
      else (LinearMap.fst ℂ ℂ ℂ).prod 0).comp coords.toLinearMap)
  let V : Bool → H ≃ₗᵢ[ℂ] H := fun s ↦
    if s then swap else LinearIsometryEquiv.refl ℂ H
  let W : Bool → H ≃ₗᵢ[ℂ] H := fun s ↦
    if s then swap.trans (LinearIsometryEquiv.neg ℂ) else LinearIsometryEquiv.refl ℂ H
  let vec (a b : ℂ) : H := WithLp.toLp 2 (a, b)
  have vec_smul (z a b : ℂ) : z • vec a b = vec (z * a) (z * b) := rfl
  have vec_add (a b c d : ℂ) : vec a b + vec c d = vec (a + c) (b + d) := rfl
  have fieldFalse (a b : ℂ) : F false (vec a b) = vec a 0 := rfl
  have fieldTrue (a b : ℂ) : F true (vec a b) = vec 0 b := rfl
  have wFalse (a b : ℂ) : W false (vec a b) = vec a b := rfl
  have wTrue (a b : ℂ) : W true (vec a b) = vec (-b) (-a) := rfl
  have repr (x : H) : ∃ a b, x = vec a b :=
    ⟨x.fst, x.snd, by cases WithLp.ofLp x; rfl⟩
  have hCyclic (b : ℂ) (hb : b ≠ 0) :
      Submodule.span ℂ (Set.range fun word : List Bool ↦
        word.foldr (fun i x ↦ F i x) (vec 1 b)) = ⊤ := by
    let M := Submodule.span ℂ (Set.range fun word : List Bool ↦
      word.foldr (fun i x ↦ F i x) (vec 1 b))
    have hLeft : vec 1 0 ∈ M := by
      rw [← fieldFalse 1 b]
      exact Submodule.subset_span ⟨[false], rfl⟩
    have hRight : vec 0 b ∈ M := by
      rw [← fieldTrue 1 b]
      exact Submodule.subset_span ⟨[true], rfl⟩
    change M = ⊤
    apply top_unique
    intro x _
    obtain ⟨a, c, rfl⟩ := repr x
    have hx := M.add_mem (M.smul_mem a hLeft) (M.smul_mem (c / b) hRight)
    rw [vec_smul, vec_smul, vec_add, mul_one, mul_zero, mul_zero, add_zero, zero_add,
      div_mul_cancel₀ _ hb] at hx
    exact hx
  refine ⟨F, V, W, vec 1 1, vec 1 (-1), ?_, ?_, ?_, ?_, ?_, ?_,
    hCyclic 1 one_ne_zero, hCyclic (-1) (by norm_num), true, vec 1 0, ?_⟩
  · intro s i x
    obtain ⟨a, b, rfl⟩ := repr x
    cases s <;> cases i <;> rfl
  · intro s i x
    obtain ⟨a, b, rfl⟩ := repr x
    cases s <;> cases i <;>
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true,
        fieldFalse, fieldTrue, wFalse, wTrue, neg_zero]
  · intro s
    cases s <;> rfl
  · intro s
    cases s
    · rfl
    · rw [wTrue, neg_neg]
  · intro x hx
    obtain ⟨a, b, rfl⟩ := repr x
    have h := congrArg WithLp.fst (hx true)
    change b = a at h
    exact ⟨a, by simp only [vec_smul, mul_one, h]⟩
  · intro x hx
    obtain ⟨a, b, rfl⟩ := repr x
    have h := congrArg WithLp.snd (hx true)
    change -a = b at h
    exact ⟨a, by simp only [vec_smul, mul_one, mul_neg, h]⟩
  · intro h
    have hSecond := congrArg WithLp.snd h
    change (1 : ℂ) = -1 at hSecond
    norm_num at hSecond

end Coelestis.QuantumFieldTheory
