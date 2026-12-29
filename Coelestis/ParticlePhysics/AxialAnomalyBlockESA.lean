import Coelestis.ParticlePhysics.AxialAnomalyTorusESA

/-!
# Essential self-adjointness from finite blocks, and the four-dimensional Dirac operator (PP-10)

Theory: a symmetric operator `D` on a pre-Hilbert space `E` that preserves the finite-dimensional
spans of the blocks of an orthonormal family `w`, whose image is total in a Hilbert space `H ⊇ E`,
has a Hilbert basis of eigenvectors in `H`. By `eigenbasis_esa_zero_modes` it is then essentially
self-adjoint on `H`, and the kernel of its self-adjoint closure is `ker D` when that kernel is
finite-dimensional. Applied to the four-dimensional Dirac operator
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on the algebraic tensor product of two planar spinor spaces, with the
product family `w₁ i ⊗ w₂ k` (total in the Hilbert tensor product), this gives essential
self-adjointness of `D̸₄` and identifies its `L²` zero modes with the products of planar zero modes,
of dimension `dim ker D̸₁ · dim ker D̸₂`.

Setting.
* `E`, `E₁`, `E₂` are complex inner-product spaces, not necessarily complete; `j : E → H` is a
  linear isometry into a Hilbert space; for tensor products `H` is the completion of `E₁ ⊗ E₂`.
* `w : ι → E` is orthonormal and `j ∘ w` is total in `H`; `β : ι → A` partitions `ι` into finite
  blocks, and `D (w i)` lies in the span of the block of `i`.
* For `D̸₄`: `D̸₁`, `γ⁵₁`, `D̸₂` are symmetric, `γ⁵₁² = 1`, `γ⁵₁` anticommutes with `D̸₁`, and
  `γ⁵₁` maps each `w₁ i` to a multiple of itself.
Assumptions, all explicit hypotheses: orthonormality, totality, finite blocks, block invariance,
and finite-dimensionality of the planar kernels.

Proof sketch.
* Each block span `W a` is finite-dimensional and `D`-invariant; the restriction of `D` is
  symmetric, so it has an orthonormal eigenbasis. Blocks for different labels are orthogonal, so
  the union of these eigenbases is orthonormal; it spans every `w i`, hence is total.
* Products of orthonormal families are orthonormal. The span of `w₁` is dense in `E₁` (the
  completion map is an isometric embedding), likewise for `w₂`; `(a, b) ↦ a ⊗ b` is continuous in
  each variable with `‖a ⊗ b‖ = ‖a‖‖b‖`, and `E₁ ⊗ E₂` is spanned by pure tensors and dense in its
  completion, so the product family is total.
* `D̸₄ (w₁ i ⊗ w₂ k) = D̸₁ w₁ i ⊗ w₂ k + γ⁵₁ w₁ i ⊗ D̸₂ w₂ k` lies in the span of the product block
  `β₁ ⁻¹' {β₁ i} × β₂ ⁻¹' {β₂ k}`. The kernel of `D̸₄` is `ker D̸₁ ⊗ ker D̸₂`
  (`dirac4_ker_eq_productZeroModes`), which has the product dimension (`productZeroModes_spec`).

Not covered: the block decomposition of the magnetic-torus Dirac operator itself (Landau-level
blocks of the smooth torus spinors and their totality in `L²`), which is supplied here as the
hypotheses `hw`, `htot`, `hfin`, `hblock`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open LinearPMap

noncomputable section

/-! ## Eigenbases from finite blocks -/

section Blocks

variable {ι A : Type} {E H : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric operator that preserves finite blocks of an orthonormal family whose image is
total in `H` has a Hilbert basis of eigenvectors. -/
theorem exists_eigenbasis_of_blocks
    (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H) (w : ι → E) (hw : Orthonormal ℂ w)
    (htot : (Submodule.span ℂ (Set.range (j ∘ w))).topologicalClosure = ⊤)
    (β : ι → A) (hfin : ∀ a, (β ⁻¹' {a}).Finite)
    (hblock : ∀ i, D (w i) ∈ Submodule.span ℂ (w '' (β ⁻¹' {β i}))) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (u : κ → E) (lam : κ → ℝ),
      (∀ k, j (u k) = b k) ∧ ∀ k, D (u k) = (lam k : ℂ) • u k := by
  classical
  let W : A → Submodule ℂ E := fun a => Submodule.span ℂ (w '' (β ⁻¹' {a}))
  have hW : ∀ a, FiniteDimensional ℂ (W a) := fun a =>
    FiniteDimensional.span_of_finite ℂ ((hfin a).image w)
  have hinv : ∀ a, ∀ x ∈ W a, D x ∈ W a := by
    intro a
    have hle : W a ≤ (W a).comap D := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      have hi' : β i = a := hi
      subst hi'
      exact hblock i
    exact fun x hx => hle hx
  let Dr : ∀ a, Module.End ℂ (W a) := fun a => D.restrict (hinv a)
  have hDr : ∀ a, (Dr a).IsSymmetric := fun a => hD.restrict_invariant (hinv a)
  let eb : ∀ a, OrthonormalBasis (Fin (Module.finrank ℂ (W a))) ℂ (W a) := fun a =>
    (hDr a).eigenvectorBasis rfl
  let u : (Σ a : A, Fin (Module.finrank ℂ (W a))) → E := fun k => (eb k.1 k.2 : E)
  let lam : (Σ a : A, Fin (Module.finrank ℂ (W a))) → ℝ := fun k =>
    (hDr k.1).eigenvalues rfl k.2
  -- orthogonality of distinct blocks
  have horth : OrthogonalFamily ℂ (fun a => W a) (fun a => (W a).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]
    intro a a' haa'
    refine Submodule.isOrtho_span.mpr ?_
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
    have hi : β i = a := hi
    have hi' : β i' = a' := hi'
    have hne : i ≠ i' := by
      rintro rfl
      exact haa' (hi.symm.trans hi')
    exact hw.2 hne
  have hu_on : Orthonormal ℂ u :=
    horth.orthonormal_sigma_orthonormal (fun a => (eb a).orthonormal)
  have hju_on : Orthonormal ℂ (j ∘ u) := hu_on.comp_linearIsometry j
  -- every `w i` lies in the span of the eigenvectors
  have hwspan : ∀ i, w i ∈ Submodule.span ℂ (Set.range u) := by
    intro i
    let x : W (β i) := ⟨w i, Submodule.subset_span ⟨i, rfl, rfl⟩⟩
    have hx : (x : E) = w i := rfl
    rw [← hx, ← (eb (β i)).sum_repr x, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨β i, k⟩, rfl⟩)
  have hspan : Submodule.span ℂ (Set.range (j ∘ w)) ≤
      Submodule.span ℂ (Set.range (j ∘ u)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h := Submodule.apply_mem_span_image_of_mem_span j.toLinearMap (hwspan i)
    rw [← Set.range_comp] at h
    exact h
  have htop : ⊤ ≤ (Submodule.span ℂ (Set.range (j ∘ u))).topologicalClosure := by
    rw [← htot]
    exact Submodule.topologicalClosure_mono hspan
  refine ⟨_, HilbertBasis.mk hju_on htop, u, lam, fun k => ?_, fun k => ?_⟩
  · rw [HilbertBasis.coe_mk]
    rfl
  · have h := congrArg Subtype.val ((hDr k.1).apply_eigenvectorBasis rfl k.2)
    exact h

theorem blocks_esa_zero_modes
    (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H) (w : ι → E) (hw : Orthonormal ℂ w)
    (htot : (Submodule.span ℂ (Set.range (j ∘ w))).topologicalClosure = ⊤)
    (β : ι → A) (hfin : ∀ a, (β ⁻¹' {a}).Finite)
    (hblock : ∀ i, D (w i) ∈ Submodule.span ℂ (w '' (β ⁻¹' {β i})))
    [FiniteDimensional ℂ (LinearMap.ker D)] :
    (transportOp D j).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp D j).closure.toFun).map
          (transportOp D j).closure.domain.subtype = (LinearMap.ker D).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker D).map j.toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D) := by
  obtain ⟨κ, b, u, lam, hu, heig⟩ := exists_eigenbasis_of_blocks D hD j w hw htot β hfin hblock
  exact eigenbasis_esa_zero_modes D hD j b u hu lam heig

end Blocks

/-! ## Hilbert tensor products -/

section Tensor

/-- Bilinear span closure: if `x ⊗ y ∈ T` for generators, then for all elements of the spans. -/
lemma axial_tmul_mem_of_mem_span {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] {s : Set E₁} {t : Set E₂}
    {T : Submodule ℂ (TensorProduct ℂ E₁ E₂)} (h : ∀ x ∈ s, ∀ y ∈ t, x ⊗ₜ[ℂ] y ∈ T)
    {a : E₁} {b : E₂} (ha : a ∈ Submodule.span ℂ s) (hb : b ∈ Submodule.span ℂ t) :
    a ⊗ₜ[ℂ] b ∈ T := by
  have h1 : ∀ x ∈ s, Submodule.span ℂ t ≤ T.comap (TensorProduct.mk ℂ E₁ E₂ x) :=
    fun x hx => Submodule.span_le.mpr fun y hy => h x hx y hy
  have h2 : Submodule.span ℂ s ≤ T.comap ((TensorProduct.mk ℂ E₁ E₂).flip b) :=
    Submodule.span_le.mpr fun x hx => h1 x hx hb
  exact h2 ha

/-- A family total in the completion spans a dense subspace of `E`. -/
private lemma mem_closure_span_of_total {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (w : ι → E)
    (htot : (Submodule.span ℂ (Set.range fun i =>
      (w i : UniformSpace.Completion E))).topologicalClosure = ⊤) (x : E) :
    x ∈ closure (Submodule.span ℂ (Set.range w) : Set E) := by
  have hind : Topology.IsInducing ((↑) : E → UniformSpace.Completion E) :=
    (UniformSpace.Completion.isUniformInducing_coe E).isInducing
  rw [hind.closure_eq_preimage_closure_image]
  have himg : ((↑) : E → UniformSpace.Completion E) '' (Submodule.span ℂ (Set.range w) : Set E) =
      (Submodule.span ℂ (Set.range fun i => (w i : UniformSpace.Completion E)) : Set _) := by
    have h := Submodule.map_span
      (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toLinearMap (Set.range w)
    rw [← Set.range_comp] at h
    exact congrArg (fun p : Submodule ℂ (UniformSpace.Completion E) => SetLike.coe p) h
  rw [Set.mem_preimage, himg, ← Submodule.topologicalClosure_coe, htot]
  trivial

/-- Products of orthonormal families that are total in the completions are orthonormal and
total in the completion of the algebraic tensor product (the Hilbert tensor product). -/
theorem tensor_orthonormal_total {ι₁ ι₂ : Type} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (w₁ : ι₁ → E₁) (w₂ : ι₂ → E₂) (hw₁ : Orthonormal ℂ w₁) (hw₂ : Orthonormal ℂ w₂)
    (htot₁ : (Submodule.span ℂ (Set.range fun i =>
      (w₁ i : UniformSpace.Completion E₁))).topologicalClosure = ⊤)
    (htot₂ : (Submodule.span ℂ (Set.range fun i =>
      (w₂ i : UniformSpace.Completion E₂))).topologicalClosure = ⊤) :
    Orthonormal ℂ (fun p : ι₁ × ι₂ => w₁ p.1 ⊗ₜ[ℂ] w₂ p.2) ∧
      (Submodule.span ℂ (Set.range fun p : ι₁ × ι₂ =>
        ((w₁ p.1 ⊗ₜ[ℂ] w₂ p.2 : TensorProduct ℂ E₁ E₂) :
          UniformSpace.Completion (TensorProduct ℂ E₁ E₂)))).topologicalClosure = ⊤ := by
  refine ⟨hw₁.tmul hw₂, ?_⟩
  set C := UniformSpace.Completion (TensorProduct ℂ E₁ E₂)
  set S : Submodule ℂ C := (Submodule.span ℂ (Set.range fun p : ι₁ × ι₂ =>
    ((w₁ p.1 ⊗ₜ[ℂ] w₂ p.2 : TensorProduct ℂ E₁ E₂) : C))).topologicalClosure with hS
  have hSc : IsClosed (S : Set C) := Submodule.isClosed_topologicalClosure _
  let J : TensorProduct ℂ E₁ E₂ →ₗ[ℂ] C :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)).toLinearMap
  have hJ : ∀ t, J t = (t : C) := fun _ => rfl
  let T : Submodule ℂ (TensorProduct ℂ E₁ E₂) := S.comap J
  -- step 1: tensors of span elements
  have hgen : ∀ x ∈ Set.range w₁, ∀ y ∈ Set.range w₂, x ⊗ₜ[ℂ] y ∈ T := by
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    show J (w₁ i ⊗ₜ[ℂ] w₂ k) ∈ S
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, k), rfl⟩)
  -- continuity of partial tensoring
  have hcont₁ : ∀ b : E₂, Continuous fun a : E₁ => J (a ⊗ₜ[ℂ] b) := by
    intro b
    let L : E₁ →ₗ[ℂ] C := J ∘ₗ (TensorProduct.mk ℂ E₁ E₂).flip b
    have h := AddMonoidHomClass.continuous_of_bound L ‖b‖ fun a => by
      show ‖J (a ⊗ₜ[ℂ] b)‖ ≤ ‖b‖ * ‖a‖
      rw [hJ, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul, mul_comm]
    exact h
  have hcont₂ : ∀ a : E₁, Continuous fun b : E₂ => J (a ⊗ₜ[ℂ] b) := by
    intro a
    let L : E₂ →ₗ[ℂ] C := J ∘ₗ TensorProduct.mk ℂ E₁ E₂ a
    have h := AddMonoidHomClass.continuous_of_bound L ‖a‖ fun b => by
      show ‖J (a ⊗ₜ[ℂ] b)‖ ≤ ‖a‖ * ‖b‖
      rw [hJ, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
    exact h
  -- step 2: first factor arbitrary
  have hstep2 : ∀ (a : E₁) (b : E₂), b ∈ Submodule.span ℂ (Set.range w₂) → J (a ⊗ₜ[ℂ] b) ∈ S := by
    intro a b hb
    have ha := mem_closure_span_of_total w₁ htot₁ a
    have hmaps : Set.MapsTo (fun a : E₁ => J (a ⊗ₜ[ℂ] b))
        (Submodule.span ℂ (Set.range w₁) : Set E₁) (S : Set C) :=
      fun x hx => axial_tmul_mem_of_mem_span hgen hx hb
    have h := map_mem_closure (hcont₁ b) ha hmaps
    rwa [hSc.closure_eq] at h
  -- step 3: both arbitrary
  have hstep3 : ∀ (a : E₁) (b : E₂), J (a ⊗ₜ[ℂ] b) ∈ S := by
    intro a b
    have hb := mem_closure_span_of_total w₂ htot₂ b
    have hmaps : Set.MapsTo (fun b : E₂ => J (a ⊗ₜ[ℂ] b))
        (Submodule.span ℂ (Set.range w₂) : Set E₂) (S : Set C) :=
      fun y hy => hstep2 a y hy
    have h := map_mem_closure (hcont₂ a) hb hmaps
    rwa [hSc.closure_eq] at h
  have hall : ∀ t : TensorProduct ℂ E₁ E₂, t ∈ T := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact hstep3 a b
    | add x y hx hy => exact T.add_mem hx hy
  rw [eq_top_iff]
  intro z _
  refine UniformSpace.Completion.induction_on z hSc fun t => ?_
  exact hall t

end Tensor

/-! ## The four-dimensional Dirac operator -/

section Dirac4

set_option synthInstance.maxHeartbeats 400000

/-- Four-dimensional Dirac operator on the Hilbert tensor product: essential self-adjointness
and its zero modes, from block structure of the planar operators. -/
theorem dirac4_esa_zero_modes {ι₁ ι₂ A₁ A₂ : Type} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {D₁ Γ₁ : Module.End ℂ E₁} {D₂ : Module.End ℂ E₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁))
    (w₁ : ι₁ → E₁) (w₂ : ι₂ → E₂) (hw₁ : Orthonormal ℂ w₁) (hw₂ : Orthonormal ℂ w₂)
    (htot₁ : (Submodule.span ℂ (Set.range fun i =>
      (w₁ i : UniformSpace.Completion E₁))).topologicalClosure = ⊤)
    (htot₂ : (Submodule.span ℂ (Set.range fun i =>
      (w₂ i : UniformSpace.Completion E₂))).topologicalClosure = ⊤)
    (β₁ : ι₁ → A₁) (β₂ : ι₂ → A₂) (hfin₁ : ∀ a, (β₁ ⁻¹' {a}).Finite)
    (hfin₂ : ∀ a, (β₂ ⁻¹' {a}).Finite)
    (hblock₁ : ∀ i, D₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})))
    (hblock₂ : ∀ i, D₂ (w₂ i) ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ i})))
    (hΓw : ∀ i, Γ₁ (w₁ i) ∈ Submodule.span ℂ {w₁ i})
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)] :
    (transportOp (dirac4 D₁ Γ₁ D₂) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 D₁ Γ₁ D₂)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (dirac4 D₁ Γ₁ D₂) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (productZeroModes D₁ D₂).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes D₁ D₂).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)).toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) := by
  classical
  obtain ⟨hon, htot⟩ := tensor_orthonormal_total w₁ w₂ hw₁ hw₂ htot₁ htot₂
  have hker := dirac4_ker_eq_productZeroModes (D₂ := D₂) hD₁ hΓ₁ hD₂ hSq hAnti
  have hfinK : FiniteDimensional ℂ (LinearMap.ker (dirac4 D₁ Γ₁ D₂)) := by
    rw [hker, productZeroModes]
    infer_instance
  let w : ι₁ × ι₂ → TensorProduct ℂ E₁ E₂ := fun p => w₁ p.1 ⊗ₜ[ℂ] w₂ p.2
  let β : ι₁ × ι₂ → A₁ × A₂ := fun p => (β₁ p.1, β₂ p.2)
  have hfin : ∀ a, (β ⁻¹' {a}).Finite := by
    rintro ⟨a₁, a₂⟩
    have h : β ⁻¹' {(a₁, a₂)} = (β₁ ⁻¹' {a₁}) ×ˢ (β₂ ⁻¹' {a₂}) := by
      ext p
      simp [β, Prod.ext_iff]
    rw [h]
    exact (hfin₁ a₁).prod (hfin₂ a₂)
  have hblock : ∀ p, dirac4 D₁ Γ₁ D₂ (w p) ∈ Submodule.span ℂ (w '' (β ⁻¹' {β p})) := by
    rintro ⟨i, k⟩
    have hgen : ∀ x ∈ w₁ '' (β₁ ⁻¹' {β₁ i}), ∀ y ∈ w₂ '' (β₂ ⁻¹' {β₂ k}),
        x ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (w '' (β ⁻¹' {β (i, k)})) := by
      rintro _ ⟨i', hi', rfl⟩ _ ⟨k', hk', rfl⟩
      refine Submodule.subset_span ⟨(i', k'), ?_, rfl⟩
      have hi' : β₁ i' = β₁ i := hi'
      have hk' : β₂ k' = β₂ k := hk'
      show (β₁ i', β₂ k') = (β₁ i, β₂ k)
      rw [hi', hk']
    have hwi : w₁ i ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})) :=
      Submodule.subset_span ⟨i, rfl, rfl⟩
    have hwk : w₂ k ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ k})) :=
      Submodule.subset_span ⟨k, rfl, rfl⟩
    have hΓi : Γ₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})) := by
      refine Submodule.span_mono ?_ (hΓw i)
      rintro _ rfl
      exact ⟨i, rfl, rfl⟩
    have he : dirac4 D₁ Γ₁ D₂ (w (i, k)) =
        D₁ (w₁ i) ⊗ₜ[ℂ] w₂ k + Γ₁ (w₁ i) ⊗ₜ[ℂ] D₂ (w₂ k) := by
      simp [dirac4, w]
    rw [he]
    exact Submodule.add_mem _ (axial_tmul_mem_of_mem_span hgen (hblock₁ i) hwk)
      (axial_tmul_mem_of_mem_span hgen hΓi (hblock₂ k))
  have htot' : (Submodule.span ℂ (Set.range
      ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)) ∘ w))).topologicalClosure
        = ⊤ := htot
  obtain ⟨h1, h2, h3⟩ := blocks_esa_zero_modes (dirac4 D₁ Γ₁ D₂)
    (dirac4_isSymmetric hD₁ hΓ₁ hD₂) UniformSpace.Completion.toComplₗᵢ w hon htot' β hfin hblock
  rw [hker] at h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  exact (productZeroModes_spec D₁ 1 D₂ 1 (fun _ _ => rfl) (fun _ _ => rfl)).2.1

end Dirac4

end

end Coelestis.ParticlePhysics
