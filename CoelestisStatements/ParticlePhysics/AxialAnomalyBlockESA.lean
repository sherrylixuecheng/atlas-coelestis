import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusESA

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
  sorry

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
  sorry

end Blocks

/-! ## Hilbert tensor products -/

section Tensor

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
  sorry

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
  sorry

end Dirac4

end

end Coelestis.ParticlePhysics
