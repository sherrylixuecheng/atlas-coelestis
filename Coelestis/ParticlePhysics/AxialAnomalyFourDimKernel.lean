import Coelestis.ParticlePhysics.AxialAnomalyTwoPlane
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# All zero modes of the two-plane Dirac operator are products (PP-10)

Theory: for the four-dimensional Dirac operator on a product of two planes,
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂`, every zero mode is a sum of products of planar zero modes:
`ker D̸₄ = ker D̸₁ ⊗ ker D̸₂`. This is the reverse of the inclusion in `productZeroModes_spec`.

Setting. Complex inner-product spaces `V₁`, `V₂` (no completeness is assumed), with linear maps
`D̸₁`, `γ⁵₁` on `V₁` and `D̸₂` on `V₂`. The algebraic tensor product `V₁ ⊗_ℂ V₂` carries
Mathlib's inner product `⟪a ⊗ b, c ⊗ d⟫ = ⟪a, c⟫⟪b, d⟫`.
Assumptions, all explicit hypotheses:
* `D̸₁`, `D̸₂` and `γ⁵₁` are symmetric;
* `γ⁵₁² = 1`;
* `γ⁵₁D̸₁ = −D̸₁γ⁵₁`.

Proof sketch.
* `D̸₄` is symmetric, so `‖D̸₄ψ‖² = ⟪ψ, D̸₄²ψ⟫`.
* By `dirac4_sq`, that equals `‖(D̸₁ ⊗ 1)ψ‖² + ‖(1 ⊗ D̸₂)ψ‖²`.
* So `D̸₄ψ = 0` forces `(D̸₁ ⊗ 1)ψ = 0` and `(1 ⊗ D̸₂)ψ = 0`.
* Over a field, tensoring is exact, so `ker (D̸₁ ⊗ 1) = ker D̸₁ ⊗ V₂`. Injectivity of
  `ker D̸₁ ⊗ V₂ → V₁ ⊗ V₂` and exactness once more then give `ψ ∈ ker D̸₁ ⊗ ker D̸₂`.
The last step, `mem_productZeroModes_of`, is pure linear algebra.

Not covered: Hilbert-space completions (`L²(T⁴)`), unbounded-operator domains, and the
realization of `V₁ ⊗ V₂` as functions on `T⁴`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open TensorProduct

noncomputable section

section Algebra

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- Linear algebra: a tensor killed by both `D̸₁ ⊗ 1` and `1 ⊗ D̸₂` lies in
`ker D̸₁ ⊗ ker D̸₂`. -/
theorem mem_productZeroModes_of (D₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂)
    (ψ : V₁ ⊗[ℂ] V₂) (hLeft : TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ = 0)
    (hRight : TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ = 0) : ψ ∈ productZeroModes D₁ D₂ := by
  set ι₁ := (LinearMap.ker D₁).subtype
  set ι₂ := (LinearMap.ker D₂).subtype
  have ex₁ := Module.Flat.rTensor_exact V₂ (LinearMap.exact_subtype_ker_map D₁)
  have ex₂ := Module.Flat.lTensor_exact (LinearMap.ker D₁) (LinearMap.exact_subtype_ker_map D₂)
  have hL : D₁.rTensor V₂ ψ = 0 := by
    rw [LinearMap.rTensor]; simpa [Module.End.one_eq_id] using hLeft
  obtain ⟨χ, rfl⟩ := (ex₁ ψ).mp hL
  have hcomm : TensorProduct.map (1 : Module.End ℂ V₁) D₂ ∘ₗ ι₁.rTensor V₂ = ι₁.rTensor V₂ ∘ₗ D₂.lTensor _ := by
    refine TensorProduct.ext' fun u v => ?_
    simp [ι₁]
  have hχ : D₂.lTensor (LinearMap.ker D₁) χ = 0 := by
    have hinj : Function.Injective (ι₁.rTensor V₂) :=
      Module.Flat.rTensor_preserves_injective_linearMap ι₁ Subtype.val_injective
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hRight]
  obtain ⟨η, rfl⟩ := (ex₂ χ).mp hχ
  refine ⟨η, ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

end Algebra

section InnerProduct

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- The tensor product of symmetric maps is symmetric for the tensor inner product. -/
theorem map_isSymmetric {f : V₁ →ₗ[ℂ] V₁} {g : V₂ →ₗ[ℂ] V₂} (hf : f.IsSymmetric)
    (hg : g.IsSymmetric) : (TensorProduct.map f g).IsSymmetric := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul c d =>
      simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul, hf a c, hg b d]

/-- `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is symmetric when `D̸₁`, `γ⁵₁` and `D̸₂` are. -/
theorem dirac4_isSymmetric {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric) :
    (dirac4 D₁ Γ₁ D₂).IsSymmetric :=
  (map_isSymmetric hD₁ LinearMap.IsSymmetric.id).add (map_isSymmetric hΓ₁ hD₂)

/-- Energy identity: `‖D̸₄ψ‖² = ‖(D̸₁ ⊗ 1)ψ‖² + ‖(1 ⊗ D̸₂)ψ‖²`. -/
theorem norm_dirac4_sq {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) (ψ : V₁ ⊗[ℂ] V₂) :
    ‖dirac4 D₁ Γ₁ D₂ ψ‖ ^ 2 =
      ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖ ^ 2 +
        ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖ ^ 2 := by
  have hA : (TensorProduct.map D₁ (1 : Module.End ℂ V₂)).IsSymmetric :=
    map_isSymmetric hD₁ LinearMap.IsSymmetric.id
  have hB : (TensorProduct.map (1 : Module.End ℂ V₁) D₂).IsSymmetric :=
    map_isSymmetric LinearMap.IsSymmetric.id hD₂
  have hsq := dirac4_sq D₁ Γ₁ D₂ hSq hAnti
  have hA2 : TensorProduct.map (D₁ * D₁) (1 : Module.End ℂ V₂) =
      TensorProduct.map D₁ (1 : Module.End ℂ V₂) * TensorProduct.map D₁ 1 := by
    rw [← TensorProduct.map_mul, mul_one]
  have hB2 : TensorProduct.map (1 : Module.End ℂ V₁) (D₂ * D₂) =
      TensorProduct.map (1 : Module.End ℂ V₁) D₂ * TensorProduct.map 1 D₂ := by
    rw [← TensorProduct.map_mul, mul_one]
  have key : inner ℂ (dirac4 D₁ Γ₁ D₂ ψ) (dirac4 D₁ Γ₁ D₂ ψ) =
      inner ℂ (TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ) (TensorProduct.map D₁ 1 ψ) +
        inner ℂ (TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ) (TensorProduct.map 1 D₂ ψ) := by
    rw [dirac4_isSymmetric hD₁ hΓ₁ hD₂, ← mul_apply_eq_comp, hsq, LinearMap.add_apply,
      inner_add_right, hA2, hB2, mul_apply_eq_comp, mul_apply_eq_comp, ← hA, ← hB]
  have e : ∀ x : V₁ ⊗[ℂ] V₂, inner ℂ x x = ((‖x‖ : ℝ) : ℂ) ^ 2 := fun x =>
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  rw [e, e, e] at key
  exact_mod_cast key

/-- **All zero modes are products.** For symmetric `D̸₁`, `γ⁵₁`, `D̸₂` with `γ⁵₁² = 1` and
`γ⁵₁D̸₁ = −D̸₁γ⁵₁`, the kernel of `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on `V₁ ⊗ V₂` is exactly the image of
`ker D̸₁ ⊗ ker D̸₂`. -/
theorem dirac4_ker_eq_productZeroModes {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) :
    LinearMap.ker (dirac4 D₁ Γ₁ D₂) = productZeroModes D₁ D₂ := by
  refine le_antisymm (fun ψ hψ => ?_) ?_
  · have hE := norm_dirac4_sq (D₂ := D₂) hD₁ hΓ₁ hD₂ hSq hAnti ψ
    rw [LinearMap.mem_ker.mp hψ, norm_zero] at hE
    have h1 : ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖ = 0 := by
      nlinarith [sq_nonneg ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖,
        sq_nonneg ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖,
        norm_nonneg (TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ)]
    have h2 : ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖ = 0 := by
      nlinarith [sq_nonneg ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖,
        sq_nonneg ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖,
        norm_nonneg (TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ)]
    exact mem_productZeroModes_of D₁ D₂ ψ (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  · intro ψ hψ
    have hfin : ∀ w ∈ productZeroModes D₁ D₂, dirac4 D₁ Γ₁ D₂ w = 0 := by
      rintro w ⟨z, rfl⟩
      have h : dirac4 D₁ Γ₁ D₂ ∘ₗ TensorProduct.map (LinearMap.ker D₁).subtype
          (LinearMap.ker D₂).subtype = 0 := by
        refine TensorProduct.ext' fun u v => ?_
        have hu := LinearMap.mem_ker.mp u.2
        have hv := LinearMap.mem_ker.mp v.2
        simp [dirac4, hu, hv]
      exact LinearMap.congr_fun h z
    exact LinearMap.mem_ker.mpr (hfin ψ hψ)

/-- Zero modes of `D̸₄` in finite form: if the planar kernels are finite-dimensional and of
chirality `+`, then `ker D̸₄` has dimension `dim ker D̸₁ · dim ker D̸₂` and every zero mode has
chirality `γ⁵₁ ⊗ γ⁵₂ = +1`. -/
theorem dirac4_ker_spec {D₁ Γ₁ : Module.End ℂ V₁} {D₂ Γ₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁))
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)]
    (hChi₁ : ∀ u ∈ LinearMap.ker D₁, Γ₁ u = u) (hChi₂ : ∀ v ∈ LinearMap.ker D₂, Γ₂ v = v) :
    Module.finrank ℂ (LinearMap.ker (dirac4 D₁ Γ₁ D₂)) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) ∧
      ∀ w ∈ LinearMap.ker (dirac4 D₁ Γ₁ D₂), chirality4 Γ₁ Γ₂ w = w := by
  rw [dirac4_ker_eq_productZeroModes hD₁ hΓ₁ hD₂ hSq hAnti]
  obtain ⟨-, hdim, hchi⟩ := productZeroModes_spec D₁ Γ₁ D₂ Γ₂ hChi₁ hChi₂
  exact ⟨hdim, hchi⟩

end InnerProduct

end

end Coelestis.ParticlePhysics
