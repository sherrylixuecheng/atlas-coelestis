import CoelestisStatements.ParticlePhysics.AxialAnomalyTwoPlane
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
  sorry

end Algebra

section InnerProduct

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- The tensor product of symmetric maps is symmetric for the tensor inner product. -/
theorem map_isSymmetric {f : V₁ →ₗ[ℂ] V₁} {g : V₂ →ₗ[ℂ] V₂} (hf : f.IsSymmetric)
    (hg : g.IsSymmetric) : (TensorProduct.map f g).IsSymmetric := by
  sorry

/-- `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is symmetric when `D̸₁`, `γ⁵₁` and `D̸₂` are. -/
theorem dirac4_isSymmetric {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric) :
    (dirac4 D₁ Γ₁ D₂).IsSymmetric := by
  sorry

/-- Energy identity: `‖D̸₄ψ‖² = ‖(D̸₁ ⊗ 1)ψ‖² + ‖(1 ⊗ D̸₂)ψ‖²`. -/
theorem norm_dirac4_sq {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) (ψ : V₁ ⊗[ℂ] V₂) :
    ‖dirac4 D₁ Γ₁ D₂ ψ‖ ^ 2 =
      ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖ ^ 2 +
        ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖ ^ 2 := by
  sorry

/-- **All zero modes are products.** For symmetric `D̸₁`, `γ⁵₁`, `D̸₂` with `γ⁵₁² = 1` and
`γ⁵₁D̸₁ = −D̸₁γ⁵₁`, the kernel of `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on `V₁ ⊗ V₂` is exactly the image of
`ker D̸₁ ⊗ ker D̸₂`. -/
theorem dirac4_ker_eq_productZeroModes {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) :
    LinearMap.ker (dirac4 D₁ Γ₁ D₂) = productZeroModes D₁ D₂ := by
  sorry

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
  sorry

end InnerProduct

end

end Coelestis.ParticlePhysics
