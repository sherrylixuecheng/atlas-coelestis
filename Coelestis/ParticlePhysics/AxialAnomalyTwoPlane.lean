import Coelestis.ParticlePhysics.AxialAnomalyTorusDirac
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Four-dimensional constant-field index from two magnetic planes (PP-10)

Theory: the Euclidean four-dimensional axial anomaly for a constant field with components
`F₀₁ = b`, `F₂₃ = c` on `T⁴ = T² × T²`, reduced to two planar problems. The integrated anomaly
`(e²/32π²)∫ε^{μνρσ}F_{μν}F_{ρσ} = (e²/32π²)(8bc)V` equals `N₁N₂`, the product of the flux quanta.

Setting. Abstractly, complex vector spaces `V₁`, `V₂` with endomorphisms `D̸₁`, `γ⁵₁` on `V₁`
(`γ⁵₁² = 1`, `γ⁵₁D̸₁ = −D̸₁γ⁵₁`) and `D̸₂`, `γ⁵₂` on `V₂`. On the algebraic tensor product
`V₁ ⊗_ℂ V₂`, `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` (Euclidean gammas `γ_μ ⊗ 1`, `μ = 0, 1`, and `γ⁵₁ ⊗ γ_ν`,
`ν = 2, 3`, the standard Kronecker-product construction) and `γ⁵₄ = γ⁵₁ ⊗ γ⁵₂`. Concretely,
`Vᵢ` is the space of smooth two-component spinors on the `i`-th magnetic torus
(`TorusSpinor`, from `AxialAnomalyTorusDirac`), and `u ⊗ v` stands for the product spinor
`u(x₀, x₁) v(x₂, x₃)`; the tensor statement is over this algebraic tensor product, not over
`L²(T⁴)` or functions on `ℝ⁴`.

Results.
* `D̸₄² = D̸₁² ⊗ 1 + 1 ⊗ D̸₂²` and `γ⁵₄D̸₄ = −D̸₄γ⁵₄`.
* Products of planar zero modes are zero modes of `D̸₄`; they span a subspace of dimension
  `dim ker D̸₁ · dim ker D̸₂` (flatness of vector spaces makes `ker D̸₁ ⊗ ker D̸₂ → V₁ ⊗ V₂`
  injective), and if both planar kernels have chirality `+`, so does every product.
* On two magnetic tori with flux quanta `N₁`, `N₂`: an `N₁N₂`-dimensional space of zero modes,
  all of chirality `+`, and `N₁N₂ = (1/32π²)(8K₁K₂)L₀L₁L₂L₃` with `Kᵢ = e·(field)`.

Not covered: that every zero mode of `D̸₄` is a sum of products (the reverse inclusion
`ker D̸₄ ⊆ ker D̸₁ ⊗ ker D̸₂` needs positivity of `D̸₁²`, `D̸₂²` on a Hilbert tensor product, i.e.
the `L²` theory); the identification of the algebraic tensor product with functions on `T⁴`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open TensorProduct

noncomputable section

section TwoPlane

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- Four-dimensional Dirac operator on a product of two planes:
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on `V₁ ⊗ V₂` (Euclidean gammas `γ_μ ⊗ 1` for the first plane and
`γ⁵₁ ⊗ γ_ν` for the second). -/
def dirac4 (D₁ Γ₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂) : Module.End ℂ (V₁ ⊗[ℂ] V₂) :=
  TensorProduct.map D₁ 1 + TensorProduct.map Γ₁ D₂

/-- `γ⁵₄ = γ⁵₁ ⊗ γ⁵₂`. -/
def chirality4 (Γ₁ : Module.End ℂ V₁) (Γ₂ : Module.End ℂ V₂) : Module.End ℂ (V₁ ⊗[ℂ] V₂) :=
  TensorProduct.map Γ₁ Γ₂

/-- `D̸₄² = D̸₁² ⊗ 1 + 1 ⊗ D̸₂²` when `γ⁵₁² = 1` and `γ⁵₁` anticommutes with `D̸₁`. -/
theorem dirac4_sq (D₁ Γ₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) :
    dirac4 D₁ Γ₁ D₂ * dirac4 D₁ Γ₁ D₂ =
      TensorProduct.map (D₁ * D₁) 1 + TensorProduct.map 1 (D₂ * D₂) := by
  have hneg : TensorProduct.map (-(D₁ * Γ₁)) D₂ = -TensorProduct.map (D₁ * Γ₁) D₂ := by
    rw [← neg_one_smul ℂ (D₁ * Γ₁), TensorProduct.map_smul_left]
    exact TensorProduct.ext' fun u v => by simp
  simp only [dirac4, add_mul, mul_add, ← TensorProduct.map_mul, mul_one, one_mul, hSq, hAnti,
    hneg]
  abel

/-- `γ⁵₄` anticommutes with `D̸₄`. -/
theorem chirality4_anticomm (D₁ Γ₁ : Module.End ℂ V₁) (D₂ Γ₂ : Module.End ℂ V₂)
    (hAnti₁ : Γ₁ * D₁ = -(D₁ * Γ₁)) (hAnti₂ : Γ₂ * D₂ = -(D₂ * Γ₂)) :
    chirality4 Γ₁ Γ₂ * dirac4 D₁ Γ₁ D₂ = -(dirac4 D₁ Γ₁ D₂ * chirality4 Γ₁ Γ₂) := by
  have hneg : ∀ (f : Module.End ℂ V₁) (g : Module.End ℂ V₂),
      TensorProduct.map (-f) g = -TensorProduct.map f g := by
    intro f g
    rw [← neg_one_smul ℂ f, TensorProduct.map_smul_left]
    exact TensorProduct.ext' fun u v => by simp
  have hneg' : ∀ (f : Module.End ℂ V₁) (g : Module.End ℂ V₂),
      TensorProduct.map f (-g) = -TensorProduct.map f g := by
    intro f g
    rw [← neg_one_smul ℂ g, TensorProduct.map_smul_right]
    exact TensorProduct.ext' fun u v => by simp
  simp only [chirality4, dirac4, add_mul, mul_add, ← TensorProduct.map_mul, mul_one, one_mul,
    hAnti₁, hAnti₂, hneg, hneg', neg_add]

/-- Product zero modes: the image of `ker D̸₁ ⊗ ker D̸₂` in `V₁ ⊗ V₂`. -/
def productZeroModes (D₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂) :
    Submodule ℂ (V₁ ⊗[ℂ] V₂) :=
  LinearMap.range (TensorProduct.map (LinearMap.ker D₁).subtype (LinearMap.ker D₂).subtype)

/-- Products of zero modes are zero modes of `D̸₄`; they form a space of dimension
`dim ker D̸₁ · dim ker D̸₂`; and if both planar zero-mode spaces have chirality `+`, so do their
products. -/
theorem productZeroModes_spec (D₁ Γ₁ : Module.End ℂ V₁) (D₂ Γ₂ : Module.End ℂ V₂)
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)]
    (hChi₁ : ∀ u ∈ LinearMap.ker D₁, Γ₁ u = u) (hChi₂ : ∀ v ∈ LinearMap.ker D₂, Γ₂ v = v) :
    productZeroModes D₁ D₂ ≤ LinearMap.ker (dirac4 D₁ Γ₁ D₂) ∧
      Module.finrank ℂ (productZeroModes D₁ D₂) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) ∧
      ∀ w ∈ productZeroModes D₁ D₂, chirality4 Γ₁ Γ₂ w = w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [productZeroModes, LinearMap.range_le_ker_iff]
    refine TensorProduct.ext' fun u v => ?_
    have hu := LinearMap.mem_ker.mp u.2
    have hv := LinearMap.mem_ker.mp v.2
    simp [dirac4, hu, hv]
  · rw [productZeroModes, LinearMap.finrank_range_of_inj
      (TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective),
      Module.finrank_tensorProduct]
  · rintro w ⟨z, rfl⟩
    have h : chirality4 Γ₁ Γ₂ ∘ₗ
        TensorProduct.map (LinearMap.ker D₁).subtype (LinearMap.ker D₂).subtype =
        TensorProduct.map (LinearMap.ker D₁).subtype (LinearMap.ker D₂).subtype := by
      refine TensorProduct.ext' fun u v => ?_
      simp [chirality4, hChi₁ u u.2, hChi₂ v v.2]
    exact LinearMap.congr_fun h z

end TwoPlane


/-! ## Two magnetic tori -/

section Concrete

set_option synthInstance.maxHeartbeats 400000

/-- **Four-dimensional constant-field index on `T² × T²`.** Fields `F₀₁ = b`, `F₂₃ = c`
(`K₁ = eb`, `K₂ = ec`) with flux quanta `N₁`, `N₂`. On the algebraic tensor product of the two
smooth magnetic-torus spinor spaces, `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` satisfies
`D̸₄² = D̸₁² ⊗ 1 + 1 ⊗ D̸₂²` (its anticommutation with `γ⁵₄ = γ⁵₁ ⊗ γ⁵₂` is
`chirality4_anticomm` with `smoothChirality_anticomm`); the products of planar
zero modes are zero modes of `D̸₄`, form a space of dimension `N₁N₂`, all of chirality `+`;
and `N₁N₂ = (1/32π²)(8K₁K₂)L₀L₁L₂L₃`, the integral of `(e²/32π²)ε^{μνρσ}F_{μν}F_{ρσ}`. -/
theorem torus_four_dim_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hL₁ : 0 < L₁) (hL₃ : 0 < L₃) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    dirac4 (smoothDirac K₁ L₀ L₁) (smoothChirality K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃) *
        dirac4 (smoothDirac K₁ L₀ L₁) (smoothChirality K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃) =
      TensorProduct.map (smoothDirac K₁ L₀ L₁ * smoothDirac K₁ L₀ L₁) 1 +
        TensorProduct.map 1 (smoothDirac K₂ L₂ L₃ * smoothDirac K₂ L₂ L₃) ∧
    productZeroModes (smoothDirac K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃) ≤
      LinearMap.ker (dirac4 (smoothDirac K₁ L₀ L₁) (smoothChirality K₁ L₀ L₁)
        (smoothDirac K₂ L₂ L₃)) ∧
    Module.finrank ℂ (productZeroModes (smoothDirac K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃)) =
      N₁ * N₂ ∧
    (∀ w ∈ productZeroModes (smoothDirac K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃),
      chirality4 (smoothChirality K₁ L₀ L₁) (smoothChirality K₂ L₂ L₃) w = w) ∧
    ((N₁ * N₂ : ℕ) : ℝ) = 1 / (32 * Real.pi ^ 2) * (8 * K₁ * K₂) * (L₀ * L₁ * L₂ * L₃) := by
  obtain ⟨hfin₁, hdim₁, hchi₁⟩ := smoothDirac_ker_finrank hK₁ hL₁ N₁ hN₁ hFlux₁
  obtain ⟨hfin₂, hdim₂, hchi₂⟩ := smoothDirac_ker_finrank hK₂ hL₃ N₂ hN₂ hFlux₂
  obtain ⟨hle, hdim, hchi⟩ := productZeroModes_spec (smoothDirac K₁ L₀ L₁)
    (smoothChirality K₁ L₀ L₁) (smoothDirac K₂ L₂ L₃) (smoothChirality K₂ L₂ L₃) hchi₁ hchi₂
  refine ⟨dirac4_sq _ _ _ smoothChirality_sq smoothChirality_anticomm,
    hle, by rw [hdim, hdim₁, hdim₂], hchi, ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h : 1 / (32 * Real.pi ^ 2) * (8 * K₁ * K₂) * (L₀ * L₁ * L₂ * L₃) =
      (K₁ * L₀ * L₁) * (K₂ * L₂ * L₃) / (4 * Real.pi ^ 2) := by
    field_simp
    ring
  rw [h, hFlux₁, hFlux₂]
  push_cast
  field_simp
  ring

end Concrete

end

end Coelestis.ParticlePhysics
