import CoelestisStatements.ParticlePhysics.AxialAnomalyBlockESA
import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusLandauBasis

/-!
# The self-adjoint torus Dirac operators and their `L²` zero modes (PP-10)

Theory: on the magnetic torus `T²` with `N` flux quanta, the Dirac operator `D̸`, defined on
smooth spinors, is essentially self-adjoint in `L²(T²)`. The kernel of its self-adjoint closure is
the `N`-dimensional space of smooth zero modes, all of chirality `+`. On `T² × T²`, the operator
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is essentially self-adjoint in the Hilbert tensor product
`L²(T²) ⊗̂ L²(T²)`; the kernel of its closure has dimension `N₁N₂` and consists of sums of
products of planar zero modes.

Setting (units `ħ = c = 1`, `K = eB > 0`).
* `L²(T²)` is the completion of the smooth magnetic-torus spinors (`TorusL2`) with the cell
  inner product.
* The Hilbert tensor product is the completion of the algebraic tensor product
  `TorusL2 ⊗ TorusL2` with the product inner product.
Assumptions: positive periods, positive fields, flux quantization `KLₓL_y = 2πN`, `N > 0`.

Proof sketch.
* `AxialAnomalyTorusLandauBasis` gives an orthonormal family of smooth Landau spinors
  `(e_{ℓ,j}, 0)`, `(0, e_{ℓ,j})` that is total in `L²(T²)`. Totality is derived from Fourier
  unfolding and Hermite completeness. `D̸` preserves the two-dimensional blocks
  `{(e_{ℓ,j}, 0), (0, e_{ℓ−1,j})}`.
* `AxialAnomalyBlockESA` diagonalizes `D̸` in each block, which gives a Hilbert eigenbasis, and
  applies the eigenbasis criterion of `AxialAnomalyTorusESA`.
* In four dimensions it uses the product family and product blocks.
No hypothesis on an eigenbasis remains.

Not covered here: the identification of the Hilbert tensor product with functions on the `T⁴`
cell, which `AxialAnomalyT4CellL2` proves (`t4EmbedCompletion_surjective`) and uses to restate the
four-dimensional result on `L²` of the cell (`torus_four_dim_cell_zero_modes`); non-constant
fields.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open LinearPMap

noncomputable section

/-- The blocks of the Landau spinor family are finite. -/
theorem torusLandauBlock_finite (N : ℕ) (a : ℕ × Fin N) :
    (torusLandauBlock N ⁻¹' {a}).Finite := by
  sorry

variable {K Lx Ly : ℝ}

/-- **The self-adjoint `L²` Dirac operator on the magnetic torus and its zero modes**
(unconditional). The smooth Dirac operator is essentially self-adjoint in `L²(T²)`; the kernel
of its closure is the image of the smooth kernel, of dimension `N = KLₓL_y/2π`; every zero mode
has chirality `+`. -/
theorem torus_l2_zero_modes_unconditional [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : 0 < K)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = ψ := by
  sorry

set_option synthInstance.maxHeartbeats 400000 in
/-- **All `L²` zero modes on `T² × T²`** (unconditional). In the Hilbert tensor product
`L²(T²) ⊗̂ L²(T²)`, the four-dimensional Dirac operator `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂`, defined on the
algebraic tensor product of smooth spinors, is essentially self-adjoint. The kernel of its
closure is the space of sums of products of planar zero modes, of dimension
`N₁N₂ = (e²/32π²)∫ε^{μνρσ}F_{μν}F_{ρσ}`. -/
theorem torus_four_dim_l2_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
            (E := TensorProduct ℂ (TorusL2 K₁ L₀ L₁) (TorusL2 K₂ L₂ L₃))).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
            (E := TensorProduct ℂ (TorusL2 K₁ L₀ L₁) (TorusL2 K₂ L₂ L₃))).toLinearMap) =
        N₁ * N₂ := by
  sorry

end

end Coelestis.ParticlePhysics

