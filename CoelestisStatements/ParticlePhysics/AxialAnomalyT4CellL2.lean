import CoelestisStatements.ParticlePhysics.AxialAnomalyProductL2
import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusCellL2
import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2Index
import CoelestisStatements.ParticlePhysics.AxialAnomalyT4Realization
import CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space

/-!
# The Hilbert tensor product `L²(T²) ⊗̂ L²(T²)` is `L²` of the `T⁴` cell (PP-10)

Theory: the Hilbert tensor product of two magnetic-torus spinor spaces is realized as the space of
square-integrable four-component spinor fields on the product cell
`[0,L₀]×[0,L₁]×[0,L₂]×[0,L₃]`, by `u ⊗ v ↦ u_s(x₀, x₁) v_t(x₂, x₃)`. On this function space the
four-dimensional Dirac operator `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂`, defined on finite sums of products of
smooth spinors, is essentially self-adjoint, and the kernel of its closure is the
`N₁N₂`-dimensional space of sums of products of planar zero modes.

Setting (units `ħ = c = 1`).
* `CellL2Four L₀ L₁ L₂ L₃` is the `L²` direct sum, over the four spinor indices `(s, t)`, of
  `L²` of the product of the two cells with the product Lebesgue measure.
* Positive periods (as `Fact` instances), flux quantization `KᵢLL' = 2πNᵢ`; for the zero-mode
  theorem also `Kᵢ > 0` and `Nᵢ > 0`.

Results.
* `t4Embed`: the linear isometry `TorusL2 ⊗ TorusL2 → CellL2Four`, with
  `t4Embed (u ⊗ v) = (u_s ⊗ v_t)_{s,t}` (`t4Embed_tmul`); its components are almost everywhere the
  product fields of `AxialAnomalyT4Realization` (`t4Embed_coeFn`). The norm identity
  `‖u ⊗ v‖ = ‖u‖‖v‖` is Fubini (`norm_t4Embed_tmul`).
* `t4EmbedCompletion_surjective`: its extension to the Hilbert tensor product (the completion) is
  an isometry onto all of `CellL2Four`.
* `torus_four_dim_cell_zero_modes`: the 4-D `L²` zero-mode theorem on `CellL2Four`;
  `torus_four_dim_cell_zero_modes_chiral` adds that every zero mode has chirality `+` (stated on
  the algebraic tensor product), so `N₁N₂` is the index.

Proof sketch.
* Inner products factorize componentwise (`inner_lpTensor`, Fubini) and the `PiLp` sum over
  `(s, t)` factorizes, so `⟪Φ(a, b), Φ(a', b')⟫ = ⟪a, a'⟫⟪b, b'⟫` for the bilinear map
  `Φ(a, b)_{st} = a_s ⊗ b_t`. Composed with the cell restrictions this gives an isometry on the
  algebraic tensor product.
* Density: let `z` be orthogonal to the range. Then `⟪Φ(a, b), z⟫ = 0` first for restrictions of
  smooth spinors, then for all `a`, `b` by continuity of `Φ` in each argument and density of the
  smooth spinors in `L²(cell)²` (`cellEmbed_denseRange`). Choosing `a`, `b` supported in a single
  spinor component shows each component of `z` is orthogonal to all products `f ⊗ g`, which are
  total in `L²` of the product measure (`lpTensor_span_dense`); so `z = 0`. An isometry from a
  complete space with dense range is onto.
* Zero modes: the products of the Landau eigenspinor families are orthonormal and total in the
  completion (`tensor_orthonormal_total`); pushed forward by the surjective extension they are
  total in `CellL2Four`. `D̸₄` preserves the finite product blocks, so `blocks_esa_zero_modes`
  applies with the isometry `t4Embed`.

Not covered: non-constant fields; the Dirac operator acting on `CellL2Four` as a differential
operator on Sobolev fields (here its closure is the closure from smooth product sums).

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space` and are imported here, so
both trees use one copy (names, statements and definitions unchanged): `cellMeasure`,
`CellL2Four`, `cellTensorLin`, `inner_cellTensorLin`, `t4EmbedLin`, `t4EmbedLin_tmul`,
`t4EmbedLin_inner`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open MeasureTheory LinearPMap
open scoped TensorProduct

noncomputable section

/-! ## The product of spinor fields on the two cells -/

section Product

variable {L₀ L₁ L₂ L₃ : ℝ}

theorem lpTensor_zero_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : Lp ℂ 2 ν) :
    lpTensor (0 : Lp ℂ 2 μ) g = 0 := by
  sorry

theorem lpTensor_zero_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : Lp ℂ 2 μ) :
    lpTensor f (0 : Lp ℂ 2 ν) = 0 := by
  sorry

theorem norm_cellTensorLin (a : CellL2 L₀ L₁) (b : CellL2 L₂ L₃) :
    ‖cellTensorLin L₀ L₁ L₂ L₃ a b‖ = ‖a‖ * ‖b‖ := by
  sorry

theorem continuous_cellTensorLin_left (b : CellL2 L₂ L₃) :
    Continuous fun a : CellL2 L₀ L₁ => cellTensorLin L₀ L₁ L₂ L₃ a b := by
  sorry

theorem continuous_cellTensorLin_right (a : CellL2 L₀ L₁) :
    Continuous fun b : CellL2 L₂ L₃ => cellTensorLin L₀ L₁ L₂ L₃ a b := by
  sorry

/-- A product of fields concentrated in single spinor components is concentrated in the product
component. -/
theorem cellTensorLin_single (s t : Fin 2) (f : Lp ℂ 2 (cellMeasure L₀ L₁))
    (g : Lp ℂ 2 (cellMeasure L₂ L₃)) :
    cellTensorLin L₀ L₁ L₂ L₃ (PiLp.single 2 s f) (PiLp.single 2 t g) =
      PiLp.single 2 (s, t) (lpTensor f g) := by
  sorry

end Product

/-! ## The isometric realization of the tensor product -/

section Embed

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
  [Fact (0 < L₃)]

set_option synthInstance.maxHeartbeats 400000

/-- **The realization is an isometry** from the algebraic tensor product of smooth
magnetic-torus spinors into `L²` of the `T⁴` cell. -/
def t4Embed (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
    [Fact (0 < L₃)] :
    TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ →ₗᵢ[ℂ] CellL2Four L₀ L₁ L₂ L₃ :=
  (t4EmbedLin K₁ L₀ L₁ K₂ L₂ L₃).isometryOfInner t4EmbedLin_inner

theorem t4Embed_tmul (u : TorusL2 K₁ L₀ L₁) (v : TorusL2 K₂ L₂ L₃) :
    t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v) =
      cellTensorLin L₀ L₁ L₂ L₃ (cellEmbed K₁ L₀ L₁ u) (cellEmbed K₂ L₂ L₃ v) := by
  sorry

/-- Fubini: `‖u ⊗ v‖_{L²(T⁴)} = ‖u‖_{L²(T²)} ‖v‖_{L²(T²)}`. -/
theorem norm_t4Embed_tmul (u : TorusL2 K₁ L₀ L₁) (v : TorusL2 K₂ L₂ L₃) :
    ‖t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v)‖ = ‖u‖ * ‖v‖ := by
  sorry

/-- The cell restriction of a spinor, component by component. -/
theorem cellEmbed_coeFn_spinor {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (ψ : TorusL2 K Lx Ly) (s : Fin 2) :
    ((cellEmbed K Lx Ly ψ s : Lp ℂ 2 (cellMeasure Lx Ly)) : ℝ × ℝ → ℂ) =ᵐ[cellMeasure Lx Ly]
      fun p => l2SpinorFun K Lx Ly ψ (s, p.1, p.2) := by
  sorry

/-- **The components of the realization are the product fields**: almost everywhere on the cell,
`(t4Embed x)_{st}(x₀, x₁, x₂, x₃) = t4Field x ((s, x₀, x₁), (t, x₂, x₃))`; for `x = u ⊗ v` this is
`u_s(x₀, x₁) v_t(x₂, x₃)`. -/
theorem t4Embed_coeFn (x : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) (st : Fin 2 × Fin 2) :
    ((t4Embed K₁ L₀ L₁ K₂ L₂ L₃ x st : Lp ℂ 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) :
        (ℝ × ℝ) × (ℝ × ℝ) → ℂ) =ᵐ[(cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)]
      fun p => t4Field K₁ L₀ L₁ K₂ L₂ L₃ x ((st.1, p.1.1, p.1.2), (st.2, p.2.1, p.2.2)) := by
  sorry

/-- Its extension to the Hilbert tensor product `L²(T²) ⊗̂ L²(T²)`, the completion of the
algebraic tensor product. -/
def t4EmbedCompletion (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
    [Fact (0 < L₃)] :
    UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗᵢ[ℂ]
      CellL2Four L₀ L₁ L₂ L₃ :=
  (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).fromCompletion

/-- Under flux quantization the realizations of finite sums of products of smooth spinors are
dense in `L²` of the `T⁴` cell. -/
theorem t4Embed_denseRange (N₁ N₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) : DenseRange (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) := by
  sorry

/-- **The Hilbert tensor product is all of `L²(T⁴ cell)`.** The isometric extension of the
realization to `L²(T²) ⊗̂ L²(T²)` is onto. -/
theorem t4EmbedCompletion_surjective (N₁ N₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    Function.Surjective (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃) := by
  sorry

end Embed

/-! ## The four-dimensional zero-mode theorem on `L²(T⁴ cell)` -/

section ZeroModes

set_option synthInstance.maxHeartbeats 400000

/-- **All `L²` zero modes on `T⁴`, as functions on the cell** (unconditional). On
`L²([0,L₀]×[0,L₁]×[0,L₂]×[0,L₃])⁴`, the Dirac operator `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂`, defined on
finite sums of products `u_s(x₀, x₁) v_t(x₂, x₃)` of smooth magnetic-torus spinors, is
essentially self-adjoint; the kernel of its closure is the space of sums of products of planar
zero modes, of dimension `N₁N₂ = (e²/32π²)∫ε^{μνρσ}F_{μν}F_{ρσ}`. -/
theorem torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = N₁ * N₂ := by
  sorry

/-- **All `L²` zero modes on `T⁴` have chirality `+`.** The conclusions of
`torus_four_dim_cell_zero_modes`, together with: every element of `productZeroModes`, whose
`t4Embed` image is the kernel of the closure, is fixed by `γ⁵₄ = γ⁵₁ ⊗ γ⁵₂`. So the closure has no
zero mode of chirality `−`, and `N₁N₂` is the index `dim ker D̸₊ − dim ker D̸₋`. The chirality is
stated on the algebraic tensor product, before `t4Embed`: no chirality operator on `CellL2Four`
is defined. -/
theorem torus_four_dim_cell_zero_modes_chiral {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)]
    [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = N₁ * N₂) ∧
    ∀ w ∈ productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃),
      chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w = w := by
  sorry

end ZeroModes

end

end Coelestis.ParticlePhysics
