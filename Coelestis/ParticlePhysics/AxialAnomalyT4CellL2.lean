import Coelestis.ParticlePhysics.AxialAnomalyProductL2
import Coelestis.ParticlePhysics.AxialAnomalyTorusCellL2
import Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index
import Coelestis.ParticlePhysics.AxialAnomalyT4Realization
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
  simpa using lpTensor_smul_left (0 : ℂ) (0 : Lp ℂ 2 μ) g

theorem lpTensor_zero_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : Lp ℂ 2 μ) :
    lpTensor f (0 : Lp ℂ 2 ν) = 0 := by
  simpa using lpTensor_smul_right (0 : ℂ) f (0 : Lp ℂ 2 ν)

theorem norm_cellTensorLin (a : CellL2 L₀ L₁) (b : CellL2 L₂ L₃) :
    ‖cellTensorLin L₀ L₁ L₂ L₃ a b‖ = ‖a‖ * ‖b‖ := by
  have h := inner_cellTensorLin a a b b
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖cellTensorLin L₀ L₁ L₂ L₃ a b‖ ^ 2 : ℝ) : ℂ) = (((‖a‖ * ‖b‖) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow]
    exact h
  have h'' := Complex.ofReal_injective h'
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h''

theorem continuous_cellTensorLin_left (b : CellL2 L₂ L₃) :
    Continuous fun a : CellL2 L₀ L₁ => cellTensorLin L₀ L₁ L₂ L₃ a b :=
  (((cellTensorLin L₀ L₁ L₂ L₃).flip b).mkContinuous ‖b‖ fun a => by
    show ‖cellTensorLin L₀ L₁ L₂ L₃ a b‖ ≤ ‖b‖ * ‖a‖
    rw [norm_cellTensorLin, mul_comm]).continuous

theorem continuous_cellTensorLin_right (a : CellL2 L₀ L₁) :
    Continuous fun b : CellL2 L₂ L₃ => cellTensorLin L₀ L₁ L₂ L₃ a b :=
  ((cellTensorLin L₀ L₁ L₂ L₃ a).mkContinuous ‖a‖ fun b => by
    rw [norm_cellTensorLin]).continuous

/-- A product of fields concentrated in single spinor components is concentrated in the product
component. -/
theorem cellTensorLin_single (s t : Fin 2) (f : Lp ℂ 2 (cellMeasure L₀ L₁))
    (g : Lp ℂ 2 (cellMeasure L₂ L₃)) :
    cellTensorLin L₀ L₁ L₂ L₃ (PiLp.single 2 s f) (PiLp.single 2 t g) =
      PiLp.single 2 (s, t) (lpTensor f g) := by
  refine PiLp.ext fun st => ?_
  rw [cellTensorLin_apply]
  by_cases hs : st.1 = s
  · by_cases ht : st.2 = t
    · have hst : st = (s, t) := Prod.ext hs ht
      subst hst
      simp
    · have hst : st ≠ (s, t) := fun h => ht (by rw [h])
      rw [PiLp.single_eq_of_ne 2 ht, lpTensor_zero_right, PiLp.single_eq_of_ne 2 hst]
  · have hst : st ≠ (s, t) := fun h => hs (by rw [h])
    rw [PiLp.single_eq_of_ne 2 hs, lpTensor_zero_left, PiLp.single_eq_of_ne 2 hst]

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
      cellTensorLin L₀ L₁ L₂ L₃ (cellEmbed K₁ L₀ L₁ u) (cellEmbed K₂ L₂ L₃ v) :=
  t4EmbedLin_tmul u v

/-- Fubini: `‖u ⊗ v‖_{L²(T⁴)} = ‖u‖_{L²(T²)} ‖v‖_{L²(T²)}`. -/
theorem norm_t4Embed_tmul (u : TorusL2 K₁ L₀ L₁) (v : TorusL2 K₂ L₂ L₃) :
    ‖t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v)‖ = ‖u‖ * ‖v‖ := by
  rw [t4Embed_tmul, norm_cellTensorLin, LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- The cell restriction of a spinor, component by component. -/
theorem cellEmbed_coeFn_spinor {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (ψ : TorusL2 K Lx Ly) (s : Fin 2) :
    ((cellEmbed K Lx Ly ψ s : Lp ℂ 2 (cellMeasure Lx Ly)) : ℝ × ℝ → ℂ) =ᵐ[cellMeasure Lx Ly]
      fun p => l2SpinorFun K Lx Ly ψ (s, p.1, p.2) := by
  fin_cases s
  · exact (cellEmbed_coeFn K Lx Ly ψ).1
  · exact (cellEmbed_coeFn K Lx Ly ψ).2

/-- **The components of the realization are the product fields**: almost everywhere on the cell,
`(t4Embed x)_{st}(x₀, x₁, x₂, x₃) = t4Field x ((s, x₀, x₁), (t, x₂, x₃))`; for `x = u ⊗ v` this is
`u_s(x₀, x₁) v_t(x₂, x₃)`. -/
theorem t4Embed_coeFn (x : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) (st : Fin 2 × Fin 2) :
    ((t4Embed K₁ L₀ L₁ K₂ L₂ L₃ x st : Lp ℂ 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) :
        (ℝ × ℝ) × (ℝ × ℝ) → ℂ) =ᵐ[(cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)]
      fun p => t4Field K₁ L₀ L₁ K₂ L₂ L₃ x ((st.1, p.1.1, p.1.2), (st.2, p.2.1, p.2.2)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [_root_.map_add, PiLp.add_apply]
    filter_upwards [Lp.coeFn_add (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ x st)
      (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ y st), hx, hy] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, _root_.map_add]
    rfl
  | tmul u v =>
    rw [t4Embed_tmul, cellTensorLin_apply]
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := cellMeasure L₀ L₁)
      (ν := cellMeasure L₂ L₃)).ae_eq_comp (cellEmbed_coeFn_spinor u st.1)
    have h3 := (Measure.quasiMeasurePreserving_snd (μ := cellMeasure L₀ L₁)
      (ν := cellMeasure L₂ L₃)).ae_eq_comp (cellEmbed_coeFn_spinor v st.2)
    filter_upwards [lpTensor_coeFn (cellEmbed K₁ L₀ L₁ u st.1) (cellEmbed K₂ L₂ L₃ v st.2), h2,
      h3] with p h1 h2 h3
    rw [h1]
    simp only [Function.comp_apply] at h2 h3
    rw [h2, h3]
    simp only [t4Field, funTensor_tmul]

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
  set R := LinearMap.range (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap
  have hR : R.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have h0 : ∀ u v, inner ℂ (cellTensorLin L₀ L₁ L₂ L₃ (cellEmbed K₁ L₀ L₁ u)
        (cellEmbed K₂ L₂ L₃ v)) z = 0 := by
      intro u v
      rw [← t4Embed_tmul]
      exact hz _ (LinearMap.mem_range_self _ _)
    have h1 : ∀ a v, inner ℂ (cellTensorLin L₀ L₁ L₂ L₃ a (cellEmbed K₂ L₂ L₃ v)) z = 0 := by
      intro a v
      refine (cellEmbed_denseRange N₁ hFlux₁).induction_on a ?_ (fun u => h0 u v)
      exact isClosed_eq ((continuous_cellTensorLin_left _).inner continuous_const)
        continuous_const
    have h2 : ∀ a b, inner ℂ (cellTensorLin L₀ L₁ L₂ L₃ a b) z = 0 := by
      intro a b
      refine (cellEmbed_denseRange N₂ hFlux₂).induction_on b ?_ (fun v => h1 a v)
      exact isClosed_eq ((continuous_cellTensorLin_right a).inner continuous_const)
        continuous_const
    have h3 : ∀ st : Fin 2 × Fin 2, z st = 0 := by
      intro st
      have hle : Submodule.span ℂ (Set.range fun fg : Lp ℂ 2 (cellMeasure L₀ L₁) ×
          Lp ℂ 2 (cellMeasure L₂ L₃) => lpTensor fg.1 fg.2) ≤ (ℂ ∙ z st)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨f, g⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        have h := h2 (PiLp.single 2 st.1 f) (PiLp.single 2 st.2 g)
        rw [cellTensorLin_single, PiLp.inner_apply,
          Finset.sum_eq_single st (fun st' _ hne => by rw [PiLp.single_eq_of_ne 2 hne, inner_zero_left])
            (fun h => absurd (Finset.mem_univ st) h), PiLp.single_eq_same] at h
        exact h
      have htop := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
      rw [lpTensor_span_dense] at htop
      have hmem : z st ∈ (ℂ ∙ z st)ᗮ := htop Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact inner_self_eq_zero.1 hmem
    exact PiLp.ext fun st => by rw [h3 st, PiLp.zero_apply]
  have hd := (Submodule.dense_iff_topologicalClosure_eq_top (s := R)).2 hR
  have hRc : (R : Set (CellL2Four L₀ L₁ L₂ L₃)) = Set.range (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) :=
    LinearMap.coe_range _
  rw [DenseRange, ← hRc]
  exact hd

/-- **The Hilbert tensor product is all of `L²(T⁴ cell)`.** The isometric extension of the
realization to `L²(T²) ⊗̂ L²(T²)` is onto. -/
theorem t4EmbedCompletion_surjective (N₁ N₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    Function.Surjective (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃) := by
  have hcl : IsClosed (Set.range (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃)) :=
    (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ⊆
      Set.range (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, LinearIsometry.fromCompletion_apply_coe _ x⟩
  intro z
  exact hcl.closure_subset_iff.2 hsub (t4Embed_denseRange N₁ N₂ hFlux₁ hFlux₂ z)

end Embed

/-! ## The four-dimensional zero-mode theorem on `L²(T⁴ cell)` -/

section ZeroModes

set_option synthInstance.maxHeartbeats 400000

private lemma tmul_mem_of_mem_span' {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] {s : Set E₁} {t : Set E₂}
    {T : Submodule ℂ (TensorProduct ℂ E₁ E₂)} (h : ∀ x ∈ s, ∀ y ∈ t, x ⊗ₜ[ℂ] y ∈ T)
    {a : E₁} {b : E₂} (ha : a ∈ Submodule.span ℂ s) (hb : b ∈ Submodule.span ℂ t) :
    a ⊗ₜ[ℂ] b ∈ T := by
  have h1 : ∀ x ∈ s, Submodule.span ℂ t ≤ T.comap (TensorProduct.mk ℂ E₁ E₂ x) :=
    fun x hx => Submodule.span_le.mpr fun y hy => h x hx y hy
  have h2 : Submodule.span ℂ s ≤ T.comap ((TensorProduct.mk ℂ E₁ E₂).flip b) :=
    Submodule.span_le.mpr fun x hx => h1 x hx hb
  exact h2 ha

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
  classical
  have hL₁ : 0 < L₁ := Fact.out
  have hL₃ : 0 < L₃ := Fact.out
  obtain ⟨hfin₁, hdim₁, -⟩ := smoothDirac_ker_finrank hK₁ hL₁ N₁ hN₁ hFlux₁
  obtain ⟨hfin₂, hdim₂, -⟩ := smoothDirac_ker_finrank hK₂ hL₃ N₂ hN₂ hFlux₂
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) := hfin₁
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) := hfin₂
  have e₁ : Module.finrank ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) = N₁ := hdim₁
  have e₂ : Module.finrank ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) = N₂ := hdim₂
  have hSq : l2Chirality K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁ = 1 := smoothChirality_sq
  have hAnti : l2Chirality K₁ L₀ L₁ * l2Dirac K₁ L₀ L₁ =
      -(l2Dirac K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁) := smoothChirality_anticomm
  have hker := dirac4_ker_eq_productZeroModes (D₂ := l2Dirac K₂ L₂ L₃) l2Dirac_isSymmetric
    l2Chirality_isSymmetric l2Dirac_isSymmetric hSq hAnti
  have hfinK : FiniteDimensional ℂ (LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁)
      (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) := by
    rw [hker, productZeroModes]
    infer_instance
  set w₁ := torusLandauSpinor hK₁ N₁ hN₁ hFlux₁ with hw₁
  set w₂ := torusLandauSpinor hK₂ N₂ hN₂ hFlux₂ with hw₂
  set β₁ := torusLandauBlock N₁
  set β₂ := torusLandauBlock N₂
  obtain ⟨hon, htot⟩ := tensor_orthonormal_total w₁ w₂
    (torusLandauSpinor_orthonormal hK₁ N₁ hN₁ hFlux₁)
    (torusLandauSpinor_orthonormal hK₂ N₂ hN₂ hFlux₂)
    (torusLandauSpinor_total hK₁ N₁ hN₁ hFlux₁) (torusLandauSpinor_total hK₂ N₂ hN₂ hFlux₂)
  let w : _ → TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ :=
    fun p : (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂)) => w₁ p.1 ⊗ₜ[ℂ] w₂ p.2
  let β := fun p : (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂)) => (β₁ p.1, β₂ p.2)
  have hfin : ∀ a, (β ⁻¹' {a}).Finite := by
    rintro ⟨a₁, a₂⟩
    have h : β ⁻¹' {(a₁, a₂)} = (β₁ ⁻¹' {a₁}) ×ˢ (β₂ ⁻¹' {a₂}) := by
      ext p
      simp [β, Prod.ext_iff]
    rw [h]
    exact (torusLandauBlock_finite N₁ a₁).prod (torusLandauBlock_finite N₂ a₂)
  have hblock₁ := torusLandauSpinor_dirac_mem hK₁ N₁ hN₁ hFlux₁
  have hblock₂ := torusLandauSpinor_dirac_mem hK₂ N₂ hN₂ hFlux₂
  have hblock : ∀ p, dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w p) ∈
      Submodule.span ℂ (w '' (β ⁻¹' {β p})) := by
    rintro ⟨i, k⟩
    have hgen : ∀ x ∈ w₁ '' (β₁ ⁻¹' {β₁ i}), ∀ y ∈ w₂ '' (β₂ ⁻¹' {β₂ k}),
        x ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (w '' (β ⁻¹' {β (i, k)})) := by
      rintro _ ⟨i', hi', rfl⟩ _ ⟨k', hk', rfl⟩
      refine Submodule.subset_span ⟨(i', k'), ?_, rfl⟩
      have hi' : β₁ i' = β₁ i := hi'
      have hk' : β₂ k' = β₂ k := hk'
      show (β₁ i', β₂ k') = (β₁ i, β₂ k)
      rw [hi', hk']
    have hwk : w₂ k ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ k})) :=
      Submodule.subset_span ⟨k, rfl, rfl⟩
    have hΓi : l2Chirality K₁ L₀ L₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})) := by
      rw [hw₁, torusLandauSpinor_chirality]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl, rfl⟩)
    have he : dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w (i, k)) =
        l2Dirac K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] w₂ k +
          l2Chirality K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] l2Dirac K₂ L₂ L₃ (w₂ k) := by
      simp [dirac4, w]
    rw [he]
    exact Submodule.add_mem _ (tmul_mem_of_mem_span' hgen (hblock₁ i) hwk)
      (tmul_mem_of_mem_span' hgen hΓi (hblock₂ k))
  -- totality of the product family in `L²(T⁴ cell)`
  have hsurj := t4EmbedCompletion_surjective (K₁ := K₁) (L₀ := L₀) (L₁ := L₁) (K₂ := K₂)
    (L₂ := L₂) (L₃ := L₃) (N₁ : ℤ) (N₂ : ℤ) (by exact_mod_cast hFlux₁) (by exact_mod_cast hFlux₂)
  have htot' : (Submodule.span ℂ (Set.range ((t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w))).topologicalClosure
      = ⊤ := by
    let U := (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃).toContinuousLinearMap
    have hmap := Submodule.topologicalClosure_map U (Submodule.span ℂ (Set.range fun p =>
      ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
        UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))))
    have hrange : LinearMap.range (U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [htot, Submodule.map_top, hrange, Submodule.map_span, ← Set.range_comp] at hmap
    have hfun : (⇑(U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) ∘ fun p =>
        ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
          UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))) =
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w := by
      funext p
      exact LinearIsometry.fromCompletion_apply_coe _ _
    rw [hfun] at hmap
    exact eq_top_iff.2 hmap
  obtain ⟨h1, h2, h3⟩ := blocks_esa_zero_modes
    (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
    (dirac4_isSymmetric l2Dirac_isSymmetric l2Chirality_isSymmetric l2Dirac_isSymmetric)
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) w hon htot' β hfin hblock
  rw [hker] at h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [(productZeroModes_spec (l2Dirac K₁ L₀ L₁) 1 (l2Dirac K₂ L₂ L₃) 1 (fun _ _ => rfl)
    (fun _ _ => rfl)).2.1, e₁, e₂]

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
  have hL₁ : 0 < L₁ := Fact.out
  have hL₃ : 0 < L₃ := Fact.out
  obtain ⟨hfin₁, -, hChi₁⟩ := smoothDirac_ker_finrank hK₁ hL₁ N₁ hN₁ hFlux₁
  obtain ⟨hfin₂, -, hChi₂⟩ := smoothDirac_ker_finrank hK₂ hL₃ N₂ hN₂ hFlux₂
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) := hfin₁
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) := hfin₂
  exact ⟨torus_four_dim_cell_zero_modes hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂,
    (productZeroModes_spec (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)
      (l2Chirality K₂ L₂ L₃) hChi₁ hChi₂).2.2⟩

end ZeroModes

end

end Coelestis.ParticlePhysics
