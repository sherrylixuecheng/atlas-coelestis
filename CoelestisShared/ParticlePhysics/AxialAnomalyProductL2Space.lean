import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# PP-10 · Products of `L²` functions and the `T⁴` cell embedding (shared)

Shared, fully proved definitions and lemmas for PP-10, imported by both
`Coelestis.ParticlePhysics.AxialAnomalyProductL2`/`AxialAnomalyT4CellL2` and their
`CoelestisStatements` twins.

They live here because contract definitions of PP-10 carry their proofs: `memLp_lpTensor`
inside `lpTensor`, the `lpTensor_add_*`/`lpTensor_smul_*` lemmas inside `cellTensorLin`, and
`t4EmbedLin_inner` inside `t4Embed`. The comparator compares such embedded proofs constant by
constant, so they and their proof closure must be one copy on both sides. Names, statements and
definitions are unchanged from the reviewed statement files.

Contents (setting and assumptions as in `AxialAnomalyProductL2` and `AxialAnomalyT4CellL2`):

* The product `f ⊗ g` of two `L²` functions on σ-finite spaces as an `L²` function for the
  product measure, its bilinearity and inner product.
* The `T⁴` cell measure, `CellL2Four`, the bilinear product `cellTensorLin` of two `CellL2`
  spaces, and the isometric linear map `t4EmbedLin` on the algebraic tensor product of two
  `TorusL2` spaces.

Proof sketch: as in the source files (Tonelli for the product norm, Fubini for the inner
product).

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

/-! ## From `AxialAnomalyProductL2` -/

section

set_option linter.unusedSectionVars false

open MeasureTheory

namespace Coelestis.ParticlePhysics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The pointwise product `(a, b) ↦ f a * g b` of two `L²` functions is square integrable on the
product measure. -/
theorem memLp_lpTensor (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : α × β => f p.1 * g p.2) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  refine (hf.mul_prod hg).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [norm_mul, mul_pow]

/-- The product `f ⊗ g : (a, b) ↦ f a * g b` of two `L²` functions is in `L²` of the product. -/
noncomputable def lpTensor (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_lpTensor f g).toLp _

theorem lpTensor_coeFn (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    (lpTensor f g : α × β → ℂ) =ᵐ[μ.prod ν] fun p => f p.1 * g p.2 :=
  (memLp_lpTensor f g).coeFn_toLp

theorem inner_lpTensor (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    inner ℂ (lpTensor f g) (lpTensor f' g') = inner ℂ f f' * inner ℂ g g' := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_prod_mul (fun a => inner ℂ (f a) (f' a)) (fun b => inner ℂ (g b) (g' b))]
  refine integral_congr_ae ?_
  filter_upwards [lpTensor_coeFn f g, lpTensor_coeFn f' g'] with p h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem lpTensor_add_left (f f' : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    lpTensor (f + f') g = lpTensor f g + lpTensor f' g := by
  apply Lp.ext
  filter_upwards [lpTensor_coeFn (f + f') g, lpTensor_coeFn f g, lpTensor_coeFn f' g,
    Lp.coeFn_add (lpTensor f g) (lpTensor f' g),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f f')] with p h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  ring

theorem lpTensor_add_right (f : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    lpTensor f (g + g') = lpTensor f g + lpTensor f g' := by
  apply Lp.ext
  filter_upwards [lpTensor_coeFn f (g + g'), lpTensor_coeFn f g, lpTensor_coeFn f g',
    Lp.coeFn_add (lpTensor f g) (lpTensor f g'),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g g')] with p h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  ring

theorem lpTensor_smul_left (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    lpTensor (c • f) g = c • lpTensor f g := by
  apply Lp.ext
  filter_upwards [lpTensor_coeFn (c • f) g, lpTensor_coeFn f g,
    Lp.coeFn_smul c (lpTensor f g),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with p h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem lpTensor_smul_right (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    lpTensor f (c • g) = c • lpTensor f g := by
  apply Lp.ext
  filter_upwards [lpTensor_coeFn f (c • g), lpTensor_coeFn f g,
    Lp.coeFn_smul c (lpTensor f g),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with p h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end Coelestis.ParticlePhysics

end

/-! ## From `AxialAnomalyT4CellL2` -/

section

namespace Coelestis.ParticlePhysics

open MeasureTheory LinearPMap

open scoped TensorProduct

noncomputable section

/-- Lebesgue measure on the fundamental cell `[0, Lₓ] × [0, L_y]`. -/
abbrev cellMeasure (Lx Ly : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)

/-- Square-integrable four-component spinor fields on the `T⁴` cell, indexed by the planar spinor
indices `(s, t)`. -/
abbrev CellL2Four (L₀ L₁ L₂ L₃ : ℝ) : Type :=
  PiLp 2 (fun _ : Fin 2 × Fin 2 => Lp ℂ 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)))

/-! ## The product of spinor fields on the two cells -/

section Product

variable {L₀ L₁ L₂ L₃ : ℝ}

/-- `Φ(a, b)_{st} = a_s ⊗ b_t`, bilinear in the two planar spinor fields. -/
def cellTensorLin (L₀ L₁ L₂ L₃ : ℝ) :
    CellL2 L₀ L₁ →ₗ[ℂ] CellL2 L₂ L₃ →ₗ[ℂ] CellL2Four L₀ L₁ L₂ L₃ :=
  LinearMap.mk₂ ℂ
    (fun a b => WithLp.toLp 2 (fun st : Fin 2 × Fin 2 => lpTensor (a st.1) (b st.2)))
    (fun a a' b => PiLp.ext fun st => by simp [lpTensor_add_left])
    (fun c a b => PiLp.ext fun st => by simp [lpTensor_smul_left])
    (fun a b b' => PiLp.ext fun st => by simp [lpTensor_add_right])
    (fun c a b => PiLp.ext fun st => by simp [lpTensor_smul_right])

theorem cellTensorLin_apply (a : CellL2 L₀ L₁) (b : CellL2 L₂ L₃) (st : Fin 2 × Fin 2) :
    cellTensorLin L₀ L₁ L₂ L₃ a b st = lpTensor (a st.1) (b st.2) := rfl

/-- The inner product of products factorizes (Fubini on each component). -/
theorem inner_cellTensorLin (a a' : CellL2 L₀ L₁) (b b' : CellL2 L₂ L₃) :
    inner ℂ (cellTensorLin L₀ L₁ L₂ L₃ a b) (cellTensorLin L₀ L₁ L₂ L₃ a' b') =
      inner ℂ a a' * inner ℂ b b' := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  simp only [cellTensorLin_apply, inner_lpTensor]

end Product

/-! ## The isometric realization of the tensor product -/

section Embed

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
  [Fact (0 < L₃)]

set_option synthInstance.maxHeartbeats 400000

/-- `u ⊗ v ↦ (u_s(x₀, x₁) v_t(x₂, x₃))_{s,t}` on the algebraic tensor product. -/
def t4EmbedLin (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ) [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
    [Fact (0 < L₃)] :
    TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ →ₗ[ℂ] CellL2Four L₀ L₁ L₂ L₃ :=
  TensorProduct.lift ((cellTensorLin L₀ L₁ L₂ L₃).compl₁₂ (cellEmbed K₁ L₀ L₁).toLinearMap
    (cellEmbed K₂ L₂ L₃).toLinearMap)

theorem t4EmbedLin_tmul (u : TorusL2 K₁ L₀ L₁) (v : TorusL2 K₂ L₂ L₃) :
    t4EmbedLin K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v) =
      cellTensorLin L₀ L₁ L₂ L₃ (cellEmbed K₁ L₀ L₁ u) (cellEmbed K₂ L₂ L₃ v) := by
  rw [t4EmbedLin, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
  rfl

theorem t4EmbedLin_inner (x y : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    inner ℂ (t4EmbedLin K₁ L₀ L₁ K₂ L₂ L₃ x) (t4EmbedLin K₁ L₀ L₁ K₂ L₂ L₃ y) = inner ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [_root_.map_add, inner_add_left, inner_add_left, hx, hx']
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [_root_.map_add, inner_add_right, inner_add_right, hy, hy']
    | tmul u' v' =>
      rw [t4EmbedLin_tmul, t4EmbedLin_tmul, inner_cellTensorLin, TensorProduct.inner_tmul,
        LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]

end Embed

end

end Coelestis.ParticlePhysics

end
