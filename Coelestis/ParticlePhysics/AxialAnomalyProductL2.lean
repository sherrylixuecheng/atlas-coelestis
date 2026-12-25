import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space

/-!
# Products of `L²` functions on a product of finite measure spaces (PP-10)

Theory: for finite measure spaces `(α, μ)` and `(β, ν)`, the product `f ⊗ g : (a, b) ↦ f a * g b`
of two complex `L²` functions lies in `L²(μ × ν)`, the map `(f, g) ↦ f ⊗ g` is bilinear, the inner
product factorizes, `⟪f ⊗ g, f' ⊗ g'⟫ = ⟪f, f'⟫ ⟪g, g'⟫`, and the products are total: their linear
span is dense in `L²(μ × ν)`. Totality transfers from the factors: if `S` and `T` have dense spans
in `L²(μ)` and `L²(ν)`, then so do the products `f ⊗ g` with `f ∈ S`, `g ∈ T`. This is the
measure-theoretic step used to build a basis of `L²` on a product (e.g. a torus `T⁴ = T² × T²`)
from bases of the factors in the axial-anomaly development.

Setting and assumptions: arbitrary measurable spaces with finite measures `μ`, `ν`
(`IsFiniteMeasure`); scalars `ℂ`; exponent `2`. No countability or separability hypothesis.

Proof sketch: membership via `‖f a‖² ‖g b‖²` being integrable on the product
(`Integrable.mul_prod`); the inner product via `integral_prod_mul`. For density, an `h` orthogonal
to all products has `∫_{A × B} h = 0` on every measurable rectangle (the indicator of `A × B` is
`1_A ⊗ 1_B`); the measurable sets with `∫_s h = 0` form a Dynkin system (`h` is integrable since
the measures are finite), so by the π-λ theorem every set qualifies and `h = 0` a.e. Transfer uses
continuity of `f ↦ f ⊗ g` and `g ↦ f ⊗ g` (`‖f ⊗ g‖ = ‖f‖ ‖g‖`) and the image of a closure under
a continuous linear map.

Not covered: σ-finite (rather than finite) measures, other exponents `p`, the Hilbert tensor
product isomorphism `L²(μ) ⊗̂ L²(ν) ≅ L²(μ × ν)` as a unitary, and any physics.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space` and are imported here, so
both trees use one copy (names, statements and definitions unchanged): `memLp_lpTensor`,
`lpTensor`, `lpTensor_coeFn`, `inner_lpTensor`, `lpTensor_add_left`, `lpTensor_add_right`,
`lpTensor_smul_left`, `lpTensor_smul_right`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
-- The finite-measure instances are kept on every declaration so all share one setting.
set_option linter.unusedSectionVars false

open MeasureTheory

namespace Coelestis.ParticlePhysics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The norm of a product is the product of the norms. -/
theorem norm_lpTensor (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ‖lpTensor f g‖ = ‖f‖ * ‖g‖ := by
  have h := inner_lpTensor f f g g
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖lpTensor f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The indicator of a measurable rectangle is the product of the indicators. -/
private theorem indicatorConstLp_prod {A : Set α} {B : Set β} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod ν) _) (1 : ℂ) =
      lpTensor (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ))
        (indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ)) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (hs := hA.prod hB)
      (hμs := measure_ne_top (μ.prod ν) _) (c := (1 : ℂ)),
    lpTensor_coeFn (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ))
        (indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ)),
    Measure.quasiMeasurePreserving_fst.ae (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA)
      (hμs := measure_ne_top μ A) (c := (1 : ℂ))),
    Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hB)
      (hμs := measure_ne_top ν B) (c := (1 : ℂ)))] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hpA : p.1 ∈ A <;> by_cases hpB : p.2 ∈ B <;>
    simp [Set.mem_prod, hpA, hpB]

/-- **Products are total.** The span of all products `f ⊗ g` is dense in `L²(μ × ν)`. -/
theorem lpTensor_span_dense :
    (Submodule.span ℂ (Set.range fun fg : Lp ℂ 2 μ × Lp ℂ 2 ν => lpTensor fg.1 fg.2)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  rw [Submodule.mem_orthogonal] at hh
  have hint : Integrable (h : α × β → ℂ) (μ.prod ν) :=
    (Lp.memLp h).integrable (by norm_num)
  have hrect : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      ∫ p in A ×ˢ B, h p ∂(μ.prod ν) = 0 := by
    intro A hA B hB
    rw [← L2.inner_indicatorConstLp_one (hA.prod hB) (measure_ne_top (μ.prod ν) _),
      indicatorConstLp_prod hA hB]
    exact hh _ (Submodule.subset_span ⟨(_, _), rfl⟩)
  have hall : ∀ s (hs : MeasurableSet s), ∫ p in s, h p ∂(μ.prod ν) = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty => simp
    | basic t ht =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ht
      exact hrect A hA B hB
    | compl t htm iht =>
      rw [setIntegral_compl htm hint, iht, sub_zero]
      have := hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
      rwa [Set.univ_prod_univ, Measure.restrict_univ] at this
    | iUnion f hd hfm ihf =>
      rw [integral_iUnion hfm hd hint.integrableOn]
      simp [ihf]
  exact Lp.eq_zero_iff_ae_eq_zero.2
    (ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hint.integrableOn)
      (fun s hs _ => hall s hs))

/-- `f ↦ f ⊗ g` as a continuous linear map. -/
private noncomputable def lpTensorLeft (g : Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => lpTensor f g
      map_add' := fun f f' => lpTensor_add_left f f' g
      map_smul' := fun c f => lpTensor_smul_left c f g } ‖g‖
    (fun f => by simp [norm_lpTensor, mul_comm])

/-- `g ↦ f ⊗ g` as a continuous linear map. -/
private noncomputable def lpTensorRight (f : Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun g => lpTensor f g
      map_add' := fun g g' => lpTensor_add_right f g g'
      map_smul' := fun c g => lpTensor_smul_right c f g } ‖f‖
    (fun g => by simp [norm_lpTensor])

/-- Totality transfers: if `S ⊆ L²(μ)` and `T ⊆ L²(ν)` have dense spans, so does
`{f ⊗ g : f ∈ S, g ∈ T}`. -/
theorem lpTensor_span_dense_of_dense {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.image2 lpTensor S T)).topologicalClosure = ⊤ := by
  set K := Submodule.span ℂ (Set.image2 lpTensor S T)
  have step1 : ∀ g ∈ T, ∀ f, lpTensor f g ∈ K.topologicalClosure := by
    intro g hg f
    have hle : (Submodule.span ℂ S).map ((lpTensorLeft (μ := μ) g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν)) :
        Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.prod ν)) ≤ K := by
      rw [Submodule.map_span_le]
      intro f hf
      exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    have hmap := Submodule.topologicalClosure_map (lpTensorLeft g) (Submodule.span ℂ S)
    rw [hS] at hmap
    exact (hmap.trans (Submodule.topologicalClosure_mono hle))
      (Submodule.mem_map.2 ⟨f, Submodule.mem_top, rfl⟩)
  have step2 : ∀ f g, lpTensor f g ∈ K.topologicalClosure := by
    intro f g
    have hle : (Submodule.span ℂ T).map ((lpTensorRight (ν := ν) f : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν)) :
        Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν)) ≤
        K.topologicalClosure := by
      rw [Submodule.map_span_le]
      intro g hg
      exact step1 g hg f
    have hmap := Submodule.topologicalClosure_map (lpTensorRight f) (Submodule.span ℂ T)
    rw [hT] at hmap
    exact (hmap.trans (Submodule.topologicalClosure_minimal _ hle K.isClosed_topologicalClosure))
      (Submodule.mem_map.2 ⟨g, Submodule.mem_top, rfl⟩)
  rw [eq_top_iff, ← lpTensor_span_dense (μ := μ) (ν := ν)]
  refine Submodule.topologicalClosure_minimal _ ?_ K.isClosed_topologicalClosure
  rw [Submodule.span_le]
  rintro _ ⟨⟨f, g⟩, rfl⟩
  exact step2 f g

end Coelestis.ParticlePhysics
