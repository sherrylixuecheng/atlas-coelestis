import AnalysisBase.HarmonicAnalysis.ProductL2TensorDensity
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Internal glue: transporting a product `L²` space through per-factor isometries

**Internal implementation detail** of the cylinder-Fourier foundation (blueprint item 6).

The one genuinely new construction in the cylinder Plancherel assembly is a
`LinearIsometryEquiv` between two *product-measure* `L²` spaces that is determined by its
values on elementary tensors.  Mathlib has no product-`L²` tensor equivalence at `v4.29.1`,
so this module builds the generic statement once:

> given σ-finite `μ, ν, μ', ν'` and isometric equivalences `A : L²(μ) ≃ₗᵢ L²(μ')`,
> `B : L²(ν) ≃ₗᵢ L²(ν')`, there is a (unique) isometric equivalence
> `L²(μ × ν) ≃ₗᵢ L²(μ' × ν')` sending `f ⊗ g ↦ A f ⊗ B g`.

The cylinder Plancherel isometry (blueprint item 13) is then a single instantiation, with `A`
the torus Fourier representation and `B` the velocity Fourier transform — no bespoke density
argument at the point of use.

## Construction

`AnalysisBase.HarmonicAnalysis.ProductL2TensorDensity.tensor_span_dense` says that the
elementary tensors built from two total families are total.  Applied to two Hilbert bases
(which exist by `exists_hilbertBasis`) it makes `fun (i, j) => b i ⊗ c j` a Hilbert basis of
`L²(μ × ν)` (`tensorBasis`); orthonormality is `inner_tprodL2`.  Transporting the factor bases
through `A` and `B` gives a Hilbert basis of `L²(μ' × ν')` on the *same* index type, and the
transport is the composite `repr` ∘ `repr.symm`.  That composite matches `f ⊗ g ↦ A f ⊗ B g`
on basis tensors by construction, and on *all* tensors by two applications of
"continuous linear maps agreeing on a total set are equal" (`ContinuousLinearMap.ext_on`),
one factor at a time.

## Main declarations

* `tprodL2LeftCLM` / `tprodL2RightCLM` — the elementary tensor as a continuous linear map in
  each argument separately (bound `‖g‖`, resp. `‖f‖`, from `norm_tprodL2`).
* `ext_of_tprodL2` — two continuous linear maps out of `L²(μ × ν)` agreeing on all elementary
  tensors are equal.
* `tensorBasis` — the tensor Hilbert basis of `L²(μ × ν)`.
* `tensorTransportₗᵢ` and `tensorTransportₗᵢ_tprodL2` — the transport and its defining
  equation.
* `eq_tensorTransportₗᵢ_of_tprodL2` — the transport is the unique continuous linear map with
  that defining equation.

This file must not import any weight, multiplier, PDE or domain module (blueprint import
acyclicity risk); its only dependencies are Mathlib and the Phase-1 tensor-density module.
-/

namespace CylinderFourier.Internal.TensorTransport

open MeasureTheory ProductL2TensorDensity
open scoped InnerProductSpace

variable {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace α'] [MeasurableSpace β']
  {μ : Measure α} {ν : Measure β} {μ' : Measure α'} {ν' : Measure β'}

/-! ## The elementary tensor as a continuous linear map in each argument -/

/-- `f ↦ tprodL2 f g`, as a continuous linear map with operator norm bounded by `‖g‖`. -/
noncomputable def tprodL2LeftCLM [SigmaFinite μ] [SigmaFinite ν] (g : Lp ℂ 2 ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => tprodL2 f g
      map_add' := fun f₁ f₂ => tprodL2_add_left f₁ f₂ g
      map_smul' := fun c f => tprodL2_smul_left c f g } ‖g‖
    fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_tprodL2, mul_comm]

@[simp]
theorem tprodL2LeftCLM_apply [SigmaFinite μ] [SigmaFinite ν]
    (g : Lp ℂ 2 ν) (f : Lp ℂ 2 μ) :
    tprodL2LeftCLM g f = tprodL2 f g := rfl

/-- `g ↦ tprodL2 f g`, as a continuous linear map with operator norm bounded by `‖f‖`. -/
noncomputable def tprodL2RightCLM [SigmaFinite μ] [SigmaFinite ν] (f : Lp ℂ 2 μ) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun g => tprodL2 f g
      map_add' := fun g₁ g₂ => tprodL2_add_right f g₁ g₂
      map_smul' := fun c g => tprodL2_smul_right c f g } ‖f‖
    fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_tprodL2]

@[simp]
theorem tprodL2RightCLM_apply [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tprodL2RightCLM f g = tprodL2 f g := rfl

/-- **Elementary tensors determine continuous linear maps.**  Immediate from the totality of
all elementary tensors (`span_tprod_topologicalClosure_eq_top`) plus
`ContinuousLinearMap.ext_on`. -/
theorem ext_of_tprodL2 [SigmaFinite μ] [SigmaFinite ν] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [T2Space G]
    {T T' : Lp ℂ 2 (μ.prod ν) →L[ℂ] G}
    (h : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), T (tprodL2 f g) = T' (tprodL2 f g)) :
    T = T' := by
  refine ContinuousLinearMap.ext_on
    (s := {x : Lp ℂ 2 (μ.prod ν) | ∃ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), x = tprodL2 f g})
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      span_tprod_topologicalClosure_eq_top) ?_
  rintro x ⟨f, g, rfl⟩
  exact h f g

/-! ## Transporting a Hilbert basis through an isometric equivalence -/

section HbMap

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-- The image of a Hilbert basis under an isometric equivalence. -/
noncomputable def hbMap (b : HilbertBasis ι ℂ G) (e : G ≃ₗᵢ[ℂ] H) : HilbertBasis ι ℂ H :=
  HilbertBasis.ofRepr (e.symm.trans b.repr)

@[simp]
theorem hbMap_apply (b : HilbertBasis ι ℂ G) (e : G ≃ₗᵢ[ℂ] H) (i : ι) :
    hbMap b e i = e (b i) := by
  classical
  rw [← HilbertBasis.repr_symm_single (hbMap b e) i, ← HilbertBasis.repr_symm_single b i]
  rfl

end HbMap

/-! ## The tensor Hilbert basis of a product `L²` space -/

section TensorBasis

variable [SigmaFinite μ] [SigmaFinite ν] {ι κ : Type*}

theorem orthonormal_tprodL2 (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    Orthonormal ℂ fun p : ι × κ => tprodL2 (b p.1) (c p.2) := by
  classical
  have hb := b.orthonormal
  have hc := c.orthonormal
  rw [orthonormal_iff_ite] at hb hc ⊢
  intro p q
  rw [inner_tprodL2, hb, hc]
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · simp [h1, h2, Prod.ext_iff]
    · simp [h1, h2, Prod.ext_iff]
  · simp [h1, Prod.ext_iff]

theorem range_tprodL2_basis (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    (Set.range fun p : ι × κ => tprodL2 (b p.1) (c p.2))
      = elementaryTensors (Set.range b) (Set.range c) := by
  ext x
  simp only [Set.mem_range, elementaryTensors, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨b p.1, ⟨p.1, rfl⟩, c p.2, ⟨p.2, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, rfl⟩, e, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩

/-- **The tensor Hilbert basis.** If `b` and `c` are Hilbert bases of `L²(μ)` and `L²(ν)`, the
elementary tensors `b i ⊗ c j` form a Hilbert basis of `L²(μ × ν)`: orthonormality is
`inner_tprodL2`, totality is the Phase-1 tensor-density theorem `tensor_span_dense`. -/
noncomputable def tensorBasis (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) : HilbertBasis (ι × κ) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mk (orthonormal_tprodL2 b c) <| by
    rw [range_tprodL2_basis b c]
    exact (tensor_span_dense b.dense_span c.dense_span).ge

@[simp]
theorem coe_tensorBasis (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    ⇑(tensorBasis b c) = fun p : ι × κ => tprodL2 (b p.1) (c p.2) :=
  HilbertBasis.coe_mk _ _

end TensorBasis

/-! ## The transport -/

section Transport

variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite μ'] [SigmaFinite ν']

/-- **Existence of the tensor transport (item 6).**  Per-factor isometric equivalences induce
an isometric equivalence of the product `L²` spaces acting on elementary tensors factorwise.

The proof takes Hilbert bases `b, c` of the two source factors, forms the tensor Hilbert bases
of source and target (the target's factor bases being the `A`- and `B`-images of `b` and `c`),
and takes the composite `repr` then `repr.symm`.  That composite sends basis tensor to basis
tensor; the identity is upgraded from basis tensors to all tensors one factor at a time, using
that continuous linear maps agreeing on a total set agree. -/
theorem exists_tensorTransport
    (A : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ') (B : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν') :
    ∃ T : Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ'.prod ν'),
      ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), T (tprodL2 f g) = tprodL2 (A f) (B g) := by
  classical
  obtain ⟨w₁, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨w₂, c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  set bs := tensorBasis b c with hbs
  set bt := tensorBasis (hbMap b A) (hbMap c B) with hbt
  set T : Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ'.prod ν') := bs.repr.trans bt.repr.symm with hT
  refine ⟨T, ?_⟩
  -- `T` sends the source basis to the target basis, index by index.
  have hbasis : ∀ p : w₁ × w₂, T (bs p) = bt p := by
    intro p
    rw [hT, LinearIsometryEquiv.trans_apply, bs.repr_self,
      HilbertBasis.repr_symm_single]
  -- Step 1: the identity for an arbitrary left factor and a basis right factor.
  have hdb : Dense (↑(Submodule.span ℂ (Set.range b)) : Set (Lp ℂ 2 μ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  have hdc : Dense (↑(Submodule.span ℂ (Set.range c)) : Set (Lp ℂ 2 ν)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr c.dense_span
  have step1 : ∀ (j : w₂) (f : Lp ℂ 2 μ), T (tprodL2 f (c j)) = tprodL2 (A f) (B (c j)) := by
    intro j
    have key :
        (T.toLinearIsometry.toContinuousLinearMap).comp (tprodL2LeftCLM (c j))
          = (tprodL2LeftCLM (B (c j))).comp A.toLinearIsometry.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on hdb ?_
      rintro x ⟨i, rfl⟩
      have h := hbasis (i, j)
      rw [hbs, hbt, coe_tensorBasis, coe_tensorBasis] at h
      simpa [hbMap_apply] using h
    intro f
    exact congrFun (congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ'.prod ν') => (S : _ → _)) key) f
  -- Step 2: upgrade the right factor.
  intro f g
  have key :
      (T.toLinearIsometry.toContinuousLinearMap).comp (tprodL2RightCLM f)
        = (tprodL2RightCLM (A f)).comp B.toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on hdc ?_
    rintro y ⟨j, rfl⟩
    simpa using step1 j f
  exact congrFun
    (congrArg (fun S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ'.prod ν') => (S : _ → _)) key) g

/-- **The tensor transport (item 6).** The isometric equivalence
`L²(μ × ν) ≃ₗᵢ L²(μ' × ν')` induced by per-factor isometric equivalences.  Characterized by
`tensorTransportₗᵢ_tprodL2`. -/
noncomputable def tensorTransportₗᵢ
    (A : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ') (B : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν') :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ'.prod ν') :=
  (exists_tensorTransport A B).choose

/-- **The defining equation of the tensor transport.** -/
theorem tensorTransportₗᵢ_tprodL2
    (A : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ') (B : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν')
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    tensorTransportₗᵢ A B (tprodL2 f g) = tprodL2 (A f) (B g) :=
  (exists_tensorTransport A B).choose_spec f g

/-- The transport is an isometry (automatic from its type; recorded for convenience). -/
theorem norm_tensorTransportₗᵢ
    (A : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ') (B : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν')
    (F : Lp ℂ 2 (μ.prod ν)) :
    ‖tensorTransportₗᵢ A B F‖ = ‖F‖ :=
  (tensorTransportₗᵢ A B).norm_map F

/-- **Uniqueness.** Any continuous linear map acting factorwise on elementary tensors *is* the
transport.  Together with `tensorTransportₗᵢ_tprodL2` this pins the construction down, so
downstream users never need to know which Hilbert bases were chosen. -/
theorem eq_tensorTransportₗᵢ_of_tprodL2
    (A : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ') (B : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν')
    {T : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ'.prod ν')}
    (h : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν), T (tprodL2 f g) = tprodL2 (A f) (B g)) :
    T = (tensorTransportₗᵢ A B).toLinearIsometry.toContinuousLinearMap :=
  ext_of_tprodL2 fun f g => by rw [h f g]; exact (tensorTransportₗᵢ_tprodL2 A B f g).symm

end Transport

end CylinderFourier.Internal.TensorTransport
