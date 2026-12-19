import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TensorTransport
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.TorusFactor
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.VelocityFactor

/-!
# The mixed cylinder Plancherel isometry, assembled from its two factors

Layer 3, blueprint item 13 — **the crux** of the cylinder-Fourier foundation.  The position
factor (`...Plancherel.TorusFactor.torusReprₗᵢ`, blueprint item 11) and the velocity factor
(`...Plancherel.VelocityFactor.velocityFtₗᵢ`, blueprint item 12) are combined into a single
isometric equivalence

`tensorₗᵢ d n : CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n`

between `L²(T^d × R^n, Haar ⊗ Lebesgue)` and `ℓ²_k L²_η = L²((Fin d → ℤ) × R^n, count ⊗ Leb)`,
for **arbitrary and independent** `d` and `n`.

## The Plancherel constant is `1` for every `(d, n)`

Under the human-approved native-unitary convention (blueprint forks `F0`/`F1`, resolved
`F0-native`/`F1-A`, 2026-07-24) both factors are already unitary — `UnitAddTorus.mFourierBasis`
is orthonormal for *mass-1* Haar measure, and `MeasureTheory.Lp.fourierTransformₗᵢ` is
Mathlib's unitary `L²`-Plancherel operator — so their tensor product is unitary too:
`norm_tensorₗᵢ : ‖tensorₗᵢ d n F‖ = ‖F‖`, with **no constant and no rescaled measure anywhere**.

The source `.tex`'s balanced constant `(2π)^{n-d}` (which arises from integrating position over
the box `Q_d = [0, 2π)^d` of mass `(2π)^d` instead of mass-1 Haar) is therefore **not** present
in this isometry.  It is deferred to blueprint item 24, `plancherel_sourceNormalized`, where it
becomes a *derived scalar identity* relating the unitary coefficients to the source-normalized
ones — never a measure rescaling, and never a non-unit isometry constant.  This is precisely the
design decision that makes the `(d, n)`-generic isometry no harder than the `n = d` diagonal
case of the earlier development.

## Construction, and why the equations below are the whole API

`tensorₗᵢ` is a single instantiation of the generic product-`L²` tensor transport
`CylinderFourier.Internal.TensorTransport.tensorTransportₗᵢ` (blueprint item 6), which is built by
promoting elementary tensors of Hilbert bases to a Hilbert basis of the product `L²`
(`ProductL2TensorDensity.tensor_span_dense`) and transporting.  Because that construction picks
Hilbert bases via `exists_hilbertBasis`, `tensorₗᵢ` is **opaque**: it must never be reasoned
about by unfolding.  Everything downstream goes through

* `tensorₗᵢ_tprodL2` — the defining equation on elementary tensors,
* `eq_tensorₗᵢ_of_tprodL2` — uniqueness: any continuous linear map with that equation *is*
  `tensorₗᵢ`, so the choice of bases is invisible,

together with `tensorₗᵢ_symm_tprodL2` and `norm_tensorₗᵢ`.

### Usage note: one instance path, by construction

`tensorₗᵢ` is typed `CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n`, i.e. through the *named* product
measures `cylinderMeasure`/`coeffMeasure`, whereas `tprodL2` computes its own product measure
from the two factors.  The two agree by `rfl`.  This used to admit a second, independently
synthesized (but definitionally equal) `SigmaFinite`/`SFinite` instance path whenever the
`MeasureSpace UnitAddCircle` instance was re-declared per-file; `cylinderMeasure` is now built
from the instance-free `torusMeasure` and the convention instance itself is declared exactly
once, `scoped` under `CylinderFourier` (see `Cylinder.Type`'s "Implementation notes"), so there
is only one instance path and `rw [tensorₗᵢ_tprodL2]` closes goals without a trailing `rfl`.

## Main declarations

* `tensorₗᵢ` (item 13) — the mixed Plancherel isometry.
* `tensorₗᵢ_tprodL2`, `tensorₗᵢ_symm_tprodL2` — defining equations, both directions.
* `coeFn_tensorₗᵢ_tprodL2` — the pointwise coefficient formula **on elementary tensors**:
  `(k, η) ↦ mFourierCoeff f k * (velocity transform of g at η)`.
* `eq_tensorₗᵢ_of_tprodL2` — uniqueness.
* `norm_tensorₗᵢ`, `inner_tensorₗᵢ` — unitarity, constant `1`.

## Scope note

The pointwise coefficient equation for a *general* `f : CylinderL2 d n` (as opposed to an
elementary tensor) is blueprint item 14 and is **not** in this module.
-/

namespace CylinderFourier.Plancherel.TensorAssembly

open MeasureTheory ProductL2TensorDensity
open scoped InnerProductSpace CylinderFourier

variable (d n : ℕ)

/-! ## Item 13 — the mixed Plancherel isometry -/

/-- **Item 13 (the crux).**  The mixed cylinder Plancherel isometry
`L²(T^d × R^n) ≃ₗᵢ[ℂ] ℓ²_k L²_η`, obtained by tensoring the position Fourier representation
(item 11) with the velocity Fourier transform (item 12) through the generic product-`L²`
transport (item 6).

**Plancherel constant `1` for every `(d, n)`** — see `norm_tensorₗᵢ` and the module docstring.
The source `.tex`'s `(2π)^{n-d}` is a derived scalar identity (blueprint item 24), not part of
this isometry.

Opaque by construction: reason about it only via `tensorₗᵢ_tprodL2` and
`eq_tensorₗᵢ_of_tprodL2`. -/
noncomputable def tensorₗᵢ (d n : ℕ) : CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n :=
  Internal.TensorTransport.tensorTransportₗᵢ (TorusFactor.torusReprₗᵢ d)
    (VelocityFactor.velocityFtₗᵢ n)

/-- **The defining equation of item 13.**  On an elementary tensor `f ⊗ g` the mixed transform
acts factorwise: position by `torusReprₗᵢ` (item 11), velocity by `velocityFtₗᵢ` (item 12). -/
theorem tensorₗᵢ_tprodL2 (f : Lp ℂ 2 (torusMeasure d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    tensorₗᵢ d n (tprodL2 f g)
      = tprodL2 (TorusFactor.torusReprₗᵢ d f) (VelocityFactor.velocityFtₗᵢ n g) :=
  Internal.TensorTransport.tensorTransportₗᵢ_tprodL2 _ _ f g

/-- **The defining equation of the inverse.**  Synthesis is factorwise too: the inverse of the
mixed transform of an elementary coefficient tensor is the tensor of the two factor inverses
(Fourier series in position by `hasSum_torusReprₗᵢ_symm`, inverse Fourier transform in
velocity). -/
theorem tensorₗᵢ_symm_tprodL2 (a : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)))
    (b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (tensorₗᵢ d n).symm (tprodL2 a b)
      = tprodL2 ((TorusFactor.torusReprₗᵢ d).symm a) ((VelocityFactor.velocityFtₗᵢ n).symm b) := by
  have h := tensorₗᵢ_tprodL2 d n ((TorusFactor.torusReprₗᵢ d).symm a)
    ((VelocityFactor.velocityFtₗᵢ n).symm b)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h]
  exact (tensorₗᵢ d n).symm_apply_apply _

/-- **The coefficient formula on elementary tensors.**  For `f ⊗ g` the mixed coefficient at
`(k, η)` is the product of the position Fourier coefficient `mFourierCoeff f k` (mass-1 Haar,
no `(2π)^d`) and the velocity Fourier transform of `g` at `η`.

This is *not* blueprint item 14: it is the elementary-tensor case only, which is all that item
13 provides.  Item 14 upgrades it to a general `f : CylinderL2 d n`. -/
theorem coeFn_tensorₗᵢ_tprodL2 (f : Lp ℂ 2 (torusMeasure d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((tensorₗᵢ d n (tprodL2 f g) : CoeffL2 d n) : CoeffIndex d n → ℂ)
      =ᵐ[coeffMeasure d n] fun p =>
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) p.1
          * (VelocityFactor.velocityFtₗᵢ n g : EuclideanSpace ℝ (Fin n) → ℂ) p.2 := by
  rw [tensorₗᵢ_tprodL2]
  refine (coeFn_tprodL2 (TorusFactor.torusReprₗᵢ d f)
    (VelocityFactor.velocityFtₗᵢ n g)).trans (Filter.EventuallyEq.of_eq ?_)
  funext p
  rw [TorusFactor.torusReprₗᵢ_apply_apply]

/-- **Uniqueness (item 13).**  Any continuous linear map that acts factorwise on elementary
tensors *is* `tensorₗᵢ`.  Together with `tensorₗᵢ_tprodL2` this pins the isometry down
completely, so no downstream statement depends on the Hilbert bases chosen inside the generic
transport. -/
theorem eq_tensorₗᵢ_of_tprodL2 {T : CylinderL2 d n →L[ℂ] CoeffL2 d n}
    (h : ∀ (f : Lp ℂ 2 (torusMeasure d))
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      T (tprodL2 f g)
        = tprodL2 (TorusFactor.torusReprₗᵢ d f) (VelocityFactor.velocityFtₗᵢ n g)) :
    T = (tensorₗᵢ d n).toLinearIsometry.toContinuousLinearMap :=
  Internal.TensorTransport.eq_tensorTransportₗᵢ_of_tprodL2 _ _ h

/-! ## Unitarity: Plancherel constant `1` -/

/-- **Mixed Plancherel, constant `1` for every `(d, n)`** (blueprint forks `F0-native`/`F1-A`).
No `(2π)^{n-d}`: that factor is the derived scalar identity of blueprint item 24. -/
theorem norm_tensorₗᵢ (F : CylinderL2 d n) : ‖tensorₗᵢ d n F‖ = ‖F‖ :=
  (tensorₗᵢ d n).norm_map F

/-- The mixed transform preserves inner products (equivalent to `norm_tensorₗᵢ`; the polarized
form the multiplier layer consumes). -/
theorem inner_tensorₗᵢ (F G : CylinderL2 d n) :
    ⟪tensorₗᵢ d n F, tensorₗᵢ d n G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (tensorₗᵢ d n).inner_map_map F G

end CylinderFourier.Plancherel.TensorAssembly
