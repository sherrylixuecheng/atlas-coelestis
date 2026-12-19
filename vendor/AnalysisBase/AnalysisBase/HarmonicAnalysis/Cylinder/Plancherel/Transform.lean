import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.TensorAssembly

/-!
# `Fcyl` — the public mixed cylinder Fourier transform

Blueprint item 14A.  Layer 3 built the mixed Plancherel isometry as
`CylinderFourier.Plancherel.TensorAssembly.tensorₗᵢ` (item 13); this module gives it its
**public name** and the transfer API that every downstream module uses:

`CylinderFourier.Fcyl d n : CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n`

for **arbitrary and independent** position dimension `d` and velocity dimension `n`.  Nothing
in this file (or anywhere in items 14–17) carries an `n = d` hypothesis.

## Why a `def` and not an `abbrev` (decision gate `D1`, resolved `D1-a`, 2026-07-25)

`Fcyl` is a plain `noncomputable def` wrapping `tensorₗᵢ`, together with the six named transfer
theorems below (`Fcyl_eq_tensorₗᵢ`, `Fcyl_tprodL2`, `Fcyl_symm_tprodL2`, `eq_Fcyl_of_tprodL2`,
`norm_Fcyl`, `inner_Fcyl`, `coeFn_Fcyl_tprodL2`).  An `abbrev` would have made item 13's lemmas
apply verbatim and saved these restatements, but it lets `tensorₗᵢ` leak into downstream goal
displays and makes `rw` depend on unfolding a reducible definition.  The `def` + restatement
route matches house style and keeps the assembly an implementation detail.

`Fcyl_eq_tensorₗᵢ` is the honest disclosure that the alias adds no mathematical content:
item 13's `tensorₗᵢ` already has *exactly* this type.

## Plancherel constant `1`, for every `(d, n)`

`norm_Fcyl : ‖Fcyl d n F‖ = ‖F‖` — no constant, no rescaled measure (blueprint forks `F0`/`F1`,
resolved `F0-native`/`F1-A`, 2026-07-24; the master item list's "faithfulness: F1 fork" note is
stale, and is hereby recorded as resolved).  The source `.tex`'s balanced `(2π)^{n-d}` is a
*derived scalar identity* downstream (blueprint item 24), never part of this isometry.

## Opacity

`Fcyl` inherits item 13's opacity: the underlying transport picks Hilbert bases via
`exists_hilbertBasis`, so it must never be reasoned about by unfolding.  The complete API is

* `Fcyl_tprodL2` — the defining equation on elementary tensors;
* `eq_Fcyl_of_tprodL2` — uniqueness, which makes the choice of bases invisible.

## Main declarations

* `Fcyl` (item 14.1) — the public mixed cylinder Fourier transform.
* `Fcyl_eq_tensorₗᵢ`, `Fcyl_tprodL2`, `Fcyl_symm_tprodL2`, `eq_Fcyl_of_tprodL2` — transfer of
  item 13's defining equations and uniqueness.
* `norm_Fcyl`, `inner_Fcyl` — unitarity (norm and polarized forms).
* `coeFn_Fcyl_tprodL2` — the pointwise coefficient formula **on elementary tensors only**.  The
  general-`F` statement is `CylinderFourier.coeffSlice_Fcyl` in
  `AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice`; it is *not* available here.
-/

namespace CylinderFourier

open MeasureTheory ProductL2TensorDensity
open scoped InnerProductSpace CylinderFourier

/-! ## Item 14.1 — the public transform -/

/-- **Item 14.1.  The mixed cylinder Fourier transform.**  The public name for the item-13
Plancherel isometry `L²(T^d × R^n) ≃ₗᵢ[ℂ] ℓ²_k L²_η`, unitary with **constant `1` for every
pair `(d, n)`** (see `norm_Fcyl`).

Opaque by construction: reason about it only through `Fcyl_tprodL2` and `eq_Fcyl_of_tprodL2`
(and, for general `F`, through `coeffSlice_Fcyl` in the `Slice` module). -/
noncomputable def Fcyl (d n : ℕ) : CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n :=
  Plancherel.TensorAssembly.tensorₗᵢ d n

/-- **Item 14.2 (disclosure).**  The public alias adds nothing: `Fcyl` *is* item 13's
`tensorₗᵢ`, by `rfl`. -/
theorem Fcyl_eq_tensorₗᵢ (d n : ℕ) : Fcyl d n = Plancherel.TensorAssembly.tensorₗᵢ d n := rfl

/-! ## Items 14.3–14.5 — defining equations and uniqueness -/

/-- **Item 14.3.  The defining equation of `Fcyl`.**  On an elementary tensor `f ⊗ g` the mixed
transform acts factorwise: position by `TorusFactor.torusReprₗᵢ` (item 11), velocity by
`VelocityFactor.velocityFtₗᵢ` (item 12). -/
theorem Fcyl_tprodL2 (d n : ℕ) (f : Lp ℂ 2 (torusMeasure d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Fcyl d n (tprodL2 f g)
      = tprodL2 (Plancherel.TorusFactor.torusReprₗᵢ d f)
          (Plancherel.VelocityFactor.velocityFtₗᵢ n g) :=
  Plancherel.TensorAssembly.tensorₗᵢ_tprodL2 d n f g

/-- **Item 14.4.  The defining equation of the inverse** (the master list's
`Fcyl_symm_apply`).  Synthesis is factorwise too: Fourier series in position, inverse Fourier
transform in velocity. -/
theorem Fcyl_symm_tprodL2 (d n : ℕ) (a : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)))
    (b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (Fcyl d n).symm (tprodL2 a b)
      = tprodL2 ((Plancherel.TorusFactor.torusReprₗᵢ d).symm a)
          ((Plancherel.VelocityFactor.velocityFtₗᵢ n).symm b) :=
  Plancherel.TensorAssembly.tensorₗᵢ_symm_tprodL2 d n a b

/-- **Item 14.5.  Uniqueness.**  Any continuous linear map acting factorwise on elementary
tensors *is* `Fcyl`.  Together with `Fcyl_tprodL2` this pins the transform down completely, so
the Hilbert bases chosen inside the generic tensor transport (item 6) are invisible to every
downstream statement. -/
theorem eq_Fcyl_of_tprodL2 {d n : ℕ} {T : CylinderL2 d n →L[ℂ] CoeffL2 d n}
    (h : ∀ (f : Lp ℂ 2 (torusMeasure d))
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      T (tprodL2 f g)
        = tprodL2 (Plancherel.TorusFactor.torusReprₗᵢ d f)
            (Plancherel.VelocityFactor.velocityFtₗᵢ n g)) :
    T = (Fcyl d n).toLinearIsometry.toContinuousLinearMap :=
  Plancherel.TensorAssembly.eq_tensorₗᵢ_of_tprodL2 d n h

/-! ## Items 14.6–14.7 — unitarity -/

/-- **Item 14.6.  Mixed Plancherel: the transform is unitary, constant `1`, for every `(d, n)`.**
No `(2π)^{n-d}`; that factor is the derived scalar identity of blueprint item 24. -/
theorem norm_Fcyl (d n : ℕ) (F : CylinderL2 d n) : ‖Fcyl d n F‖ = ‖F‖ :=
  (Fcyl d n).norm_map F

/-- **Item 14.7.  Polarized form of unitarity**: the transform preserves inner products. -/
theorem inner_Fcyl (d n : ℕ) (F G : CylinderL2 d n) :
    ⟪Fcyl d n F, Fcyl d n G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (Fcyl d n).inner_map_map F G

/-! ## Item 14.8 — the coefficient formula on elementary tensors -/

/-- **Item 14.8.  The coefficient formula on elementary tensors.**  For `f ⊗ g` the mixed
coefficient at `(k, η)` is the product of the position Fourier coefficient
`UnitAddTorus.mFourierCoeff f k` (mass-1 Haar, so no `(2π)^d`) and the velocity Fourier
transform of `g` at `η`.

This is **explicitly not** the general case: for a general `F : CylinderL2 d n` there is no
absolutely convergent double integral, and the honest answer is the two-step composition
`coeffSlice_Fcyl` proved in
`AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice` (blueprint item 14.22). -/
theorem coeFn_Fcyl_tprodL2 (d n : ℕ) (f : Lp ℂ 2 (torusMeasure d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((Fcyl d n (tprodL2 f g) : CoeffL2 d n) : CoeffIndex d n → ℂ)
      =ᵐ[coeffMeasure d n] fun p =>
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) p.1
          * (Plancherel.VelocityFactor.velocityFtₗᵢ n g : EuclideanSpace ℝ (Fin n) → ℂ) p.2 :=
  Plancherel.TensorAssembly.coeFn_tensorₗᵢ_tprodL2 d n f g

end CylinderFourier
