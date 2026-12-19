import AnalysisBase.HarmonicAnalysis.Cylinder.Type
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.CountLp

/-!
# The position (torus) factor of the cylinder Plancherel isometry

Layer 3, blueprint item 11: the **position half** of the mixed cylinder Fourier transform, on
the mass-1 Haar torus `UnitAddTorus (Fin d)` with **no velocity variable present**.  Everything
here is `d`-dimensional torus Fourier theory; the velocity factor is
`AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.VelocityFactor` and the two are combined in
`...Plancherel.TensorAssembly`.

## Two shapes of the same isometry

`UnitAddTorus.mFourierBasis` is an orthonormal Hilbert basis of `L²(T^d)` for mass-1 Haar
measure, so its `repr` is already an isometric equivalence with **constant `1`**:

* `torusFourierSeriesₗᵢ d : Lp ℂ 2 (torusMeasure d) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ => ℂ) 2`
  — the *blueprint-literal* item-11 shape, landing in the discrete little-`ℓ²` space.
* `torusReprₗᵢ d : Lp ℂ 2 (torusMeasure d) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ))`
  — the **working** shape, landing in the measure-theoretic `L²` of counting measure.

**Disclosed divergence from the blueprint.**  Blueprint item 11 asks literally for the `lp 2`
target.  The downstream tensor assembly (item 13) consumes a *measure-theoretic* `Lp` on each
factor, because the coefficient space `CylinderFourier.CoeffL2` is an `Lp` over the product
measure `count ⊗ volume`.  So `torusReprₗᵢ` — the `lp`-shape post-composed with the
`ℓ²`/`L²(count)` bridge `CylinderFourier.Internal.CountLp.countLpₗᵢ`, itself a Mathlib gap at
`v4.29.1` — is what item 13 actually uses.  Both shapes are exported, and
`torusReprₗᵢ_eq_trans` records that they differ only by that bridge, so nothing is hidden.

## Normalization

Mass-1 Haar throughout (blueprint fork `F0`, resolved `F0-native`).  Consequently the position
Plancherel constant is exactly `1`:
`tsum_sq_norm_mFourierCoeff : ∑' k, ‖mFourierCoeff f k‖ ^ 2 = ‖f‖ ^ 2`, with no `(2π)^d`.
The source `.tex` integrates over the box `Q_d = [0, 2π)^d` instead; that discrepancy is
recorded in `AnalysisBase.HarmonicAnalysis.Cylinder.Type` and reconciled downstream as a
derived scalar identity (blueprint item 24), never as a rescaled measure.

## Main declarations

* `torusFourierSeriesₗᵢ` / `torusReprₗᵢ` — the two shapes, and `torusReprₗᵢ_eq_trans`.
* `torusFourierSeriesₗᵢ_apply_apply` / `torusReprₗᵢ_apply_apply` — the coefficient equation:
  the `k`-th entry is `UnitAddTorus.mFourierCoeff f k`.
* `hasSum_torusFourierSeriesₗᵢ_symm` / `hasSum_torusReprₗᵢ_symm` — the synthesis (inverse)
  direction, as a `HasSum` over the Fourier modes `UnitAddTorus.mFourierLp 2 k`.
* `norm_torusFourierSeriesₗᵢ` / `norm_torusReprₗᵢ` / `tsum_sq_norm_mFourierCoeff` — Plancherel
  with constant `1`.

## Implementation note

Mathlib's mass-1 `MeasureSpace UnitAddCircle` instance is *file-local* to
`Mathlib.Analysis.Fourier.AddCircleMulti` (its global `AddCircle.measureSpace` has total mass
`T ≠ 1`); this file recovers it, and the `IsProbabilityMeasure` fact that the σ-finiteness
instances downstream need, via `open scoped CylinderFourier` from the single `scoped instance`
declared in `AnalysisBase.HarmonicAnalysis.Cylinder.Type`.
-/

namespace CylinderFourier.Plancherel.TorusFactor

open MeasureTheory
open scoped ENNReal CylinderFourier

/-! ## Item 11, blueprint-literal shape: into discrete `ℓ²` -/

/-- **Item 11 (blueprint-literal shape).**  Position Plancherel on the mass-1 Haar `d`-torus:
`L²(T^d) ≃ₗᵢ ℓ²(Z^d)`, namely `UnitAddTorus.mFourierBasis.repr`.  Isometric with constant `1`
because `mFourierBasis` is orthonormal for mass-1 Haar measure. -/
noncomputable def torusFourierSeriesₗᵢ (d : ℕ) :
    Lp ℂ 2 (torusMeasure d) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ => ℂ) 2 :=
  (UnitAddTorus.mFourierBasis (d := Fin d)).repr

/-- The coefficients of `torusFourierSeriesₗᵢ` are the multidimensional Fourier coefficients. -/
theorem torusFourierSeriesₗᵢ_apply_apply (d : ℕ) (f : Lp ℂ 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    (torusFourierSeriesₗᵢ d f : (Fin d → ℤ) → ℂ) k
      = UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k :=
  UnitAddTorus.mFourierBasis_repr f k

/-- **Synthesis, `ℓ²` shape.**  The inverse of `torusFourierSeriesₗᵢ` is the `L²`-convergent
Fourier series with the given coefficients. -/
theorem hasSum_torusFourierSeriesₗᵢ_symm (d : ℕ) (c : lp (fun _ : Fin d → ℤ => ℂ) 2) :
    HasSum (fun k : Fin d → ℤ => (c : (Fin d → ℤ) → ℂ) k • UnitAddTorus.mFourierLp 2 k)
      ((torusFourierSeriesₗᵢ d).symm c) := by
  simpa only [UnitAddTorus.coe_mFourierBasis, torusFourierSeriesₗᵢ] using!
    (UnitAddTorus.mFourierBasis (d := Fin d)).hasSum_repr_symm c

theorem norm_torusFourierSeriesₗᵢ (d : ℕ) (f : Lp ℂ 2 (torusMeasure d)) :
    ‖torusFourierSeriesₗᵢ d f‖ = ‖f‖ :=
  (torusFourierSeriesₗᵢ d).norm_map f

/-! ## Item 11, working shape: into `L²(count)` -/

/-- **Item 11 (working shape).**  Position Plancherel landing in the *measure-theoretic* `L²`
of counting measure on the frequency lattice, which is the shape the mixed tensor assembly
(blueprint item 13) consumes.  Equal to `torusFourierSeriesₗᵢ` post-composed with the
`ℓ²`/`L²(count)` bridge; see `torusReprₗᵢ_eq_trans`. -/
noncomputable def torusReprₗᵢ (d : ℕ) :
    Lp ℂ 2 (torusMeasure d) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) :=
  (torusFourierSeriesₗᵢ d).trans (Internal.CountLp.countLpₗᵢ (𝕜 := ℂ))

/-- **The disclosed divergence, as a checked equation.**  The working shape is exactly the
blueprint-literal shape followed by the `ℓ²`/`L²(count)` identification. -/
theorem torusReprₗᵢ_eq_trans (d : ℕ) :
    torusReprₗᵢ d = (torusFourierSeriesₗᵢ d).trans (Internal.CountLp.countLpₗᵢ (𝕜 := ℂ)) :=
  rfl

/-- **The item-11 coefficient equation.**  The `k`-th value of `torusReprₗᵢ d f` is the
multidimensional Fourier coefficient `∫ mFourier (-k) · f` (mass-1 Haar; no `(2π)^d`). -/
theorem torusReprₗᵢ_apply_apply (d : ℕ) (f : Lp ℂ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    ((torusReprₗᵢ d f : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ))) : (Fin d → ℤ) → ℂ) k
      = UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k := by
  rw [torusReprₗᵢ_eq_trans, LinearIsometryEquiv.trans_apply,
    Internal.CountLp.countLpₗᵢ_apply_apply, torusFourierSeriesₗᵢ_apply_apply]

/-- The inverse of `torusReprₗᵢ` factors through the `ℓ²`/`L²(count)` bridge. -/
theorem torusReprₗᵢ_symm_apply (d : ℕ)
    (a : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ))) :
    (torusReprₗᵢ d).symm a
      = (torusFourierSeriesₗᵢ d).symm ((Internal.CountLp.countLpₗᵢ (𝕜 := ℂ)).symm a) :=
  rfl

/-- **Synthesis, `L²(count)` shape.**  The inverse of `torusReprₗᵢ` is the `L²`-convergent
Fourier series with the given coefficients. -/
theorem hasSum_torusReprₗᵢ_symm (d : ℕ)
    (a : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ))) :
    HasSum
      (fun k : Fin d → ℤ => ((a : (Fin d → ℤ) → ℂ) k) • UnitAddTorus.mFourierLp 2 k)
      ((torusReprₗᵢ d).symm a) := by
  rw [torusReprₗᵢ_symm_apply]
  simpa only [Internal.CountLp.countLpₗᵢ_symm_apply_apply] using
    hasSum_torusFourierSeriesₗᵢ_symm d ((Internal.CountLp.countLpₗᵢ (𝕜 := ℂ)).symm a)

theorem norm_torusReprₗᵢ (d : ℕ) (f : Lp ℂ 2 (torusMeasure d)) :
    ‖torusReprₗᵢ d f‖ = ‖f‖ :=
  (torusReprₗᵢ d).norm_map f

/-! ## Position Plancherel, constant `1` -/

/-- **Position Plancherel with constant `1`** (blueprint fork `F0-native`).  For mass-1 Haar
measure on `T^d` the sum of squared Fourier coefficients *is* the squared `L²` norm — no
`(2π)^d` prefactor.  The source `.tex`'s box-normalized form is recovered downstream
(blueprint item 24) as a scalar identity. -/
theorem tsum_sq_norm_mFourierCoeff (d : ℕ) (f : Lp ℂ 2 (torusMeasure d)) :
    ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2
      = ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum hp (torusFourierSeriesₗᵢ d f)
  rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num] at hnorm
  simp only [Real.rpow_natCast] at hnorm
  calc ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2
      = ∑' k : Fin d → ℤ,
          ‖(torusFourierSeriesₗᵢ d f : (Fin d → ℤ) → ℂ) k‖ ^ 2 := by
        exact tsum_congr fun k => by rw [torusFourierSeriesₗᵢ_apply_apply]
    _ = ‖torusFourierSeriesₗᵢ d f‖ ^ 2 := hnorm.symm
    _ = ‖f‖ ^ 2 := by rw [norm_torusFourierSeriesₗᵢ]

end CylinderFourier.Plancherel.TorusFactor
