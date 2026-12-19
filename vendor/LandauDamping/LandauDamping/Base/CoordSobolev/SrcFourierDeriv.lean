import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv
import LandauDamping.Base.CoordSobolev.Separable

/-!
# The source-normalized velocity transform of a velocity derivative

`srcFtCLM` of `∂_{v_j} g` is `i v_j` times `srcFtCLM` of `g`:

    srcFtCLM d (∂_{e_j} g) η = i η_j · srcFtCLM d g η,

with **no hypothesis** (`g` Schwartz) and **no `2π`**.

## The arrow this file reverses

`AnalysisBase`'s `CylinderFourier.lineDerivOp_srcFtCLM` (`SourceNormalized/EtaDeriv.lean:236`) and
`etaDerivWord_srcFtCLM` (:273) are tex B Thm 3: the derivative is on the **frequency** side,
`∂_η^α f̂ = (−i)^{|α|} \widehat{v^α f}`. `LandauDamping.Background.calculus_deriv_fourier` and
`calculus_fourier_velocityMonomial` are the same direction. **Neither repository had the dual** —
derivative on the *velocity* side — and this file is it.

Mathlib closes the underlying gap: `SchwartzMap.fourier_lineDerivOp_eq` is
`𝓕 (∂_m f) = (2πi) • smulLeftCLM E (inner ℝ · m) (𝓕 f)`, with no hypothesis at all.
`srcFtCLM` is Mathlib's `𝓕` composed with the `(2π)⁻¹`-dilation of the frequency, and the
dilation contributes exactly `(2π)⁻¹`, so the constant is `(2πi)·(2π)⁻¹ = i` — the **mirror image**
of the `−i` that `lineDerivOp_srcFtCLM` derives, and `smulLeftCLM_inner_single_twoPiInv` below is
`smulLeftCLM_inner_twoPiInv_single` (:208) with the dilation on the other side of `smulLeftCLM`.

## The `+i` is a sign surface

The companion position leg (`Base/TorusLineDeriv/Engine.lean`) produces `+i k_j`, and
`Nonlinear.dtSymbol` subtracts the two with the `t`. A flip in either leg gives `i(η + tk)` instead
of `i(η − tk)`. Both signs are checked independently against `sympy` in
`_formalization/p08_dt_carrier_bridge.blueprint.md`'s `math-check:` line.

## Layer, and why nothing here mentions `Background.srcFourier`

Everything below is stated through `AnalysisBase`'s `CylinderFourier.srcFtCLM`, which *is* the
source-normalized velocity transform, rather than through
`LandauDamping.Background.srcFourier` — because `Background.srcFourier` lives in `Gevrey/` and this
is a `Base/` module, and the two are `rfl`-equal on a Schwartz argument anyway
(`srcFtCLM_apply_eq_fourier` and `Background.srcFourier_eq_fourier` are both `rfl` against
`𝓕 · ((2π)⁻¹ • η)`). `LandauDamping.Nonlinear.srcFourier_eq_srcFtCLM`
(`Gevrey/Nonlinear/DtBridge.lean`) is that `rfl`, and it is what the assembly rewrites with.
There is deliberately no second, `srcFourier`-spelled copy of the results below: a re-spelling
nothing consumes is a drift surface.

This file is the exact mirror of `AnalysisBase`'s `EtaDeriv.lean:208–280`, and `EtaDeriv.lean` is
its natural home: it is ~40 lines of new content against 200 lines of `AnalysisBase` internals it
must re-import. Promotion candidate, and the recommendation is to land it *directly* in
`AnalysisBase` rather than promote later (same shape as `PROM-P07-polarized`).
-/

open MeasureTheory SchwartzMap LineDeriv
open scoped FourierTransform SchwartzMap CylinderFourier

namespace CylinderFourier

noncomputable section

variable {d : ℕ}

/-! ## The dilated coordinate multiplier -/

/-- **D11.** The mirror of `smulLeftCLM_inner_twoPiInv_single` (`AnalysisBase`
`SourceNormalized/EtaDeriv.lean:208`), with the `(2π)⁻¹`-dilation on the **other** side of
`smulLeftCLM`: pushing the dilation past multiplication by the coordinate functional
`ξ ↦ ⟪ξ, e_i⟫` produces the factor `(2π)⁻¹`.

Proved pointwise so that no mixed `ℝ`/`ℂ` scalar tower on `𝓢` has to be synthesized. -/
theorem smulLeftCLM_inner_single_twoPiInv (i : Fin d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE d)
        (SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) =>
            (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ) :
              EuclideanSpace ℝ (Fin d)) : ℝ)) g)
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • coordMulCLM i
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE d) g) := by
  have hu : (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  ext v
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hu, SchwartzMap.smul_apply, coordMulCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    twoPiInvCLE_apply, real_inner_smul_left, inner_single_eq_apply, smul_eq_mul]
  exact Complex.real_smul.trans (by push_cast; ring)

/-! ## The velocity derivative on the transform side -/

/-- **D12. `def:P08-field`, velocity half of the symbol.**

    srcFtCLM d (∂_{e_i} g) = i • (v_i · srcFtCLM d g),

with **no hypothesis at all** — the Schwartz statement allows none. The mirror of
`lineDerivOp_srcFtCLM` with the arrow reversed; the `(2π)`s cancel exactly, `(2πi)·(2π)⁻¹ = i`. -/
theorem srcFtCLM_lineDerivOp (i : Fin d) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    srcFtCLM d (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} g)
      = Complex.I • coordMulCLM i (srcFtCLM d g) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hscalar : (2 * (Real.pi : ℂ) * Complex.I) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
      = Complex.I := by
    push_cast
    field_simp
  calc srcFtCLM d (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} g)
      = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE d)
          (𝓕 (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} g)) :=
        srcFtCLM_eq_comp d _
    _ = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE d)
          ((2 * (Real.pi : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ) :
                EuclideanSpace ℝ (Fin d)) : ℝ)) (𝓕 g)) := by
        rw [SchwartzMap.fourier_lineDerivOp_eq g
          (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))]
    _ = (2 * (Real.pi : ℂ) * Complex.I) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (twoPiInvCLE d) (SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ) :
                EuclideanSpace ℝ (Fin d)) : ℝ)) (𝓕 g)) := map_smul _ _ _
    _ = (2 * (Real.pi : ℂ) * Complex.I) • ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) • coordMulCLM i
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvCLE d) (𝓕 g))) := by
        rw [smulLeftCLM_inner_single_twoPiInv]
    _ = Complex.I • coordMulCLM i (srcFtCLM d g) := by
        rw [smul_smul, hscalar, srcFtCLM_eq_comp]

/-- **D12a. The pointwise corollary the assembly consumes.**

    srcFtCLM d (∂_{e_i} g) η = i η_i · srcFtCLM d g η. -/
theorem srcFtCLM_lineDerivOp_apply (i : Fin d) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    srcFtCLM d (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} g) η
      = Complex.I * ((η i : ℝ) : ℂ) * srcFtCLM d g η := by
  rw [srcFtCLM_lineDerivOp, SchwartzMap.smul_apply, coordMulCLM_apply, smul_eq_mul]
  ring

/-! ## The `ℓ²`-carrier coordinate derivative spelling -/

/-- On a Schwartz function the `ℓ²`-carrier coordinate derivative `euclidCoordDerivX j` **is** the
Schwartz line derivative `∂_{e_j}`: both are `fderiv ℝ g v (EuclideanSpace.single j 1)`, the first
by `euclidCoordDerivX_eq_fderiv` (which needs only `DifferentiableAt`, supplied by
`SchwartzMap.differentiableAt`) and the second by `SchwartzMap.lineDerivOp_apply_eq_fderiv`. -/
theorem euclidCoordDerivX_schwartz (j : Fin d) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    CoordSobolev.euclidCoordDerivX j (g : EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v => (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} g) v := by
  funext v
  rw [CoordSobolev.euclidCoordDerivX_eq_fderiv j v g.differentiableAt,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

end

end CylinderFourier
