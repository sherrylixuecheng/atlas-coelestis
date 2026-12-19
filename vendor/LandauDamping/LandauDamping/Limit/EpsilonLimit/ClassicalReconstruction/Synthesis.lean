import Mathlib
import LandauDamping.Base.FieldTrace.Field
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay

/-!
# R8 Stage 1 — the velocity-side Fourier synthesis, in this repo's convention

The `η ↦ v` half of the double Fourier inversion.  `PeriodicSynthesis` (in
`Base/FieldTrace/Field.lean`) already supplies the `k ↦ x` half — the pointwise character
`fourierMode k x = (2π)^{-d/2} e^{ik·x}` and the lattice series `inverseFourierSeries` — with the
`2π` convention pinned there as a theorem.  This module is its velocity-space companion.

## The convention, and the surprise it avoids

The repo's velocity transform is the **source-normalized** one, `ĝ(η) = ∫ g(v)e^{-i⟪v,η⟩}dv`, with
**no `2π` in the exponent**: that is what makes `Nonlinear.dtSymbol t k η j = i(η − tk)ⱼ` the symbol
of `∇_v` in profile variables, and it is what `Base/CoordSobolev/SrcFourierDeriv.lean` records
(`srcFtCLM = 𝓕 ∘ (2π)⁻¹-dilation`, so that `(2πi)·(2π)⁻¹ = i`).  Mathlib's `𝓕` carries
`e^{-2πi⟪v,η⟫}`.  Writing the inversion naively against Mathlib's `𝓕⁻` would therefore synthesize
`e^{2πi⟪η,v⟫}` and disagree with every symbol in this project by a `2π` per derivative.

So `velocitySynthesis` is **defined** by the repo character `e^{i⟪η,v⟫}` and the matching
normalization `(2π)^{-d}`, and `velocitySynthesis_eq_fourier` is the (single) bridge to Mathlib:

    velocitySynthesis g v = (2π)^{-d} · 𝓕 g (−(2π)⁻¹ • v).

The dilation is the same `(2π)⁻¹` as `srcFtCLM`'s; the extra `neg` is the difference between a
transform and an inverse transform.  Everything downstream reads the bridge, never the convention.

## What the bridge buys

Exactly the Paley–Wiener direction R8 needs: Mathlib's `Real.contDiff_fourier` turns integrability
of every velocity-polynomial moment `‖η‖ⁿ‖g η‖` into `C^∞` smoothness of the transform, and
composing with a linear dilation preserves that.  Combined with
`HasMixedGevreyDecay.integrable_fiber`, exponential decay in the frequency gives genuine smoothness
in the physical velocity variable — blueprint item 2's mechanism, with no new analysis.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace MeasureTheory PeriodicBox
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The velocity character -/

/-- The velocity character `e^{i⟪η,v⟫}` of the repo convention — **exponent `i⟪η,v⟫`, no `2π`**,
matching `PeriodicSynthesis.fourierMode`'s `e^{ik·x}` on the position side and
`Nonlinear.dtSymbol`'s `i(η − tk)` on the symbol side.

Regime: every `d`, `η` and `v`; `|velocityMode η v| = 1`, the exponential being unimodular. -/
def velocityMode (eta v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))

theorem velocityMode_def (eta v : EuclideanSpace ℝ (Fin d)) :
    velocityMode eta v = Complex.exp (Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)) :=
  rfl

/-- The velocity character is unimodular. -/
@[simp] theorem norm_velocityMode (eta v : EuclideanSpace ℝ (Fin d)) :
    ‖velocityMode eta v‖ = 1 := by
  rw [velocityMode_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The velocity character is continuous in the frequency slot, at each fixed velocity. -/
theorem continuous_velocityMode_freq (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => velocityMode eta v) := by
  have hinner : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => (⟪eta, v⟫ : ℝ)) :=
    ((innerSL ℝ).flip v).continuous
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hinner))

/-- The velocity character is continuous in the velocity slot, at each fixed frequency — the
companion of `continuous_velocityMode_freq`, and the input the *joint* `(t, x, v)`-continuity of
the reconstruction consumes (R8 Stage 2, `JointRegularity/Continuity.lean`). -/
theorem continuous_velocityMode_pos (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) => velocityMode eta v) := by
  have hinner : Continuous (fun v : EuclideanSpace ℝ (Fin d) => (⟪eta, v⟫ : ℝ)) :=
    (innerSL ℝ eta).continuous
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hinner))

/-! ## The velocity synthesis -/

/-- The normalization `(2π)^{-d}` of the velocity inversion — the reciprocal of the `2π`-free
transform's Fourier constant.  Named with its own positivity lemma rather than inlined. -/
def velocitySynthesisNormalization (d : ℕ) : ℝ := ((2 * Real.pi) ^ d)⁻¹

theorem velocitySynthesisNormalization_pos (d : ℕ) :
    0 < velocitySynthesisNormalization d := by
  rw [velocitySynthesisNormalization]
  positivity

theorem velocitySynthesisNormalization_nonneg (d : ℕ) :
    0 ≤ velocitySynthesisNormalization d :=
  (velocitySynthesisNormalization_pos d).le

/-- **The velocity-space Fourier inversion of a frequency profile**, in this repo's convention:

    (𝒮 g)(v) = (2π)^{-d} ∫_{ℝ^d} g(η) e^{i⟪η,v⟫} dη.

Regime: every `d`, `g` and `v`.  A Bochner integral, hence junk (`0`) where `g` is not integrable;
nothing here asserts convergence, which is what `HasMixedGevreyDecay.integrable_fiber` supplies. -/
def velocitySynthesis (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (velocitySynthesisNormalization d : ℂ) *
    ∫ eta : EuclideanSpace ℝ (Fin d), g eta * velocityMode eta v

theorem velocitySynthesis_def (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis g v = (velocitySynthesisNormalization d : ℂ) *
      ∫ eta : EuclideanSpace ℝ (Fin d), g eta * velocityMode eta v :=
  rfl

/-- **The convention bridge.**  The repo-normalized velocity synthesis is Mathlib's Fourier
transform at the negated `(2π)⁻¹`-dilated argument, scaled by `(2π)^{-d}`.

This is the *only* place the `2π` convention is reconciled; every regularity statement below is
proved through it, so no downstream proof can drift on the normalization.  The dilation is the one
`CylinderFourier.srcFtCLM` already uses on the forward side; the `neg` is what distinguishes an
inverse transform from a transform. -/
theorem velocitySynthesis_eq_fourier (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis g v
      = (velocitySynthesisNormalization d : ℂ) * 𝓕 g (-(((2 * Real.pi)⁻¹ : ℝ) • v)) := by
  rw [velocitySynthesis_def]
  congr 1
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hexp : (-2 * Real.pi * ⟪eta, -(((2 * Real.pi)⁻¹ : ℝ) • v)⟫ : ℝ) = (⟪eta, v⟫ : ℝ) := by
    rw [inner_neg_right, real_inner_smul_right]
    field_simp
  rw [smul_eq_mul, hexp, velocityMode_def, mul_comm Complex.I ((⟪eta, v⟫ : ℝ) : ℂ)]
  exact (mul_comm _ _)

/-! ## Item 2 — frequency decay gives velocity smoothness -/

/-- **Blueprint item 2, the mechanism.**  If every velocity-polynomial moment of the frequency
profile `g` is integrable, the velocity synthesis of `g` is `C^N` in `v`.

`Real.contDiff_fourier` is the Paley–Wiener input; the convention bridge turns it into a statement
about `velocitySynthesis`, the dilation being a continuous linear map and hence smooth.

The hypothesis is exactly what `HasMixedGevreyDecay.integrable_fiber` delivers from joint exponential
decay in `(k, η)`, at every `N` including `N = ∞`. -/
theorem contDiff_velocitySynthesis {N : ℕ∞} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ n : ℕ, (n : ℕ∞) ≤ N →
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n * ‖g eta‖) volume) :
    ContDiff ℝ (N : ℕ∞) (velocitySynthesis g) := by
  have hF : ContDiff ℝ (N : ℕ∞) (𝓕 g) := Real.contDiff_fourier hg
  have hL : ContDiff ℝ (N : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) => -(((2 * Real.pi)⁻¹ : ℝ) • v)) :=
    (contDiff_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).neg
  have hcomp : ContDiff ℝ (N : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) => 𝓕 g (-(((2 * Real.pi)⁻¹ : ℝ) • v))) := hF.comp hL
  have hfun : velocitySynthesis g
      = fun v : EuclideanSpace ℝ (Fin d) =>
          (velocitySynthesisNormalization d : ℂ) * 𝓕 g (-(((2 * Real.pi)⁻¹ : ℝ) • v)) :=
    funext (velocitySynthesis_eq_fourier g)
  rw [hfun]
  exact contDiff_const.mul hcomp

/-! ## The size of a synthesis -/

/-- The synthesis is bounded by `(2π)^{-d}` times the `L¹` mass of its frequency profile,
uniformly in `v`.  Unconditional: at a non-integrable `g` both sides are the junk value `0`. -/
theorem norm_velocitySynthesis_le (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖velocitySynthesis g v‖
      ≤ velocitySynthesisNormalization d *
          ∫ eta : EuclideanSpace ℝ (Fin d), ‖g eta‖ := by
  rw [velocitySynthesis_def, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (velocitySynthesisNormalization_nonneg d)]
  refine mul_le_mul_of_nonneg_left ?_ (velocitySynthesisNormalization_nonneg d)
  calc ‖∫ eta : EuclideanSpace ℝ (Fin d), g eta * velocityMode eta v‖
      ≤ ∫ eta : EuclideanSpace ℝ (Fin d), ‖g eta * velocityMode eta v‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ eta : EuclideanSpace ℝ (Fin d), ‖g eta‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
        dsimp only
        rw [norm_mul, norm_velocityMode, mul_one]

end

end Limit

end LandauDamping
