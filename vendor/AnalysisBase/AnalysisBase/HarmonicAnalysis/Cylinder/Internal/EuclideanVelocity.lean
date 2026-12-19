import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Internal bridge: coordinate velocity space ↔ `EuclideanSpace`

**Internal implementation detail.**  Nothing in this file belongs to the public surface of the
cylinder-Fourier foundation; the public velocity space is *always*
`EuclideanSpace ℝ (Fin n)` (blueprint item 1).  This module records the single measurable
identification with the bare coordinate space `Fin n → ℝ` that the source-normalized
statements need, together with the fact that it is measure preserving.

The point of the identification: `EuclideanSpace ℝ (Fin n)` carries Mathlib's
`InnerProductSpace`/`FiniteDimensional` instances, hence its unitary Fourier–Plancherel
transform `MeasureTheory.Lp.fourierTransformₗᵢ`, whereas the bare coordinate space
`Fin n → ℝ` (`AnalysisBase.Geometry.X n`, definitionally the same type) does not.  Since
`EuclideanSpace ℝ (Fin n)` is `WithLp 2 (Fin n → ℝ)`, the identification is the identity on
underlying functions and Mathlib's `PiLp.volume_preserving_toLp` says it preserves volume; so
no Jacobian or normalization constant is ever introduced here.

## Main declarations

* `coordToEuclidean n : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n)`
* `measurePreserving_coordToEuclidean` — it is measure preserving for `volume`/`volume`.
* `lintegral_coordToEuclidean` / `integral_coordToEuclidean` — the two transported integral
  identities (no constant).
* `lintegral_norm_sq_sub_right` / `eLpNorm_sub_right` (Phase-3 slice 5, items E1/E2) — velocity
  *translation* invariance on `EuclideanSpace ℝ (Fin n)`, an unrelated but equally elementary
  consequence of the same right-invariance of `volume`.

This file must not import any weight, multiplier, PDE or domain module (blueprint import
acyclicity risk); its only dependency is Mathlib.
-/

namespace CylinderFourier.Internal.EuclideanVelocity

open MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- **The one velocity identification.** The measurable equivalence between the bare
coordinate space `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`; on underlying functions it is the
identity (`WithLp.toLp 2`). -/
noncomputable def coordToEuclidean (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  MeasurableEquiv.toLp 2 (Fin n → ℝ)

@[simp]
theorem coordToEuclidean_apply (x : Fin n → ℝ) :
    coordToEuclidean n x = WithLp.toLp 2 x := rfl

@[simp]
theorem coordToEuclidean_symm_apply (y : EuclideanSpace ℝ (Fin n)) :
    (coordToEuclidean n).symm y = WithLp.ofLp y := rfl

@[simp]
theorem coordToEuclidean_apply_apply (x : Fin n → ℝ) (i : Fin n) :
    (coordToEuclidean n x) i = x i := rfl

/-- **Item 5.** The velocity identification is measure preserving: `volume` on `Fin n → ℝ`
(the `n`-fold product of Lebesgue measure) pushes forward to `volume` on
`EuclideanSpace ℝ (Fin n)`.  This is exactly `PiLp.volume_preserving_toLp`; no constant. -/
theorem measurePreserving_coordToEuclidean (n : ℕ) :
    MeasurePreserving (coordToEuclidean n)
      (volume : Measure (Fin n → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  PiLp.volume_preserving_toLp (Fin n)

/-- Transported `ℝ≥0∞`-valued integral: no Jacobian factor. -/
theorem lintegral_coordToEuclidean (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x : Fin n → ℝ, g (coordToEuclidean n x) = ∫⁻ y : EuclideanSpace ℝ (Fin n), g y :=
  (measurePreserving_coordToEuclidean n).lintegral_comp_emb
    (coordToEuclidean n).measurableEmbedding g

/-- Transported Bochner integral: no Jacobian factor. -/
theorem integral_coordToEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ x : Fin n → ℝ, g (coordToEuclidean n x) = ∫ y : EuclideanSpace ℝ (Fin n), g y :=
  (measurePreserving_coordToEuclidean n).integral_comp
    (coordToEuclidean n).measurableEmbedding g

/-- The inverse identification is measure preserving too. -/
theorem measurePreserving_coordToEuclidean_symm (n : ℕ) :
    MeasurePreserving (coordToEuclidean n).symm
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure (Fin n → ℝ)) :=
  (measurePreserving_coordToEuclidean n).symm (coordToEuclidean n)

/-! ## Additions for Phase-3 slice 5, group E — velocity-shift invariance

Phase-3 slice 5 items E1/E2, re-homing the two velocity-shift lemmas of
`TestProject/PDE/HarmonicAnalysis/TrilinearShiftConvolution.lean`.  Both are statements about the
**velocity-frequency variable alone** on `EuclideanSpace ℝ (Fin n)`: shifting it by a fixed vector
`c` changes neither the `L²` mass nor any `L^p` seminorm, because `volume` is
right-translation invariant.  That is the only property used, so they sit here beside the other
purely velocity-side measure facts and need no Fourier, weight or lattice input.

Both are the `EuclideanSpace` analogues of the existing one-dimensional
`Volterra.eLpNorm_comp_sub_right`; they are independent instances of the same Mathlib route, and
`HarmonicAnalysis/ConvolutionLp.lean` is not extended for them. -/

/-- **Phase-3 slice 5, item E1** (source `lintegral_norm_sq_sub_right`, **M001**).  Translation
invariance of the velocity `L²` mass, in `ℝ≥0∞` form and with **no hypothesis at all** — not even
measurability, since `∫⁻` is defined for every function:

`∫⁻ η, ‖G(η - c)‖ₑ² = ∫⁻ η, ‖G η‖ₑ²`.

Stated with `‖·‖ₑ` where the source writes `(‖·‖₊ : ℝ≥0∞)`; the two are the same `ℝ≥0∞`
(`enorm_eq_nnnorm`), and `‖·‖ₑ` is the spelling the whole `Weighted/` layer uses. -/
theorem lintegral_norm_sq_sub_right (G : EuclideanSpace ℝ (Fin n) → ℂ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖G (η - c)‖ₑ ^ 2
      = ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖G η‖ₑ ^ 2 :=
  lintegral_sub_right_eq_self (fun η => ‖G η‖ₑ ^ 2) c

/-- **Phase-3 slice 5, item E2** (source `eLpNorm_sub_right`).  Translation invariance of every
`L^p` seminorm of a velocity-frequency function, `0 ≤ p ≤ ∞`:

`‖η ↦ G(η - c)‖_{L^p} = ‖G‖_{L^p}`.

Proof: `η ↦ η - c` is measure preserving for `volume` (`measurePreserving_sub_right`, from
right invariance), and `eLpNorm` is invariant under measure-preserving precomposition. -/
theorem eLpNorm_sub_right {p : ℝ≥0∞} (G : EuclideanSpace ℝ (Fin n) → ℂ)
    (hG : AEStronglyMeasurable G volume) (c : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun η => G (η - c)) p volume = eLpNorm G p volume :=
  eLpNorm_comp_measurePreserving hG (measurePreserving_sub_right volume c)

end CylinderFourier.Internal.EuclideanVelocity
