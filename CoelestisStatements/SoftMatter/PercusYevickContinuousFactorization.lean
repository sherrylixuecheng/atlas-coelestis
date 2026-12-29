import CoelestisStatements.SoftMatter.PercusYevickBaxterFactorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# PS-82 · Continuous extension of the hard-sphere Baxter factorization

Use the unit-core Wertheim–Thiele polynomial and the Baxter factor determined by the
two supplied moment equations. Writing the radial transform with the continuous
unnormalized sinc removes its wavevector-zero singularity and preserves all nonzero
values. The Baxter identity then holds also at zero by continuity. The resulting
structure factor near zero tends to the compressibility value given by the core moment.
Solving the closure and identifying the radial kernel with a spatial Fourier integral
are separate steps.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.SoftMatter

/-- The radial direct-correlation transform in a form continuous across zero wavevector. -/
noncomputable def percusYevickContinuousDirectTransform (η k : ℝ) : ℝ :=
  4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore η r * Real.sinc (k * r)

/-- The sinc form continuously extends the nonzero-wavevector transform
and takes the radial core moment at zero. -/
theorem percusYevick_continuous_direct_transform (η : ℝ) :
    Continuous (percusYevickContinuousDirectTransform η) ∧
      (∀ k : ℝ, k ≠ 0 → percusYevickContinuousDirectTransform η k =
        percusYevickDirectTransform η k) ∧
      percusYevickContinuousDirectTransform η 0 =
        4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore η r := by
  sorry

/-- Baxter's factorization extends to all real wavevectors for the continuous radial transform. -/
theorem percusYevick_continuous_baxter_factorization (η a b : ℝ) (hη : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r))
    (k : ℝ) :
    ((1 - 6 * η / Real.pi * percusYevickContinuousDirectTransform η k : ℝ) : ℂ) =
      percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k) := by
  sorry

/-- The reciprocal Baxter product approaches the hard-sphere compressibility
structure factor as the wavevector tends to zero. -/
theorem percusYevick_baxter_structure_factor_limit (η a b : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    Tendsto (fun k : ℝ =>
      (percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k))⁻¹)
      (𝓝 0) (𝓝 (((1 - η) ^ 4 / (1 + 2 * η) ^ 2 : ℝ) : ℂ)) := by
  sorry

end Coelestis.SoftMatter
