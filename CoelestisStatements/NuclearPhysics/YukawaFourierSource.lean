import CoelestisStatements.NuclearPhysics.Yukawa
import CoelestisStatements.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# NP-05 · Three-dimensional Fourier transform and weak source of the massive Yukawa kernel

For positive mass parameter `m` in units `ħ = c = 1`, the existing static scalar kernel
`g exp(−m ‖x‖)/(4π ‖x‖)` is integrable on all of Euclidean three-space. Its point value at the
origin is irrelevant to integration. The angular integral uses actual surface measure and
its uniform coordinate projection; the radial integral converges at zero and infinity.
With Mathlib's Fourier phase `exp(−2π i ⟨x,ξ⟩)`, the exact transform is
`g/(m² + 4π² ‖ξ‖²)`, including at zero frequency.

Pairing the same kernel with `(-Δ+m²) φ` on Schwartz tests gives `g φ(0)`. This identifies the
normalized point source throughout three-space. The result is a fixed-mass static scalar
Green function. It does not derive a relativistic scattering amplitude or internal spin terms.

Catalogue id: NP-05. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex MeasureTheory
open scoped FourierTransform Laplacian RealInnerProductSpace SchwartzMap

/-- The massive Yukawa kernel in three dimensions, including its chosen value at the origin. -/
noncomputable def yukawaKernelThree (g m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (yukawa g m ‖x‖ : ℂ)

/-- The point singularity is locally integrable and the positive mass gives integrable decay
at infinity. -/
theorem yukawa_kernel_three_integrable (g : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (yukawaKernelThree g m) := by
  sorry

/-- In Mathlib's Fourier convention the three-dimensional Yukawa transform equals the exact
static massive propagator at every frequency, including zero. -/
theorem yukawa_kernel_three_fourier (g : ℝ) {m : ℝ} (hm : 0 < m)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (yukawaKernelThree g m) ξ = ((g / (m ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  sorry

/-- The actual three-dimensional point-source equation in the weak Schwartz-test form. -/
theorem yukawa_kernel_three_weak_source (g : ℝ) {m : ℝ} (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (∫ x, yukawaKernelThree g m x * (-(Δ φ) x + (m ^ 2 : ℝ) • φ x)) = (g : ℂ) * φ 0 := by
  sorry

end Coelestis.NuclearPhysics
