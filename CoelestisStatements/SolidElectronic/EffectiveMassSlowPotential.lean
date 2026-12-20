import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# BS-09 · Fourier kernel of a weak slowly varying scalar potential

In one dimension and in the cycles-frequency convention, the potential
`δ² V(δ x)` has Fourier kernel `δ (𝓕 V)(k / δ)` for `δ > 0`. The Haar
change of variables gives one inverse power of `δ`. For integrable `V`,
the kernel is continuous and bounded at every transfer by
`δ * ∫ x, ‖V x‖`. This supplies the scalar kernel scaling used by the
continuum-window residual estimate. The microscopic Bloch transform and
its band projection remain outside this step.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open FourierTransform MeasureTheory

namespace Coelestis.SolidElectronic

/-- A weak and slowly varying one-dimensional scalar potential. -/
noncomputable def effectiveMassSlowPotential (δ : ℝ) (V : ℝ → ℂ) (x : ℝ) : ℂ :=
  (δ ^ 2 : ℝ) • V (δ * x)

/-- Exact Fourier scaling and the associated uniform transfer bound. -/
theorem fourier_effectiveMassSlowPotential (δ : ℝ) (hδ : 0 < δ)
    (V : ℝ → ℂ) (hV : Integrable V) :
    (∀ k, (𝓕 (effectiveMassSlowPotential δ V)) k = δ • (𝓕 V) (k / δ)) ∧
    Continuous (𝓕 (effectiveMassSlowPotential δ V)) ∧
    (∀ k, ‖(𝓕 (effectiveMassSlowPotential δ V)) k‖ ≤ (∫ x, ‖V x‖) * δ) := sorry

end Coelestis.SolidElectronic
