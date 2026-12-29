import CoelestisStatements.Elasticity.HertzCompressionEnergy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-71 · Compression time of a supplied conservative Hertz trajectory

The dimensionless time integral has an integrable endpoint because its kernel
is dominated by the inverse square root of the remaining compression. Along
a supplied incoming branch, energy conservation fixes the speed as a function
of the approach. Composing the time integral with the normalized approach
and differentiating yields the elapsed time up to the supplied turning point.
This result treats the compressing branch. Existence of the trajectory,
restitution, and dissipation are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open ContinuumMechanics.Contact
open scoped Interval

namespace Coelestis.Elasticity

/-- Inverse dimensionless speed on the compression branch. -/
noncomputable def hertzCompressionTimeKernel (u : ℝ) : ℝ :=
  (Real.sqrt (1 - u ^ (5 / 2 : ℝ)))⁻¹

/-- The time kernel is integrable all the way to the turning point. -/
theorem hertz_compression_time_kernel_integrable :
    IntervalIntegrable hertzCompressionTimeKernel volume 0 1 := by
  sorry

/-- Integrating a supplied normalized incoming branch gives the universal
dimensionless compression time. -/
theorem hertz_normalized_compression_time (rate T : ℝ) (z : ℝ → ℝ) (hT : 0 < T)
    (hCont : ContinuousOn z (Icc 0 T))
    (hStart : z 0 = 0) (hTurn : z T = 1)
    (hBranch : ∀ t ∈ Ioo 0 T, z t ∈ Ico 0 1)
    (hDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt z
      (rate * Real.sqrt (1 - z t ^ (5 / 2 : ℝ))) t) :
    rate * T = ∫ u in (0 : ℝ)..1, hertzCompressionTimeKernel u := by
  sorry

/-- For a positive-speed, conservative incoming Hertz trajectory, the time
to the prescribed turning point is the approach/speed scale times the
universal dimensionless integral. -/
theorem hertz_compression_time (R E M T : ℝ) (δ v : ℝ → ℝ)
    (hR : 0 < R) (hE : 0 < E) (hM : 0 < M) (hT : 0 < T)
    (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ t)) / M) t)
    (hStart : δ 0 = 0) (hSpeed : 0 < v 0) (hTurn : v T = 0) (hIndent : 0 < δ T)
    (hBranch : ∀ t ∈ Ioo 0 T, δ t ∈ Ico 0 (δ T) ∧ 0 ≤ v t) :
    T = (δ T / v 0) * ∫ u in (0 : ℝ)..1, hertzCompressionTimeKernel u := by
  sorry

end Coelestis.Elasticity
