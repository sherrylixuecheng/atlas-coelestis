import ContinuumMechanics.Contact.Hertz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-42 · Work and energy under a Hertz contact load

Integrating the admitted Hertz load over a nonnegative approach gives the
stored compression energy, two fifths of load times approach. For an
undamped scalar contact trajectory of positive effective mass, the
Hertz force cancels the derivative of kinetic energy. If the trajectory
starts uncompressed and reaches a supplied zero-velocity turning point,
its approach there is determined by the incoming energy. The time of
the turning point, existence of an impact trajectory, and dissipation or
wave radiation are outside this model.
-/

set_option autoImplicit false

open Set
open ContinuumMechanics.Contact

namespace Coelestis.Elasticity

/-- Stored compression energy in the conservative Hertz load law. -/
noncomputable def hertzCompressionEnergy (R E δ : ℝ) : ℝ :=
  (8 / 15 : ℝ) * E * Real.sqrt R * δ ^ (5 / 2 : ℝ)

/-- Compression energy is exactly the load work and equals two fifths of
the final load times the approach. -/
theorem hertz_compression_work (R E δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ s in (0 : ℝ)..δ, hertzLoad R E s) = hertzCompressionEnergy R E δ ∧
      hertzCompressionEnergy R E δ = (2 / 5 : ℝ) * δ * hertzLoad R E δ := by
  sorry

/-- Kinetic plus compression energy is constant along a supplied conservative
Hertz contact trajectory. -/
theorem hertz_contact_energy_conserved (R E M T : ℝ) (δ v : ℝ → ℝ) (hM : 0 < M)
    (hδ : ∀ s ∈ Icc 0 T, HasDerivAt δ (v s) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ s)) / M) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    M / 2 * (v t) ^ 2 + hertzCompressionEnergy R E (δ t) =
      M / 2 * (v 0) ^ 2 + hertzCompressionEnergy R E (δ 0) := by
  sorry

/-- At a given nonnegative turning-point approach, the incoming kinetic
energy fixes the compression reached from an initially uncompressed state. -/
theorem hertz_turning_point_approach (R E M T : ℝ) (δ v : ℝ → ℝ)
    (hR : 0 < R) (hE : 0 < E) (hM : 0 < M) (hT : 0 ≤ T)
    (hδ : ∀ s ∈ Icc 0 T, HasDerivAt δ (v s) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ s)) / M) s)
    (hInit : δ 0 = 0) (hStop : v T = 0) (hIndent : 0 ≤ δ T) :
    δ T = (15 * M * (v 0) ^ 2 / (16 * E * Real.sqrt R)) ^ (2 / 5 : ℝ) := by
  sorry

end Coelestis.Elasticity
