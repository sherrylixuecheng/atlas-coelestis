import Mathlib
import CoelestisStatements.QuantumFieldTheory.CasimirModeCutoffSubtraction

/-!
# QF-26 · From the transverse frequency integral to the subtracted plate energy

For positive cutoff ε and normal-mode spacing Δ, the separated radial
frequency integral starts at Δs. Taking its upper cutoff to infinity yields
the transverse branch weight in the mode subtraction. Apply that identity
both to discrete normal indices and the continuum density in the same
normal coordinate. Their difference has the electromagnetic limit.
The two-polarization oscillator spectrum is the starting point.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The regulated radial frequency contribution at a single longitudinal index. -/
noncomputable def plateTransverseEnergy (ε Δ s : ℝ) : ℝ :=
  ∫ ω in Ioi (Δ*s), ω^2 * Real.exp (-ε*ω)

theorem plate_transverse_energy_weight (ε Δ s : ℝ) (hε : 0 < ε)
    (hΔ : 0 < Δ) (hs : 0 ≤ s) :
    plateTransverseEnergy ε Δ s = (ε⁻¹)^3 * plateCutoffWeight (ε*Δ) s := by
  sorry

/-- The discrete transverse energies minus the bulk transverse energy give the
cutoff mode energy in the same normalization. -/
noncomputable def plateTransverseRelativeEnergy (ℏ c A a ε : ℝ) : ℝ :=
  let Δ := Real.pi / a
  ℏ * c * A / (2 * Real.pi) *
    ((∑' n : ℕ, plateTransverseEnergy ε Δ n) - plateTransverseEnergy ε Δ 0 / 2 -
      ∫ s in Ioi 0, plateTransverseEnergy ε Δ s)

theorem plate_transverse_regulator_limit (ℏ c A a : ℝ) (ha : 0 < a) :
    Tendsto (plateTransverseRelativeEnergy ℏ c A a) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 * ℏ * c * A / (720 * a^3))) := by
  sorry

end Coelestis.QuantumFieldTheory
