import CoelestisStatements.QuantumFieldTheory.CasimirTransverseSpectrum
import CoelestisStatements.QuantumFieldTheory.DirichletPlateCasimir

/-!
# QF-26 · Pressure from the renormalized electromagnetic mode energy

Differentiate the finite interaction energy after the common exponential
cutoff has been removed. No interchange of differentiation with the
mode series or its regulator limit is used. The two-polarization answer
agrees with twice the scalar relative-determinant result in natural units.
The separated oscillator spectrum of parallel ideal conducting plates is assumed.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

noncomputable def plateInteractionPerArea (ℏ c a : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (plateTransverseRelativeEnergy ℏ c 1 a)

/-- The unit-area limit agrees with the scalar relative determinant,
counted twice with the physical units restored. -/
theorem plate_interaction_per_area (ℏ c a : ℝ) (ha : 0 < a) :
    plateInteractionPerArea ℏ c a = -Real.pi^2 * ℏ * c / (720 * a^3) ∧
    plateInteractionPerArea ℏ c a = 2 * ℏ * c * dirichletPlateEnergy a := by
  sorry

/-- The negative separation derivative gives an attractive pressure. -/
theorem plate_electromagnetic_pressure (ℏ c a : ℝ) (hh : 0 < ℏ) (hc : 0 < c) (ha : 0 < a) :
    -deriv (plateInteractionPerArea ℏ c) a = -Real.pi^2 * ℏ * c / (240 * a^4) ∧
    -deriv (plateInteractionPerArea ℏ c) a < 0 := by
  sorry

end Coelestis.QuantumFieldTheory
