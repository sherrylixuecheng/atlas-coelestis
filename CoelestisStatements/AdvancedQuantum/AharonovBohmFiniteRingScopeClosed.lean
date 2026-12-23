import CoelestisStatements.AdvancedQuantum.MagneticFluxResolvent

/-!
# QA-65 · Finite-radius ring spectrum is periodic in the flux quantum (part of QA-11)

For the fixed-radius magnetic ring, the Fourier-mode energies are indexed by
integers.  Shifting the dimensionless flux by an integer only relabels those
modes, so the range of the diagonal spectrum is unchanged.  This is a
finite-ring spectral statement.  It does not assert a continuum operator
theorem, a resolvent-domain identification beyond the existing ring result,
or any planar scattering statement.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The fixed-radius ring spectrum is invariant under an integer flux shift. -/
theorem abRingEnergy_integer_shift_range (flux : ℝ) (k : ℤ) :
    Set.range (abRingEnergy (flux + k)) = Set.range (abRingEnergy flux) := by
  sorry

end Coelestis.AdvancedQuantum
