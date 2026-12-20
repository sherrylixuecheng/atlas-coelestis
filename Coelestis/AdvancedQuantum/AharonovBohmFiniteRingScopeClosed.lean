import CoelestisStatements.AdvancedQuantum.AharonovBohmFiniteRingScopeClosed
import Coelestis.AdvancedQuantum.MagneticFluxResolvent

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem abRingEnergy_integer_shift_range (flux : ℝ) (k : ℤ) :
    Set.range (abRingEnergy (flux + k)) = Set.range (abRingEnergy flux) := by
  have hshift (n : ℤ) :
      abRingEnergy (flux + k) n = abRingEnergy flux (n - k) := by
    simp only [abRingEnergy]
    push_cast
    ring
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n - k, (hshift n).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n + k, ?_⟩
    rw [hshift]
    simp

end Coelestis.AdvancedQuantum
