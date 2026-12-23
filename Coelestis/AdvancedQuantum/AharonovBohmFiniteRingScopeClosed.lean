import Coelestis.AdvancedQuantum.MagneticFluxResolvent

/-!
# QA-65 · Integer flux periodicity of the fixed-radius magnetic-ring spectrum

For the fixed-radius magnetic ring, the Fourier-mode energies
`abRingEnergy flux n = (n - flux)²` are indexed by integers `n`. Shifting the
dimensionless flux by an integer `k` only relabels the modes, so the range of
the diagonal spectrum is unchanged. There are no further hypotheses.

Proof sketch: `abRingEnergy (flux + k) n = abRingEnergy flux (n - k)` by
`push_cast` and `ring`; the two ranges then agree via the index maps
`n ↦ n - k` and `n ↦ n + k`.

This is a finite-ring spectral statement. It does not assert a continuum
operator theorem, general scattering, or the full Aharonov–Bohm effect.
Catalogue: QA-65 (proposition QA-65.1), derived from QA-11.
-/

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
