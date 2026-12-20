import Coelestis.CondensedMatter.BetheAnsatzEigenvector
namespace Coelestis.CondensedMatter
set_option autoImplicit false
/-- Scattering-form Bethe equations directly supply the periodic eigenvector identity. -/
theorem bethe_periodic_eigenvector_from_scattering_equations {m : ℕ} (L : ℕ) (J : ℝ)
    (z : Fin (m + 1) → ℂ) (hz : ∀ i, z i ≠ 0)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0)
    (hBethe : betheEquations L z) (s : Fin L → Bool) :
    xxxPeriodicExchange (finRotate L) J
        (xxxSectorState (betheBulkWave z (betheScatteringAmplitude z))) s =
      (J : ℂ) / 2 * (∑ j, (z j + (z j)⁻¹ - 2)) *
        xxxSectorState (betheBulkWave z (betheScatteringAmplitude z)) s := by
  exact bethe_ansatz_periodic_eigenvector_of_bethe_equations L J z hz hN hBethe s
end Coelestis.CondensedMatter
