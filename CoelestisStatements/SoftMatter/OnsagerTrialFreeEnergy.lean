import CoelestisStatements.SoftMatter.OnsagerSphericalQuadrupoleGain

/-!
# PS-13 · An explicit concentration above which an anisotropic trial wins

Combine the entropy bound for the density 1+P₂ with its exact spherical
pair excluded volume. The second-virial free energy per rod has coefficient
c/2 in front of the pair volume. For cπL²D > 32, this specific normalized
positive trial beats the isotropic state. This gives a concentration bound
for loss of global minimality, without locating coexistence or establishing
that the transition is first order.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Pair excluded volume in polar coordinates relative to the director. -/
noncomputable def onsagerQuadrupolePairVolume (L D : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2 *
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
          (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi)))
/-- Compare the two actual free-energy values under the supplied rod kernel. -/
theorem onsager_trial_free_energy_lt (c L D : ℝ)
    (hc : 32 < c * (Real.pi * L ^ 2 * D)) :
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2) +
      c / 2 * onsagerQuadrupolePairVolume L D < c / 2 * (Real.pi * L ^ 2 * D / 2) := by
  have hGain : (1 / 5 : ℝ) < c * (Real.pi * L ^ 2 * D) / 160 := by linarith
  obtain ⟨_, _, _, hEntropy⟩ := onsager_quadrupole_trial_beats_isotropy _ hGain
  rw [onsagerQuadrupolePairVolume, onsager_trial_pair_excluded_volume]
  have hDifference :
      c / 2 * (Real.pi * L ^ 2 * D / 2 - Real.pi * L ^ 2 * D / 80) =
        c / 2 * (Real.pi * L ^ 2 * D / 2) - c * (Real.pi * L ^ 2 * D) / 160 := by ring
  rw [hDifference]
  linarith only [hEntropy]

end Coelestis.SoftMatter
