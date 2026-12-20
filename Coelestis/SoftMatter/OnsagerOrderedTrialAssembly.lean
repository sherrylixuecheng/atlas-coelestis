import Coelestis.SoftMatter.OnsagerTrialFreeEnergy

/-!
# PS-13 · Ordered quadrupolar trial at the explicit concentration threshold

This assembly packages the existing normalized quadrupolar density and its exact
second-virial comparison.  Above the explicit concentration threshold the trial
is strictly anisotropic, admissible, and has lower free energy than isotropy.
The ordered minimizer and the first-order coexistence jump remain outside this
finite trial comparison.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Above the explicit threshold, the quadrupolar trial is a normalized
positive anisotropic density and beats the isotropic free energy. -/
theorem onsager_ordered_trial_assembly (c L D : ℝ)
    (hc : 32 < c * (Real.pi * L ^ 2 * D)) :
    (∀ x : ℝ, 0 < onsagerQuadrupoleTrial x) ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2) = 1 ∧
    (∃ x : ℝ, onsagerQuadrupoleTrial x ≠ 1) ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2) +
        c / 2 * onsagerQuadrupolePairVolume L D <
      c / 2 * (Real.pi * L ^ 2 * D / 2) := by
  have htrial := onsager_quadrupole_trial_beats_isotropy
    (c * (Real.pi * L ^ 2 * D) / 160) (by linarith)
  have hfree := onsager_trial_free_energy_lt c L D hc
  refine ⟨htrial.1, htrial.2.1, ?_, hfree⟩
  refine ⟨0, ?_⟩
  norm_num [onsagerQuadrupoleTrial, onsagerTrialQuadrupole]

end Coelestis.SoftMatter
