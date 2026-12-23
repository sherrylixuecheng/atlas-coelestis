import CoelestisStatements.SoftMatter.MaierSaupeAngularMoments

/-!
# A continuum quadrupolar trial in the Onsager free energy (PS-13)

On the uniform polar-cosine measure, the nonnegative trial density 1 + P₂
is normalized and has mean P₂ equal to 1/5. Its entropy cost is at most 1/5
by the scalar logarithm inequality. For a supplied quadrupolar interaction
gain greater than that amount, the trial has lower energy than the isotropic
density. The gain is an input from the spherical interaction operator.
The result does not locate a coexistence threshold or prove a jump.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Quadrupole evaluated on the cosine of the polar angle. -/
noncomputable def onsagerTrialQuadrupole (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2

/-- One nonisotropic probability density, relative to uniform polar cosine. -/
noncomputable def onsagerQuadrupoleTrial (x : ℝ) : ℝ := 1 + onsagerTrialQuadrupole x

/-- The ordered trial is admissible and beats isotropy for sufficient interaction gain. -/
theorem onsager_quadrupole_trial_beats_isotropy (gain : ℝ) (hgain : 1 / 5 < gain) :
    (∀ x : ℝ, 0 < onsagerQuadrupoleTrial x) ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2) = 1 ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * onsagerTrialQuadrupole x / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2)
      - gain < 0 := by
  sorry

end Coelestis.SoftMatter
