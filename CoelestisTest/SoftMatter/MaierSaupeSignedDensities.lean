import Coelestis.SoftMatter.MaierSaupeSignedDensities

/-!
PS-14. A negative-field density is admissible and coexistence excludes negative moments.

PS-14. Isotropic density at zero field and existence of a coexisting positive moment.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.SoftMatter

example : IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity (-1)) :=
  maierSaupe_signed_gibbs_admissible (-1)

example : ∃ b : ℝ, 1 / 10 < b ∧
    (∀ f, IsMaierSaupeUniaxialDensity f → 0 ≤ maierSaupeDensityEnergy b f) ∧
    ∀ f, IsMaierSaupeUniaxialDensity f → maierSaupeDensityEnergy b f = 0 →
      0 ≤ maierSaupeDensityMoment f := by
  obtain ⟨b, _, hb, _, _, _, _, _, _, hAll, hOblate⟩ := maierSaupe_signed_density_coexistence
  refine ⟨b, hb, hAll, fun f hf he => le_of_not_gt (fun hm => ?_)⟩
  exact (hOblate f hf hm).ne' he

example : maierSaupeGibbsDensity 0 = fun _ => 1 := by
  funext u
  norm_num [maierSaupeGibbsDensity, maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]

example : ∃ b : ℝ, ∃ f : ℝ → ℝ,
    1 / 10 < b ∧ IsMaierSaupeProlateDensity f ∧
      0 < maierSaupeDensityMoment f ∧ maierSaupeDensityEnergy b f = 0 := by
  obtain ⟨b, y, hb, _, _, hq, hm, _, he, _⟩ := maierSaupe_prolate_density_coexistence
  exact ⟨b, maierSaupeGibbsDensity y, hb, hq, hm, he⟩

end Coelestis.SoftMatter
