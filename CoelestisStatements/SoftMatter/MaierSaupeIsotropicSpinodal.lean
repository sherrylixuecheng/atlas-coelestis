import CoelestisStatements.SoftMatter.MaierSaupeContinuumCoexistence

/-!
# PS-14 · Isotropic spinodal in the signed uniaxial Maier–Saupe free energy

Use the molecular field x and the inverse coupling b. The angular partition
integral gives a quadratic energy coefficient b − 1/10 at the isotropic state.
At b = 1/10 the cubic coefficient is −1/105, so small positive and negative
fields have opposite energy signs. Combining the local calculation with the
continuum coexistence theorem shows that the isotropic state remains a strict
local minimum in an interval where a positive field has lower energy.

These are signed uniaxial field variations. The theorem does not classify
biaxial states or assert a kinetic lifetime for the isotropic state.
Source model: Maier and Saupe (1958), DOI 10.1515/zna-1958-0716.
Catalogue id: PS-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter Set
open scoped Topology

/-- The signed uniaxial free energy in molecular-field coordinates. -/
noncomputable def maierSaupeIsotropicEnergy (b x : ℝ) : ℝ :=
  b * x ^ 2 - Real.log (maierSaupeAngularZ x)

/-- The quadratic energy coefficient at the isotropic state. -/
theorem maierSaupe_isotropic_quadratic_limit (b : ℝ) :
    Tendsto (fun x : ℝ => maierSaupeIsotropicEnergy b x / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (b - 1 / 10)) := by
  sorry

/-- At the spinodal the leading energy term is cubic and has coefficient −1/105. -/
theorem maierSaupe_isotropic_spinodal_cubic_limit :
    Tendsto (fun x : ℝ => maierSaupeIsotropicEnergy (1 / 10) x / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 105)) := by
  sorry

/-- Local energy signs below, above and at the isotropic stability threshold. -/
theorem maierSaupe_isotropic_local_signs :
    (∀ b : ℝ, 1 / 10 < b →
      ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 0 < maierSaupeIsotropicEnergy b x) ∧
    (∀ b : ℝ, b < 1 / 10 →
      ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), maierSaupeIsotropicEnergy b x < 0) ∧
    (∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), maierSaupeIsotropicEnergy (1 / 10) x < 0) ∧
    (∀ᶠ x : ℝ in 𝓝[<] (0 : ℝ), 0 < maierSaupeIsotropicEnergy (1 / 10) x) := by
  sorry

/-- Between the spinodal and coexistence, a strict local isotropic minimum has a lower-energy competitor. -/
theorem maierSaupe_isotropic_metastability :
    ∃ bc y : ℝ, 1 / 10 < bc ∧ 0 < y ∧
      ∀ b : ℝ, 1 / 10 < b → b < bc →
        (∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
          maierSaupeIsotropicEnergy b 0 < maierSaupeIsotropicEnergy b x) ∧
        maierSaupeIsotropicEnergy b y < maierSaupeIsotropicEnergy b 0 := by
  sorry

end Coelestis.SoftMatter
