import CoelestisStatements.Elasticity.EshelbyWeightedConfocalKernel
import CoelestisStatements.Elasticity.EshelbyEllipsoidInteriorPotential

/-!
# EA-14 · Fixed-cutoff polynomial of the weighted confocal integral

For positive semiaxes and a fixed nonnegative lower cutoff, the absolute
integrals of the confocal moments exist. The weighted confocal expression
for density power `m` is a polynomial in the coordinate squares, of
degree at most `m + 1` in those squares. The powers `m = 1, 2` give
quartic and sextic spatial polynomials. The normalization comes from
Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, converted
to the Newtonian `1/(4π)` convention. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- The moment from a finite product of confocal reciprocal denominators. -/
noncomputable def eshelbyWeightedConfocalMoment {k : ℕ} (a : Fin 3 → ℝ)
    (j : Fin k → Fin 3) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, eshelbyConfocalWeight a s * ∏ i, (a (j i) ^ 2 + s)⁻¹

/-- The weighted confocal integral with a fixed lower cutoff. -/
noncomputable def eshelbyFixedWeightedConfocalPotential (a x : Fin 3 → ℝ)
    (m : ℕ) (t : ℝ) : ℝ :=
  (4 * ((m : ℝ) + 1))⁻¹ * ∫ s in Ioi t, eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)

/-- Confocal moments of any finite order are absolutely integrable. -/
theorem eshelby_weighted_confocal_moment_integrable {k : ℕ} (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (j : Fin k → Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun s => eshelbyConfocalWeight a s * ∏ i, (a (j i) ^ 2 + s)⁻¹) (Ioi t) := by
  sorry

/-- The fixed-cutoff integral is absolutely integrable and equals its finite confocal polynomial. -/
theorem eshelby_fixed_weighted_confocal_polynomial (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun s => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)) (Ioi t) ∧
      eshelbyFixedWeightedConfocalPotential a x m t =
        (4 * ((m : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range (m + 2),
          (((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k) *
            ∑ j : Fin k → Fin 3, (∏ i, x (j i) ^ 2) * eshelbyWeightedConfocalMoment a j t := by
  sorry

end Coelestis.Elasticity
