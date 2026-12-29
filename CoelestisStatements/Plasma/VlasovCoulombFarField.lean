import CoelestisStatements.Plasma.VlasovChargedCoulombTail
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PL-05 · Exterior Coulomb integrals and the cutoff error for compact charge

The signed charge density is Lebesgue integrable in three dimensions and
vanishes almost everywhere outside the ball of radius `S ≥ 0`. At a point
with radius `r > S`, the actual Coulomb potential and field integrals
converge absolutely. With `M = ∫ |ρ|`, they are bounded in norm by
`M/(r−S)` and `M/(r−S)²`, respectively. The kernel convention omits the
factor `1/(4π)`.

For `R ≥ 2S`, the potential-times-field flux is bounded by `8M²/r³`
on the annulus beginning at radius `R`. Joint a.e. measurability yields
a.e. measurability of the flux. The PL-93 cutoff estimate then controls
the error for a cutoff derivative bounded by `B/R`.

The statements concern a fixed signed charge density. They do not prove
a multipole expansion, identify the field as the derivative of the
potential, or establish time-dependent Vlasov–Poisson energy conservation.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- Coulomb potential of a signed spatial charge distribution. -/
noncomputable def vlasovCoulombPotentialOfDensity (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : ℝ := ∫ y, ρ y * ‖x - y‖⁻¹

/-- Coulomb field of a signed spatial charge distribution. -/
noncomputable def vlasovCoulombFieldOfDensity (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : VlasovVelocity3 := ∫ y, ρ y • vlasovCoulombKernel (x - y)

/-- Outside a ball containing the charge, the distance to its support
controls both actual Coulomb integrals without a density height bound. -/
theorem vlasov_compact_charge_exterior_coulomb (ρ : VlasovVelocity3 → ℝ) (S : ℝ)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (x : VlasovVelocity3) (hx : S < ‖x‖) :
    Integrable (fun y => ρ y * ‖x - y‖⁻¹) ∧
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
    |vlasovCoulombPotentialOfDensity ρ x| ≤ (∫ y, |ρ y|) / (‖x‖ - S) ∧
    ‖vlasovCoulombFieldOfDensity ρ x‖ ≤ (∫ y, |ρ y|) / (‖x‖ - S) ^ 2 := by
  sorry

/-- For the actual Coulomb integrals of the charge, each component of
the potential-times-field cutoff error has an explicit inverse-radius bound. -/
theorem vlasov_compact_charge_coulomb_cutoff_error (ρ D : VlasovVelocity3 → ℝ)
    (S B R : ℝ) (i : Fin 3) (hB : 0 ≤ B) (hR : 0 < R) (hRS : 2 * S ≤ R)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hD : AEStronglyMeasurable D (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hCutoff : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |D x| ≤ B / R) :
    IntegrableOn
      (fun x => D x * (vlasovCoulombPotentialOfDensity ρ x * vlasovCoulombFieldOfDensity ρ x i))
      {x | R < ‖x‖ ∧ ‖x‖ < 2 * R} ∧
    (∫ x in {x | R < ‖x‖ ∧ ‖x‖ < 2 * R},
      |D x * (vlasovCoulombPotentialOfDensity ρ x * vlasovCoulombFieldOfDensity ρ x i)|) ≤
        32 * Real.pi * Real.log 2 * (∫ y, |ρ y|) ^ 2 * B / R := by
  sorry

end Coelestis.Plasma
