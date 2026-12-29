import CoelestisStatements.Plasma.VlasovCoulombFieldBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# PL-05 · Charged Coulomb tails and annular cutoff errors in three dimensions

For a monopole with potential `q/r` and field `q x/r³` outside a positive
radius, the potential-times-field product is not absolutely integrable
when `q ≠ 0`. The exterior squared field is integrable and its integral is
`4πq²/R`. Polar coordinates turn these into the integrability of `1/r`
and `1/r²`, respectively.

On the transition annulus `R < r < 2R`, a flux bounded by `A/r³`
paired with a cutoff derivative bounded by `B/R` has absolute integral
at most `4π log(2) AB/R`. This spatial estimate allows a nonintegrable
flux on the whole exterior. It does not construct a Vlasov solution,
identify the far field of nonspherical charge distributions, or prove
the full Vlasov–Poisson energy identity.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Metric

namespace Coelestis.Plasma

/-- Exterior monopole potential with the coefficient of `1/r` denoted by `q`. -/
noncomputable def vlasovMonopolePotential (q : ℝ) (x : VlasovVelocity3) : ℝ :=
  q / ‖x‖

/-- Exterior monopole field in the same normalization. -/
noncomputable def vlasovMonopoleField (q : ℝ) (x : VlasovVelocity3) : VlasovVelocity3 :=
  q • vlasovCoulombKernel x

/-- A nonzero monopole violates the potential-times-field integrability
hypothesis in at least one Cartesian component, on every exterior tail. -/
theorem vlasov_charged_tail_component_not_integrable (q R : ℝ)
    (hq : q ≠ 0) (hR : 0 < R) :
    ∃ i : Fin 3, ¬ IntegrableOn
      (fun x : VlasovVelocity3 => vlasovMonopolePotential q x * vlasovMonopoleField q x i)
      {x | R < ‖x‖} := by
  sorry

/-- Although the monopole flux is not in L¹, the electric field has finite
exterior energy. The formula here is for the squared norm with no factor `1/2`. -/
theorem vlasov_monopole_exterior_field_energy (q R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x => ‖vlasovMonopoleField q x‖ ^ 2) {x | R < ‖x‖} ∧
      (∫ x in {x | R < ‖x‖}, ‖vlasovMonopoleField q x‖ ^ 2) =
        4 * Real.pi * q ^ 2 / R := by
  sorry

/-- A cutoff transition with derivative at most `B/R` gives an annular
boundary error of order `1/R` for a cubic-decay flux. -/
theorem vlasov_coulomb_annulus_cutoff_error (F D : VlasovVelocity3 → ℝ) (A B R : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (hF : AEStronglyMeasurable F (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hD : AEStronglyMeasurable D (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hFlux : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |F x| ≤ A * (‖x‖ ^ 3)⁻¹)
    (hCutoff : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |D x| ≤ B / R) :
    IntegrableOn (fun x => D x * F x) {x | R < ‖x‖ ∧ ‖x‖ < 2 * R} ∧
      (∫ x in {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}, |D x * F x|) ≤
        4 * Real.pi * Real.log 2 * (A * B) / R := by
  sorry

end Coelestis.Plasma
