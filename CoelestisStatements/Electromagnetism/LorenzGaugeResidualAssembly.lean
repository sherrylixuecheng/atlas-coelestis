import CoelestisStatements.Electromagnetism.LorenzWaveEquationReduction

/-!
# EL-07 · Smooth Lorenz gauge residuals and retarded uniqueness

On Minkowski spacetime in units with light speed one, the Lorenz condition for
the gauge-transformed potential is equivalent to the scalar wave equation
`□χ = -∂_μ A^μ`. Once one smooth correction is chosen, all smooth
corrections are obtained from it by adding a solution of the homogeneous
wave equation. For a smooth potential with past-compact divergence, the
retarded correction has causal future support, preserves the field-strength
tensor, and is unique among smooth past-compact corrections.

The proof expands the divergence using the diagonal Minkowski metric and
uses the localized scalar wave uniqueness theorem for the final support
class. The gauge condition is named for L. Lorenz, *On the identity of the
vibrations of light with electrical currents*, Phil. Mag. 34 (1867), 287–301,
doi:10.1080/14786446708639882.

Catalogue id: EL-07.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The Lorenz condition on a smoothly transformed potential holds exactly
when the gauge function solves the scalar sourced wave equation. -/
theorem lorenz_gauge_transform_iff_wave_eq {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (χ : smoothFields d ℝ) :
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) ↔
      ∀ x, (smoothWaveOperator χ : SpaceTime d → ℝ) x =
        -∑ μ, ∂_ μ (fun y => A y μ) x := by
  sorry

/-- With a fixed smooth Lorenz-gauge correction, adding a smooth residual
preserves the gauge condition exactly when its wave operator vanishes. -/
theorem lorenz_gauge_residual_iff_homogeneous {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (χ ρ : smoothFields d ℝ)
    (hχ : ∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) :
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform
      ((χ + ρ : smoothFields d ℝ) : SpaceTime d → ℝ) A y μ) x = 0) ↔
      smoothWaveOperator ρ = 0 := by
  sorry

/-- For past-compact divergence there is a unique smooth past-compact
Lorenz-gauge correction. Its support satisfies the retarded causal bound
and the correction preserves the field strength. -/
theorem lorenz_gauge_retarded_unique {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A)
    (hDiv : (causalRelation d).IsPastCompact (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x))) :
    ∃ χ : smoothFields d ℝ,
      (causalRelation d).IsPastCompact (tsupport (χ : SpaceTime d → ℝ)) ∧
      tsupport (χ : SpaceTime d → ℝ) ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) ∧
      (∀ x, (gaugeTransform (χ : SpaceTime d → ℝ) A).toFieldStrength x =
        A.toFieldStrength x) ∧
      ∀ ψ : smoothFields d ℝ,
        (causalRelation d).IsPastCompact (tsupport (ψ : SpaceTime d → ℝ)) →
        (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (ψ : SpaceTime d → ℝ) A y μ) x = 0) →
        ψ = χ := by
  sorry

end Coelestis.Electromagnetism
