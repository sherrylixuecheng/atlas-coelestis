import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Occupation localization for the Lieb–Oxford bound (DF-07)

At a fixed center and radius, the local pair contribution is half the expected
factorial second moment of the particle count. After subtracting half the squared
mean, two lower bounds follow from variance and from nonnegativity of the pair
count. With a cubic-in-radius majorant for the mean, their minimum has an explicit
integral against the inverse-fifth-power radius weight. The Coulomb ball-overlap
representation and the maximal-function estimate are separate continuum steps.
-/

namespace Coelestis.DFT

open MeasureTheory Set
open scoped Real

set_option autoImplicit false

/-- The local indirect pair contribution when the occupation of a region is the
random natural number `n` on a probability space. -/
noncomputable def localIndirectPair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : Ω → ℕ) : ℝ :=
  ((∫ ω, (n ω : ℝ) * ((n ω : ℝ) - 1) ∂μ) - (∫ ω, (n ω : ℝ) ∂μ) ^ 2) / 2

/-- The variance and pair-count estimates hold simultaneously for any joint law. -/
theorem localIndirectPair_ge_neg_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : Ω → ℕ)
    (hmean : Integrable (fun ω ↦ (n ω : ℝ)) μ)
    (hsq : Integrable (fun ω ↦ (n ω : ℝ) ^ 2) μ) :
    -(min (∫ ω, (n ω : ℝ) ∂μ) ((∫ ω, (n ω : ℝ) ∂μ) ^ 2)) / 2 ≤
      localIndirectPair μ n := by
  sorry

/-- Radius envelope after multiplying the minimum of `a r³` and `(a r³)²`
by the inverse-fifth-power weight, for positive radii. -/
noncomputable def liebOxfordRadiusEnvelope (a r : ℝ) : ℝ :=
  min (a ^ 2 * r) (a / r ^ 2)

/-- The cutoff `r = a⁻¹ᐟ³` gives the density exponent `4/3`. -/
theorem integral_liebOxfordRadiusEnvelope {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (liebOxfordRadiusEnvelope a) (Ioi (0 : ℝ)) ∧
      (∫ r in Ioi (0 : ℝ), liebOxfordRadiusEnvelope a r) =
        (3 / 2 : ℝ) * a ^ (4 / 3 : ℝ) := by
  sorry

/-- Integrating the localized indirect contribution over the radii at one fixed
center. The cubic upper bound on the mean occupation is the input supplied by a
ball-average majorant in the continuum application. -/
theorem localIndirectPair_radius_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℝ → Ω → ℕ) {a : ℝ}
    (ha : 0 ≤ a)
    (hmean : ∀ r > 0, Integrable (fun ω ↦ (n r ω : ℝ)) μ)
    (hsq : ∀ r > 0, Integrable (fun ω ↦ (n r ω : ℝ) ^ 2) μ)
    (hball : ∀ r > 0, (∫ ω, (n r ω : ℝ) ∂μ) ≤ a * r ^ 3)
    (henergy : IntegrableOn (fun r ↦ localIndirectPair μ (n r) / r ^ 5) (Ioi 0)) :
    -(3 / 4 : ℝ) * a ^ (4 / 3 : ℝ) ≤
      ∫ r in Ioi (0 : ℝ), localIndirectPair μ (n r) / r ^ 5 := by
  sorry

end Coelestis.DFT
