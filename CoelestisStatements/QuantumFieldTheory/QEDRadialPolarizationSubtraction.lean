import CoelestisStatements.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-!
# QF-13 · Radial subtraction of the one-loop vacuum-polarization scalar

After Euclidean rotation and Feynman parametrization, the transverse scalar
uses the radial integral of u/(u+D)² with u the squared radial momentum.
At fixed positive denominator D, subtract the same cutoff integral at the
reference scale. At zero fermion mass, the two denominators are x(1−x) and
e^{2t}x(1−x). The cutoff remainder is uniformly bounded on the parameter
interval and vanishes pointwise. Thus the subtracted radial scalar gives
the logarithm used in the existing one-loop beta proof.
The diagrammatic trace, transverse projection and overall coefficient are
inputs from the reduction to this scalar integral.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Squared-radius integral with a common UV cutoff. -/
noncomputable def qedRadialPolarization (D Λ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Λ, u / (u + D) ^ 2

/-- Logarithmic and power terms of the radial cutoff integral. -/
theorem qed_radial_polarization_eval {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedRadialPolarization D Λ =
      Real.log (Λ + D) - Real.log D + D / (Λ + D) - 1 := by
  sorry

/-- A common cutoff subtraction yields the parameter logarithm. -/
theorem qed_radial_scale_subtraction {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Tendsto (fun Λ => qedRadialPolarization w Λ -
      qedRadialPolarization (Real.exp (2 * t) * w) Λ) atTop (𝓝 (2 * t)) := by
  sorry

/-- The interior massless Feynman parameter has the required two-scale
radial subtraction. Its limit is the integrand of the one-loop correction. -/
theorem qed_massless_polarization_integrand_limit (t x : ℝ) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun Λ => x * (1 - x) *
      (qedRadialPolarization (x * (1 - x)) Λ -
       qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) Λ))
      atTop (𝓝 (x * (1 - x) * (2 * t))) := by
  sorry

/-- The subtracted radial scalar integrates to the massless polarization logarithm.
The overall transverse trace normalization is the one used by QEDVacuumPolarizationBeta. -/
theorem qed_massless_polarization_cutoff_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi ^ 2)) *
      ∫ x in Ioo (0 : ℝ) 1, x * (1 - x) *
        (qedRadialPolarization (x * (1 - x)) ((n : ℝ) + 1) -
          qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) ((n : ℝ) + 1)))
      atTop (𝓝 (qedPolarizationLog t)) := by
  sorry

end Coelestis.QuantumFieldTheory
