import Mathlib

/-!
# QF-20 · Mass-shell fiber integration of a positive model measure

Push forward the product of a positive mass-square measure and a spatial
momentum measure along the positive-energy dispersion graph. Integrating
a test function gives the mass integral of the fixed-shell integrals.
A shell-dependent normalization may be included in the integrand. The
derivation of this product representation and its physical normalization
from a Wightman two-point distribution is open.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Fubini along the graph of the nonnegative relativistic energy. -/
theorem kallen_lehmann_shell_pairing
    (ρ : Measure ℝ) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ρ] [SigmaFinite ν]
    (f : (ℝ × (Fin 3 → ℝ)) → ℂ)
    (hf : AEStronglyMeasurable f
      (Measure.map (fun z : ℝ × (Fin 3 → ℝ) =>
        (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν)))
    (hi : Integrable (fun z : ℝ × (Fin 3 → ℝ) =>
      f (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν)) :
    (∫ z, f z ∂(Measure.map (fun z : ℝ × (Fin 3 → ℝ) =>
        (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν))) =
      ∫ m, ∫ p, f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ := by
  rw [integral_map (show Measurable (fun z : ℝ × (Fin 3 → ℝ) =>
    (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) by fun_prop).aemeasurable hf]
  exact integral_prod _ hi

end Coelestis.QuantumFieldTheory
