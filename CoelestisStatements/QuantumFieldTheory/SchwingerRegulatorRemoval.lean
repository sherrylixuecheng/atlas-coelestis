import Mathlib

/-!
# QF-03 · On-shell Pauli parameter integral at zero photon mass

The zero-photon-mass limit of the reduced Pauli integrand at every
interior Feynman parameter equals 2x. Its continuous extension has
unit integral and yields the Schwinger coefficient when multiplied by
the supplied on-shell loop prefactor. The theorem does not derive the
parameterization or the prefactor from QED, or exchange limit and integral.
-/

section

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Remove the zero-mass denominator away from its removable endpoint. -/
theorem schwinger_pauli_parameter_zero_mass (x : ℝ) (hx : x ≠ 1) :
    (2 * x * (1 - x)^2) / ((1 - x)^2 + x * 0) = 2 * x := by
  sorry

/-- The continuous endpoint extension gives the one-loop coefficient with
the on-shell normalization supplied as input. -/
theorem schwinger_pauli_zero_mass_extended_integral (α : ℝ) :
    α / (2 * Real.pi) * (∫ x in (0 : ℝ)..1, 2 * x) = α / (2 * Real.pi) := by
  sorry

end Coelestis.QuantumFieldTheory

end

/-!
# QF-03 · Removing the photon-mass regulator from the Pauli parameter integral

In the static on-shell one-loop Pauli parameter formula, a photon mass λ
gives the denominator (1-z)²m² + zλ². Integrating the inner constant
parameter leaves the weight below. It is bounded by two and converges
to 2z on the open parameter interval. The dominated-convergence
limit is Schwinger's coefficient. The loop parameter formula and
its on-shell charge normalization are inputs.
-/

section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Static Pauli parameter integrand after the inner parameter integration. -/
noncomputable def regulatedPauliWeight (m «λ» z : ℝ) : ℝ :=
  (2 * z * ((1-z)^2*m^2)) / ((1-z)^2*m^2 + z*«λ»^2)

theorem schwinger_regulated_inner_parameter (m «λ» z : ℝ) :
    (∫ _ in (0 : ℝ)..(1-z),
      (2*m^2*(1-z)*z) / ((1-z)^2*m^2 + z*«λ»^2)) = regulatedPauliWeight m «λ» z := by
  sorry

theorem schwinger_photon_mass_removal (α m : ℝ) (hm : 0 < m) :
    Tendsto (fun «λ» : ℝ => α / (2 * Real.pi) *
      (∫ z in (0 : ℝ)..1, regulatedPauliWeight m «λ» z)) (𝓝 0)
      (𝓝 (α / (2 * Real.pi))) := by
  sorry

/-- Use the double parameter integral with the same prefactor as the massless formalization. -/
theorem schwinger_double_parameter_mass_removal (α m : ℝ) (hm : 0 < m) :
    Tendsto (fun «λ» : ℝ => α / Real.pi *
      (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1-z),
        (m^2*(1-z)*z) / ((1-z)^2*m^2 + z*«λ»^2))) (𝓝 0)
      (𝓝 (α / (2 * Real.pi))) := by
  sorry

end Coelestis.QuantumFieldTheory

end
