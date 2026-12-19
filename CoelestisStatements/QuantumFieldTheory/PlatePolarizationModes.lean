import CoelestisStatements.QuantumFieldTheory.DirichletPlateCasimir
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Paired plate polarizations in the separated perfect-conductor model (QF-26 supplement)

The separated longitudinal profiles have Dirichlet and Neumann conditions
for the two polarizations respectively. At any positive normal wave number,
the two allowed amplitudes are independent exactly when the accumulated phase
is an integer multiple of π. At zero wave number only the constant Neumann
profile survives. The scalar relative determinant therefore contributes twice
in this separated model once a separation-independent zero sector is subtracted.
Deriving the scalar separation and relative subtraction from Maxwell dynamics
remains open.
-/

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Longitudinal cosine/sine profile for a positive normal wave number. -/
noncomputable def plateLongitudinalProfile (k c s x : ℝ) : ℝ :=
  c * Real.cos (k * x) + s * Real.sin (k * x)

/-- Dirichlet and Neumann amplitudes at positive wave number with the two end conditions. -/
theorem plate_polarization_boundary_modes (a k dCos dSin nCos nSin : ℝ) (hk : 0 < k) :
    (plateLongitudinalProfile k dCos dSin 0 = 0 ∧
      plateLongitudinalProfile k dCos dSin a = 0 ∧
      deriv (plateLongitudinalProfile k nCos nSin) 0 = 0 ∧
      deriv (plateLongitudinalProfile k nCos nSin) a = 0) ↔
    dCos = 0 ∧ nSin = 0 ∧ ((dSin = 0 ∧ nCos = 0) ∨
      ∃ n : ℤ, (n : ℝ) * Real.pi = k * a) := by
  sorry

/-- For zero normal wave number the affine Dirichlet profile vanishes, while
the affine Neumann profile is constant. -/
theorem plate_polarization_zero_modes (a d₀ d₁ n₁ : ℝ) (ha : 0 < a) :
    (d₀ = 0 ∧ d₀ + d₁ * a = 0 ∧ n₁ = 0) ↔ d₀ = 0 ∧ d₁ = 0 ∧ n₁ = 0 := by
  sorry

/-- Two matched scalar interaction channels and an (a)-independent
zero-sector subtraction give the ideal two-polarization coefficient. -/
theorem plate_two_polarization_energy (a offset : ℝ) (ha : 0 < a) :
    (dirichletPlateEnergy a + dirichletPlateEnergy a + offset) - offset =
      -Real.pi ^ 2 / (720 * a ^ 3) := by
  sorry

end Coelestis.QuantumFieldTheory
