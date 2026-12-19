import Mathlib.Tactic

/-!
# Fixed-helicity energy minimization for finite curl modes (PL-30)

The supplied orthonormal curl modes have inverse eigenvalues wᵢ. In these
coordinates helicity is ∑wᵢxᵢ², and twice the energy in unit permeability
is ∑xᵢ². A positive maximum inverse eigenvalue L gives a lower bound for
energy at positive helicity. Equality requires support on the maximizing
modes, which all have curl eigenvalue 1/L. A single such mode achieves the
bound. Construction of the continuum mode expansion and ideal helicity
conservation remain outside this finite-dimensional argument.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Plasma

/-- The spectral energy gap at fixed helicity and its equality case. -/
theorem woltjer_finite_energy_bound {ι : Type*} [Fintype ι]
    (weight amplitude : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hMax : ∀ i, weight i ≤ L) :
    (∑ i, weight i * amplitude i ^ 2) / L ≤ ∑ i, amplitude i ^ 2 ∧
    ((∑ i, weight i * amplitude i ^ 2) / L = ∑ i, amplitude i ^ 2 ↔
      ∀ i, weight i < L → amplitude i = 0) := by
  sorry

/-- Occupying one maximizing mode realizes any prescribed nonnegative helicity. -/
theorem woltjer_finite_attains {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι → ℝ) (L H : ℝ) (hL : 0 < L) (hH : 0 ≤ H)
    (mode : ι) (hMode : weight mode = L) :
    ∃ amplitude : ι → ℝ,
      (∑ i, weight i * amplitude i ^ 2) = H ∧
      (∑ i, amplitude i ^ 2) = H / L := by
  sorry

end Coelestis.Plasma
