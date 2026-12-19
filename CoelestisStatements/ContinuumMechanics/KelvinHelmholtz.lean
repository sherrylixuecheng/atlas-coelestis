import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

set_option autoImplicit false

/-!
# Kelvin–Helmholtz vortex-sheet dispersion (FL-19)

For two uniform horizontal streams in unbounded half-spaces with positive
densities, no gravity and no surface tension, use a single Fourier mode with
spatial dependence exp(ikx), time dependence exp(λt) and unit interface amplitude.
The decaying harmonic potentials below and above have normal derivatives k a and
-k b at the interface. The kinematic condition in each stream equates this to
λ + ikU. Linear Bernoulli requires equality of the density-weighted advective
derivatives of the two potentials. Elimination gives the complex dispersion
relation and completing its square identifies the growth term.
-/

namespace Coelestis.ContinuumMechanics

/-- Exact equivalence between the modal interface equations and the dispersion relation. -/
theorem kelvin_helmholtz_dispersion_iff {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hk : 0 < k) :
    (∃ a b : ℂ,
      (k : ℂ) * a = lam + Complex.I * (k * Ul : ℝ) ∧
      -(k : ℂ) * b = lam + Complex.I * (k * Uu : ℝ) ∧
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) * a =
        (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) * b) ↔
    (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0 := by
  sorry

/-- In the density-weighted moving frame, the squared growth exponent is real,
positive for unequal stream velocities when both densities and the wavenumber are positive. -/
theorem kelvin_helmholtz_dispersion_completed_square {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hl : 0 < ρl) (hu : 0 < ρu) :
    ((ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0) ↔
    (lam + Complex.I * (k * ((ρl * Ul + ρu * Uu) / (ρl + ρu)) : ℝ)) ^ 2 =
      ((ρl * ρu * (k * (Ul - Uu)) ^ 2 / (ρl + ρu) ^ 2 : ℝ) : ℂ) := by
  sorry

end Coelestis.ContinuumMechanics
