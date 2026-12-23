import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Exchange of stabilities for a free-free Boussinesq mode (FL-45)

For a positive squared total wavenumber q, positive squared horizontal
wavenumber a, and positive Prandtl number Pr, supply the characteristic equation
(q + σ)(q + σ/Pr)q = Ra a from the linearized vertical velocity and temperature
mode equations. A root in the closed right half-plane must be real, and such
a root exists exactly at or above the stationary neutral curve q³/a.
This is the modal statement, with the characteristic equation as input.
-/

namespace Coelestis.ContinuumMechanics

/-- A nondecaying mode has zero imaginary frequency and lies at or above the
stationary neutral Rayleigh number. -/
theorem rayleigh_benard_nondamped_mode_real {q a Pr Ra : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hPr : 0 < Pr) {σ : ℂ} (hσ : 0 ≤ σ.re)
    (hdisp : (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
      ((Pr * Ra * a : ℝ) : ℂ)) :
    σ.im = 0 ∧ q ^ 3 / a ≤ Ra := by
  sorry

/-- At or above the stationary neutral curve, the real growth rate given by the
larger quadratic root is nonnegative and solves the characteristic equation. -/
theorem rayleigh_benard_nondamped_mode_exists {q a Pr Ra : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hPr : 0 < Pr) (hRa : q ^ 3 / a ≤ Ra) :
    ∃ σ : ℝ, 0 ≤ σ ∧ (σ + q) * (σ + Pr * q) * q = Pr * Ra * a := by
  sorry

end Coelestis.ContinuumMechanics
