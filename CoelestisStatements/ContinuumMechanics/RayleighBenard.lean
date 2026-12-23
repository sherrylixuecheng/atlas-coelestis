import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Rayleigh–Bénard free-boundary onset (FL-20)

Consider the stationary normal modes of the linearized Boussinesq problem with
stress-free, isothermal plates spaced one nondimensional unit apart. For horizontal
wavenumber k > 0 and vertical sine mode n ≥ 1 the squared total wavenumber is
q = k² + (nπ)². The vertical velocity and temperature amplitudes w and θ obey
q² w = Ra k² θ and q θ = w. Eliminating the amplitudes gives a neutral curve.
A polynomial factorization minimizes this curve over all wavenumbers and vertical
modes. The modal amplitude equations are inputs, and this result concerns stationary
neutral modes.
-/

namespace Coelestis.ContinuumMechanics

/-- The free-free stationary neutral curve, with horizontal and vertical squared wavenumbers a, b. -/
theorem rayleigh_benard_stationary_mode_iff {a b Ra : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (∃ w θ : ℝ, w ≠ 0 ∧ (a + b) ^ 2 * w = Ra * a * θ ∧ (a + b) * θ = w) ↔
    Ra = (a + b) ^ 3 / a := by
  sorry

/-- Every positive horizontal wavenumber and admissible vertical sine mode has
a stationary neutral Rayleigh number at least 27π⁴/4. -/
theorem rayleigh_benard_free_free_neutral_lower_bound {k : ℝ} (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    27 * Real.pi ^ 4 / 4 ≤ (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 := by
  sorry

/-- The fundamental vertical mode with horizontal wavenumber π/√2 attains the bound. -/
theorem rayleigh_benard_free_free_neutral_minimum :
    let k := Real.pi / Real.sqrt 2
    0 < k ∧ (k ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 = 27 * Real.pi ^ 4 / 4 := by
  sorry

end Coelestis.ContinuumMechanics
