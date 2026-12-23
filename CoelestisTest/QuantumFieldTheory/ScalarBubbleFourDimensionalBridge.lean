import Coelestis.QuantumFieldTheory.ScalarBubbleFourDimensionalBridge

/-! # QF-32 · Four-dimensional bridge at a Pythagorean threshold point

Witness: equal masses `m = 3` and total energy `E = 10 > 2m`, with momentum `k = 4` and
energies `e₁ = e₂ = 5` (`5² = 4² + 3²`), satisfy the two-body shell; the regulator
`εₙ = 1/(n+1)` is positive and tends to zero; the reduced four-dimensional sequence is the
parameter discontinuity itself, so the bridge yields a limit.
Known answers: the shell predicate holds at `(3, 3, 10, 4, 5, 5)` but fails when the
energies do not add up to `E`, and the subtracted bubble vanishes at `s = 0`.
-/

set_option autoImplicit false

open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

-- Known answers for the shell predicate.
example : cutkoskyTwoBodyShell 3 3 10 4 5 5 := by
  norm_num [cutkoskyTwoBodyShell]

example : ¬ cutkoskyTwoBodyShell 3 3 11 4 5 5 := by
  norm_num [cutkoskyTwoBodyShell]

-- Known answer: subtraction at zero makes the analytic bubble vanish there.
example : scalarBubbleAnalytic 3 0 = 0 := by
  simp [scalarBubbleAnalytic, scalarBubbleComplexDenominator]

-- Non-vacuity: every hypothesis holds, and the discontinuity sequence converges.
example : ∃ L : ℂ, Tendsto (fun n : ℕ =>
    scalarBubbleAnalytic 3 ⟨10 ^ 2, 1 / ((n : ℝ) + 1)⟩ -
      scalarBubbleAnalytic 3 ⟨10 ^ 2, -(1 / ((n : ℝ) + 1))⟩) atTop (𝓝 L) :=
  ⟨_, scalar_bubble_four_dimensional_parameter_on_shell_bridge 3 10 4 5 5
    (fun n : ℕ => scalarBubbleAnalytic 3 ⟨10 ^ 2, 1 / ((n : ℝ) + 1)⟩ -
      scalarBubbleAnalytic 3 ⟨10 ^ 2, -(1 / ((n : ℝ) + 1))⟩)
    (by norm_num) (by norm_num) (by norm_num [cutkoskyTwoBodyShell])
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => rfl)⟩

end Coelestis.QuantumFieldTheory
