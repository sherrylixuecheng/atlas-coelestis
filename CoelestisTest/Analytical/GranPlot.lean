import Coelestis.Analytical.GranPlot

/-!
# Tests for the Gran plot of a strong acid–strong base titration

1. **Known answers**: `V_eq = C_a V₀ / C_b = 50` for `C_a = C_b = 0.1`, `V₀ = 50`; at `pH = 0`
   the Gran function is the total volume.
2. **Non-vacuity with hydroxide neglected**: `V₀ = C_a = C_b = 1`, `v = 0`, `pH = 0`, `K_w = 0`
   satisfy the charge balance; the Gran function is `1 = C_b (V_eq − v)` and is nonzero.
3. **Non-vacuity with hydroxide**: `V₀ = v = C_a = C_b = K_w = 1`, `pH = 0` satisfy the charge
   balance at the equivalence volume `v = V_eq = 1`; the corrected Gran function vanishes while
   the plain Gran function equals the hydroxide term `2`.
-/

namespace Coelestis.Analytical.GranPlotTest

open Coelestis.Analytical

/-- Test 1. -/
example : granEquivalenceVolume 0.1 50 0.1 = 50 ∧ granFunction 50 10 0 = 60 := by
  constructor
  · norm_num [granEquivalenceVolume]
  · norm_num [granFunction]

/-- Test 2. -/
example : granFunction 1 0 0 = 1 * (granEquivalenceVolume 1 1 1 - 0) ∧ granFunction 1 0 0 ≠ 0 := by
  have hCB : StrongTitrationChargeBalance 1 1 1 0 0 0 := by
    norm_num [StrongTitrationChargeBalance]
  obtain ⟨h1, h2⟩ := granFunction_linear_of_no_hydroxide (V0 := 1) (Ca := 1) (Cb := 1) (Kw := 0)
    (v := 0) (pH := 0) (by norm_num) (by norm_num) rfl hCB
  refine ⟨h1, fun h0 => ?_⟩
  have := h2.1 h0
  norm_num [granEquivalenceVolume] at this

/-- Test 3. -/
example : (1 + 1 : ℝ) * ((10 : ℝ) ^ (-(0 : ℝ)) - 1 * (10 : ℝ) ^ (0 : ℝ)) = 0 ∧
    granFunction 1 1 0 = 2 := by
  have hCB : StrongTitrationChargeBalance 1 1 1 1 1 0 := by
    norm_num [StrongTitrationChargeBalance]
  have h := gran_corrected_line (V0 := 1) (Ca := 1) (Cb := 1) (Kw := 1) (v := 1) (pH := 0)
    (by norm_num) (by norm_num) hCB
  refine ⟨?_, ?_⟩
  · rw [h]; norm_num [granEquivalenceVolume]
  · norm_num [granFunction]

end Coelestis.Analytical.GranPlotTest
