import Coelestis.Kinetics.LotkaVolterra

/-!
# Tests for the Lotka–Volterra first integral

1. **Known answer**: `V(1, 1) = 2` for `α = β = γ = δ = 1`, since `ln 1 = 0`.
2. **Known answer**: at the coexistence point `(γ/δ, α/β) = (2, 1/3)` of `α = 1`, `β = 3`,
   `γ = 2`, `δ = 1` the right-hand sides vanish.
3. **Non-vacuity**: the constant coexistence solution `x = y = 1` of `α = β = γ = δ = 1`
   satisfies every hypothesis of `lotkaVolterraV_conserved`.
-/

namespace Coelestis.Kinetics.Test

open Coelestis.Kinetics

/-- Test 1. -/
example : lotkaVolterraV 1 1 1 1 1 1 = 2 := by
  norm_num [lotkaVolterraV]

/-- Test 2. -/
example : (1 : ℝ) * 2 - 3 * 2 * (1 / 3) = 0 ∧ (1 : ℝ) * 2 * (1 / 3) - 2 * (1 / 3) = 0 := by
  constructor <;> norm_num

/-- Test 3. -/
example : ∀ t : ℝ, 0 ≤ t →
    lotkaVolterraV 1 1 1 1 ((fun _ => (1 : ℝ)) t) ((fun _ => (1 : ℝ)) t) =
      lotkaVolterraV 1 1 1 1 ((fun _ => (1 : ℝ)) 0) ((fun _ => (1 : ℝ)) 0) := by
  refine lotkaVolterraV_conserved (fun _ _ => one_pos) (fun _ _ => one_pos) ?_ ?_
  · intro t _
    simpa using hasDerivAt_const t (1 : ℝ)
  · intro t _
    simpa using hasDerivAt_const t (1 : ℝ)

/-- A non-constant exact solution in the decoupled case `β = δ = 0`, `α = γ = 1`: `x = eᵗ` grows,
`y = e⁻ᵗ` decays, and the theorem conserves `V = −ln x − ln y` (here `0`) along it. -/
example : ∀ t : ℝ, 0 ≤ t →
    lotkaVolterraV 1 0 1 0 (Real.exp t) (Real.exp (-t)) =
      lotkaVolterraV 1 0 1 0 (Real.exp 0) (Real.exp (-0)) := by
  refine lotkaVolterraV_conserved (x := Real.exp) (y := fun t => Real.exp (-t))
    (fun t _ => Real.exp_pos t) (fun t _ => Real.exp_pos _) ?_ ?_
  · intro t _
    simpa using Real.hasDerivAt_exp t
  · intro t _
    simpa using (hasDerivAt_neg t).exp

end Coelestis.Kinetics.Test
