import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# AC-16 · Polytropic Bondi sonic conditions

For steady spherical Newtonian inflow with the polytropic equation of state,
the squared sound speed is `c∞² (ρ/ρ∞)^(γ−1)`. The continuity and Bernoulli
integrals determine the differentiable sonic point and its corresponding
mass flux for `1 < γ < 5/3`. This is a local critical-point result.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter

namespace Coelestis.Astrophysics

/-- Polytropic sound speed squared, normalized by the state at infinity. -/
noncomputable def bondiSoundSq (γ c ρinf ρ : ℝ) : ℝ :=
  c ^ 2 * (ρ / ρinf) ^ (γ - 1)

/-- Density and velocity derivatives in the steady polytropic wind equation. -/
theorem bondi_polytropic_wind {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hγ : 1 < γ) (hi : 0 < ρinf)
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x = c ^ 2 / (γ - 1))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r) :
    r ^ 2 * (v r ^ 2 - bondiSoundSq γ c ρinf (ρ r)) * v' =
      v r * (2 * bondiSoundSq γ c ρinf (ρ r) * r - G * M) := by
  sorry

/-- The polytropic sonic radius, density and inflow rate of any differentiable
solution that reaches the positive sound speed. -/
theorem bondi_polytropic_sonic {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hγ : 1 < γ) (hγmax : γ < 5 / 3) (hc : 0 < c) (hi : 0 < ρinf)
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x = c ^ 2 / (γ - 1))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r) (hvpos : 0 < v r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r)
    (hSonic : v r ^ 2 = bondiSoundSq γ c ρinf (ρ r)) :
    let b := 2 / (5 - 3 * γ)
    r = G * M / (2 * (b * c ^ 2)) ∧
      ρ r = ρinf * b ^ (1 / (γ - 1)) ∧
      Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b)
        * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  sorry

end Coelestis.Astrophysics
