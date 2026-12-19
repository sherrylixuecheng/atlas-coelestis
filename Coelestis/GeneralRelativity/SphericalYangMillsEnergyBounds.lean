import EYMStress
import Mathlib.Tactic

/-!
# Dominant pressure bounds for the reduced magnetic Yang–Mills stress (GR-42)

The imported spherical stress components can be written using two independent
nonnegative squares. This gives both radial and tangential principal-pressure
bounds, and identifies precisely when the lower radial bound is saturated.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The reduced Yang–Mills pressures obey the dominant inequalities, with sharp radial saturation. -/
theorem spherical_yang_mills_principal_pressure_bounds (g W W₁ r : ℝ)
    (hg : g ≠ 0) (hr : r ≠ 0) :
    let ρ := CFT.EYM.rho g W W₁ r
    let pᵣ := CFT.EYM.pr g W W₁ r
    let pₜ := CFT.EYM.pT g W W₁ r
    0 ≤ ρ ∧ |pᵣ| ≤ ρ ∧ |pₜ| ≤ ρ ∧ (pᵣ = -ρ ↔ W₁ = 0) := by
  obtain ⟨hρ, hRad, hTan, _⟩ := CFT.EYM.ym_stress g W W₁ r hg hr
  dsimp only
  rw [hρ, hRad, hTan]
  let a := W₁ ^ 2 / r ^ 2
  let b := (1 - W ^ 2) ^ 2 / (2 * r ^ 4)
  change 0 ≤ (a + b) / g ^ 2 ∧ |(a - b) / g ^ 2| ≤ (a + b) / g ^ 2 ∧
    |b / g ^ 2| ≤ (a + b) / g ^ 2 ∧ ((a - b) / g ^ 2 = -((a + b) / g ^ 2) ↔ W₁ = 0)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hG := sq_pos_of_ne_zero hg
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hG, div_le_div_iff_of_pos_right hG]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (div_nonneg hb hG.le), div_le_div_iff_of_pos_right hG]
    linarith
  · rw [← neg_div, div_left_inj₀ hG.ne']
    constructor
    · intro h
      have hzero : a = 0 := by linarith
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hr))
    · intro h
      have : a = 0 := by simp [a, h]
      simp [this]

end Coelestis.GeneralRelativity
