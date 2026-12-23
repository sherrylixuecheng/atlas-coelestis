import Mathlib

/-!
# AC-33 · Global isothermal branch of the dimensionless Bernoulli relation (part of AC-16)

Write x = r/r_s and w = v/c. With the critical isothermal mass flux,
the reduced Bernoulli relation is w²/2−ln w = 2 ln x+2/x−3/2.
The right-hand side has its unique minimum 1/2 at x=1. The left-hand
side decreases up to w=1 and increases thereafter, and attains every
larger value on both branches. Combining the supersonic inner root
with the subsonic outer root gives a unique Mach value at every
positive radius. Differentiability through the sonic radius and
the polytropic problem are outside this result.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

open Set

noncomputable def bondiMachPotential (w : ℝ) : ℝ := w ^ 2 / 2 - Real.log w

noncomputable def bondiRadiusPotential (x : ℝ) : ℝ := 2 * Real.log x + 2 / x - 3 / 2

/-- The physically selected, inward-accelerating branch of the isothermal relation. -/
def IsBondiIsothermalMach (x w : ℝ) : Prop :=
  0 < w ∧ bondiMachPotential w = bondiRadiusPotential x ∧
    (x < 1 → 1 < w) ∧ (1 < x → w < 1) ∧ (x = 1 → w = 1)

/-- The critical Bernoulli right-hand side is strictly above the sonic value away from x=1. -/
theorem bondi_radiusPotential_gt {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    1 / 2 < bondiRadiusPotential x := by
  sorry

/-- Existence and uniqueness of each critical isothermal Mach root on the chosen side. -/
theorem bondi_isothermal_mach_unique (x : ℝ) (hx : 0 < x) :
    ∃! w : ℝ, IsBondiIsothermalMach x w := by
  sorry

end Coelestis.Astrophysics
