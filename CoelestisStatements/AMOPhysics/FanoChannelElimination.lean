import Mathlib

/-!
# AM-29 · Discrete level coupled to diagonal channels

The finite Friedrichs model has one discrete level coupled to diagonal
channel energies. Solving the channel equations yields the exact projected
resolvent with a self-energy sum. For real channel energies and a strictly
positive imaginary part of the spectral parameter, this self-energy has
nonpositive imaginary part. A continuum boundary value and an optical
matrix element are needed for an actual Fano line shape.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics

noncomputable def fanoChannelShift {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ j, (Complex.normSq (g j) : ℂ) / (z - E j)

theorem fano_channel_shift_im {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (hz : 0 ≤ z.im) :
    (fanoChannelShift E g z).im ≤ 0 := by
  sorry
theorem fano_channel_elimination {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (E₀ : ℝ)
    (a : ℂ) (b : ι → ℂ) (hz : 0 < z.im)
    (hDiscrete : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = 1)
    (hChannel : ∀ j, (z - E j) * b j = g j * a) :
    a = 1 / (z - E₀ - fanoChannelShift E g z) := by
  sorry
end Coelestis.AMOPhysics
