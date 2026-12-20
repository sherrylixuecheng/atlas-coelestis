import CoelestisStatements.AMOPhysics.FanoChannelElimination
import Mathlib
set_option autoImplicit false
namespace Coelestis.AMOPhysics
theorem fano_parent_channel_elimination {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (E₀ : ℝ) (a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im)
    (hDiscrete : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = 1)
    (hChannel : ∀ j, (z - E j) * b j = g j * a) :
    a = 1 / (z - E₀ - fanoChannelShift E g z) := by
  exact fano_channel_elimination E g z E₀ a b hz hDiscrete hChannel
end Coelestis.AMOPhysics
