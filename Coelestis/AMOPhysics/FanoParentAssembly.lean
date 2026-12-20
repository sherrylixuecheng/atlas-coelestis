import Coelestis.AMOPhysics.FanoChannelElimination
set_option autoImplicit false
namespace Coelestis.AMOPhysics
/-- Human reference: Fano, Phys. Rev. 124 (1961), 1866,
https://doi.org/10.1103/PhysRev.124.1866. -/
theorem fano_parent_channel_elimination {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (E₀ : ℝ) (a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im)
    (hDiscrete : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = 1)
    (hChannel : ∀ j, (z - E j) * b j = g j * a) :
    a = 1 / (z - E₀ - fanoChannelShift E g z) :=
  fano_channel_elimination E g z E₀ a b hz hDiscrete hChannel
end Coelestis.AMOPhysics
