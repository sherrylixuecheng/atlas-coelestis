import Coelestis.AMOPhysics.FanoFlatContinuum

/-! AM-28 · A symmetric flat band has zero shift at its midpoint. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.AMOPhysics

example : fanoFlatShift (-1) 1 1 0 = 0 := by
  norm_num [fanoFlatShift]

example : Tendsto (fun ε : ℝ => fanoFlatSelfEnergy (-1) 1 1 ((ε : ℂ) * Complex.I))
    (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  simpa [fanoFlatShift] using fano_flat_self_energy_boundary (-1) 1 1 0
    (by norm_num) (by norm_num)

end Coelestis.AMOPhysics
