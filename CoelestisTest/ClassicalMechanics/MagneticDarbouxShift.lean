import Coelestis.ClassicalMechanics.MagneticDarbouxShift

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Coelestis.ClassicalMechanics

example : ∃ e : (ℝ × ℝ) ≃ (ℝ × ℝ), (∀ z, e z = (z.1, z.2 + z.1)) ∧
    ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm :=
  magnetic_darboux_chart (fun x => x) contDiff_id

example : ((3 : ℝ) + 2) - 2 = 3 := by norm_num

end Coelestis.ClassicalMechanics
