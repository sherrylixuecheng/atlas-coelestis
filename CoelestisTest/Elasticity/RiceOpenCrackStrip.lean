import Coelestis.Elasticity.RiceOpenCrackStrip

open Set Filter Topology
open MeasureTheory
namespace Coelestis.Elasticity

example (W : ℝ) (u : Fin 2 → ℝ) :
    riceCurrent W (fun _ j => if j = 0 then 2 else 0) u 1 = 0 :=
  rice_current_crack_face_zero W u (by simp)

example : (∫ _s in (0 : ℝ)..1, (3 : ℝ) * 1 - 0 * 2) = 3 := by norm_num

end Coelestis.Elasticity
