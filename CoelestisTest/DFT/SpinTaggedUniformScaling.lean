import Coelestis.DFT.SpinTaggedUniformScaling
import Mathlib.Tactic.NormNum

/-! # A positive dilation respects the chosen single spin channel. -/
namespace CoelestisTest.DFT

open Coelestis.DFT QM.ManyBody.CoordinateScaling

example (w : Unit → Config 1 1 → ℝ) (x : Site 1) :
    spinTaggedDensity (fun _ _ ↦ true) true (fun s q ↦ 2 * w s ((2 : ℝ) • q)) x =
      2 * spinTaggedDensity (fun _ _ ↦ true) true w ((2 : ℝ) • x) := by
  simpa using spin_tagged_density_scale (d := 1) (n := 0) (γ := 2)
    (fun _ _ ↦ true) true w (by norm_num) x

example (w : Unit → Config 1 1 → ℝ) (x : Site 1) :
    spinTaggedDensity (fun _ _ ↦ true) false w x = 0 := by simp [spinTaggedDensity]

end CoelestisTest.DFT
