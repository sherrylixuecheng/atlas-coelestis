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

/-- Two spin labels, two particles in the plane (`d = 2`, `n + 1 = 2`), non-uniform tagging
(only particle `0` of spin `true` counts) and dilation `γ = 3`: the prefactors are
`3^(2·2) = 81` on the wavefunction weight and `3^2 = 9` on the density. -/
example (w : Bool → Config 2 2 → ℝ) (x : Site 2) :
    spinTaggedDensity (fun s j ↦ s && decide (j = 0)) true (fun s q ↦ 81 * w s ((3 : ℝ) • q)) x =
      9 * spinTaggedDensity (fun s j ↦ s && decide (j = 0)) true w ((3 : ℝ) • x) := by
  have h := spin_tagged_density_scale (d := 2) (n := 1) (γ := 3)
    (fun s j ↦ s && decide (j = 0)) true w (by norm_num) x
  norm_num at h
  exact h

end CoelestisTest.DFT
