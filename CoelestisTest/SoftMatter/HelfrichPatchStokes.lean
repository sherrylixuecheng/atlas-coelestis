import Coelestis.SoftMatter.HelfrichPatchStokes

open Coelestis.SoftMatter

private noncomputable def flatPatch : HelfrichPatch :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Real.pi/2, fun _ => 0⟩

example : flatPatch.Regular := by
  refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, fun _ y => hasDerivAt_const y 0, fun x _ => hasDerivAt_const x 0,
    fun _ y => hasDerivAt_const y (Real.pi/2), ?_⟩
  intro x _ y _
  change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
  constructor <;> linarith [Real.pi_pos]

example : flatPatch.total = 0 := by simp [HelfrichPatch.total, flatPatch]
