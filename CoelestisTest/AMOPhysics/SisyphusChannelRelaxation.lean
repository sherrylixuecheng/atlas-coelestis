import Coelestis.AMOPhysics.SisyphusChannelRelaxation

set_option autoImplicit false
open Set Coelestis.AMOPhysics

example (t : ℝ) : SisyphusChannelFlow 1 0 0 (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) t := by
  unfold SisyphusChannelFlow
  norm_num <;> exact hasDerivAt_const t 0

example (t : ℝ) : sisyphusChannelError (fun _ => 0) (fun _ => 0) (fun _ => 2)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) t = 4 := by
  norm_num [sisyphusChannelError]

example (s t : ℝ) (hst : s ≤ t) :
    (3 : ℝ) ≤ 3 + Real.exp (-1 * (t - s)) * (3 - 3) :=
  sisyphus_tracking_bound (fun _ => 3) 1 3 s t (by norm_num) hst
    (fun x _ => ⟨0, hasDerivAt_const x 3, by norm_num⟩)
