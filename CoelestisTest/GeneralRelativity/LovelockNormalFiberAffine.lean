import Coelestis.GeneralRelativity.LovelockNormalFiberAffine

/-! GR-15 test for an affine normal-fiber component. -/

namespace Coelestis.GeneralRelativity

example (x : ℝ) : (3 : ℝ) + x = 3 + x := by
  simpa using (lovelock_normal_fiber_affine (fun z : ℝ => 3 + z)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun z => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_add 3)
    (fun _ => hasFDerivAt_const _ _)
    (fun _ _ => 0) (by intros; rfl) (fun _ _ _ => ⟨fun _ => 0, by simp⟩) x)

end Coelestis.GeneralRelativity
