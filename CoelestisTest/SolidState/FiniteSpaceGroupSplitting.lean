import Coelestis.SolidState.FiniteSpaceGroupSplitting

/-! # Trivial affine lift with a common fixed origin. -/
set_option autoImplicit false
namespace Coelestis.SolidState

example : ∃ p : ℚ, ∀ g : Multiplicative (ZMod 1),
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + (fun _ : Multiplicative (ZMod 1) => 0) g = p :=
  (finite_affine_shift_fixed_origin (fun _ : Multiplicative (ZMod 1) => LinearMap.id)
    (fun _ => (0 : ℚ)) (by intros; rfl)).mp (by intros; simp)

example : ((0 : ℚ) + 0 : ℚ) = 0 := by norm_num

end Coelestis.SolidState
