import Coelestis.SolidState.FiniteSpaceGroupSplitting

/-! # Trivial affine lift with a common fixed origin. -/
set_option autoImplicit false
namespace Coelestis.SolidState

example : ∃ p : ℚ, ∀ g : Multiplicative (ZMod 1),
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) p + (fun _ : Multiplicative (ZMod 1) => 0) g = p :=
  (finite_affine_shift_fixed_origin (fun _ : Multiplicative (ZMod 1) => LinearMap.id)
    (fun _ => (0 : ℚ)) (by intros; rfl)).mp (by intros; simp)

/-! Non-degenerate instance: the point group `ℤˣ = {±1}` acts on `ℚ` by multiplication
(the reflection `x ↦ -x`), with translation part `u(g) = (1 - g)/2`, i.e. the reflection
lift `x ↦ -x + 1`. The cocycle relation holds, so a common fixed origin exists.
Known answer: the origin is `p = 1/2`. -/

private def sgA (g : ℤˣ) : ℚ →ₗ[ℚ] ℚ := ((g : ℤ) : ℚ) • LinearMap.id

private lemma sgA_action (g h : ℤˣ) (x : ℚ) : sgA (g * h) x = sgA g (sgA h x) := by
  simp only [sgA, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Units.val_mul,
    Int.cast_mul]
  ring

example : ∃ p : ℚ, ∀ g : ℤˣ, sgA g p + (1 - ((g : ℤ) : ℚ)) / 2 = p :=
  (finite_affine_shift_fixed_origin sgA (fun g => (1 - ((g : ℤ) : ℚ)) / 2) sgA_action).mp
    (fun g h => by
      simp only [sgA, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Units.val_mul,
        Int.cast_mul]
      ring)

-- Known answer: `1/2` is fixed by the reflection lift, and the converse direction then
-- recovers the cocycle relation.
example : ∀ g h : ℤˣ, (1 - ((g * h : ℤˣ) : ℤ) : ℚ) / 2 =
    sgA g ((1 - ((h : ℤ) : ℚ)) / 2) + (1 - ((g : ℤ) : ℚ)) / 2 :=
  (finite_affine_shift_fixed_origin sgA (fun g => (1 - ((g : ℤ) : ℚ)) / 2) sgA_action).mpr
    ⟨1 / 2, fun g => by
      simp only [sgA, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      ring⟩

example : sgA (-1) (1 / 2) + (1 - (((-1 : ℤˣ) : ℤ) : ℚ)) / 2 = 1 / 2 := by
  norm_num [sgA]

end Coelestis.SolidState
