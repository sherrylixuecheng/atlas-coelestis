import Coelestis.SolidState.SpaceGroupAffineConjugacy

/-! # SS-36 · Constant lattice cocycles and equivalent lifts -/

set_option autoImplicit false

namespace Coelestis.SolidState

example : ∃ u : PUnit → ℚ, ∀ g h,
    affineLiftDefect (fun _ => LinearMap.id) u g h = 1 := by
  let c : PUnit → PUnit → (⊤ : AddSubgroup ℚ) := fun _ _ => ⟨1, by simp⟩
  simpa [c] using space_group_realize_lattice_cocycle (G := PUnit)
    (fun _ => LinearMap.id) ⊤ c (by intro g h k; rfl)

example : affineLiftDefect (G := PUnit) (fun _ => LinearMap.id)
    (fun _ => (2 : ℚ)) PUnit.unit PUnit.unit = 2 := by
  norm_num [affineLiftDefect]

/-! Inversion group of order two acting on ℚ by `±1`, lattice `ℤ`. Moving the origin by
`p = 1/4` turns the zero lifts into `v 1 = 0`, `v σ = 1/2`; the origin-conjugacy criterion
recognises this with zero lattice correction. -/

/-- The group of order two, written multiplicatively. -/
private abbrev Z2 := Multiplicative (ZMod 2)

/-- The nontrivial element. -/
private abbrev σ : Z2 := Multiplicative.ofAdd 1

private theorem z2_cases (g : Z2) : g = 1 ∨ g = σ := by
  revert g; decide

private theorem σ_ne_one : σ ≠ 1 := by decide

private theorem σ_mul_σ : σ * σ = 1 := by decide

/-- Inversion `x ↦ −x` for the nontrivial element. -/
private noncomputable def signAction (g : Z2) : ℚ →ₗ[ℚ] ℚ :=
  if g = 1 then LinearMap.id else -LinearMap.id

private theorem signAction_one (x : ℚ) : signAction 1 x = x := by simp [signAction]

private theorem signAction_σ (x : ℚ) : signAction σ x = -x := by
  simp [signAction, σ_ne_one]

private theorem signAction_mul (g h : Z2) (x : ℚ) :
    signAction (g * h) x = signAction g (signAction h x) := by
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    simp [signAction_one, signAction_σ, σ_mul_σ]

/-- Shifts after moving the origin to `1/4`. -/
private noncomputable def movedShift (g : Z2) : ℚ := if g = 1 then 0 else 1 / 2

example : ∃ b : Z2 → AddSubgroup.zmultiples (1 : ℚ), ∀ g h,
    affineLiftDefect signAction movedShift g h - affineLiftDefect signAction (fun _ => 0) g h =
      affineLiftDefect signAction (fun k => (b k : ℚ)) g h := by
  refine (space_group_origin_conjugacy_iff signAction (fun _ => 0) movedShift _
    signAction_mul).mpr ⟨fun _ => 0, 1 / 4, fun g => ?_⟩
  rcases z2_cases g with rfl | rfl
  · simp [movedShift, signAction_one]
  · simp [movedShift, signAction_σ, σ_ne_one]
    norm_num

end Coelestis.SolidState
