import Coelestis.Plasma.IdealMHDFiniteEnergy

/-! The one-coordinate zero stiffness has no exponentially growing mode.
The one-coordinate negative unit stiffness has a mode of unit growth rate. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix

example : ¬ ∃ (γ : ℝ) (v : Fin 1 → ℝ), 0 < γ ∧ v ≠ 0 ∧
    (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = (-(γ ^ 2) : ℝ) • v :=
  (finiteMHDEnergy_iff_no_growing_mode 0 isHermitian_zero).mp Matrix.PosSemidef.zero

example : ∃ (γ : ℝ) (v : Fin 1 → ℝ), 0 < γ ∧ v ≠ 0 ∧
    (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = (-(γ ^ 2) : ℝ) • v := by
  refine ⟨1, fun _ => 1, zero_lt_one, ?_, ?_⟩
  · intro h
    have hEntry := congrFun h 0
    norm_num at hEntry
  · simp [Matrix.neg_mulVec]

end Coelestis.Plasma
