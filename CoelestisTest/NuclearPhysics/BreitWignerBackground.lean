import Coelestis.NuclearPhysics.BreitWignerBackground

/-! NP-06 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.NuclearPhysics.Test

-- Known answer: δ = π/2, E_r = 0, Γ = 2, E = 3 gives 9/10, against the Lorentzian value 1/10.
example : ‖1 - breitWignerS (Real.pi / 2) 3 0 2‖ ^ 2 / 4 = 9 / 10 := by
  rw [breitWigner_background_profile _ _ _ _ (by norm_num), Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  norm_num

-- Non-vacuity of the counterexample: δ = π/2 has sin δ = 1.
example : ¬ ∃ Er' Γ' : ℝ, 0 < Γ' ∧
    ∀ E, ‖1 - breitWignerS (Real.pi / 2) E 0 2‖ ^ 2 / 4 = breitWignerProfile E Er' Γ' :=
  breitWigner_background_not_lorentzian _ _ _ (by norm_num) (by rw [Real.sin_pi_div_two]; norm_num)

-- The zero-phase case is Lorentzian.
example : ∀ E, ‖1 - breitWignerS 0 E 0 2‖ ^ 2 / 4 = breitWignerProfile E 0 2 :=
  (breitWigner_lorentzian_iff_sin_eq_zero 0 0 2 (by norm_num)).mpr Real.sin_zero

end Coelestis.NuclearPhysics.Test
