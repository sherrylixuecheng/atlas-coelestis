import Coelestis.Astrophysics.BondiPositiveRadiusRegularity

/-! AC-16 · Positive-radius regularity on both sides of the sonic point. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example : bondiMachProfile 1 = 1 ∧
    DifferentiableAt ℝ bondiMachProfile (1 / 2) ∧
    DifferentiableAt ℝ bondiMachProfile 2 :=
  ⟨(bondiMachProfile_spec 1 one_pos).2.2.2.2 rfl,
    bondi_isothermal_mach_differentiable bondiMachProfile bondiMachProfile_spec (1 / 2) (by norm_num),
    bondi_isothermal_mach_differentiable bondiMachProfile bondiMachProfile_spec 2 (by norm_num)⟩

example : ∃ m : ℝ → ℝ, m 1 = 1 ∧ DifferentiableAt ℝ m (1 / 2) ∧
    DifferentiableAt ℝ m 2 := by
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile (4 / 3) (by norm_num) (by norm_num)
  refine ⟨m, (hm 1 one_pos).2.2.2.2 rfl,
    bondi_polytropic_mach_differentiable (4 / 3) (by norm_num) (by norm_num)
      m hm (1 / 2) (by norm_num),
    bondi_polytropic_mach_differentiable (4 / 3) (by norm_num) (by norm_num)
      m hm 2 (by norm_num)⟩

end Coelestis.Astrophysics
