import Coelestis.Astrophysics.BondiIsothermalClassicalGlobal

/-! AC-16 · The global isothermal fields are differentiable through the sonic point. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) :
    ∃ S : BondiGlobalSolution p, S.v p.sonicRadius = p.c ∧
      HasDerivAt S.v (-p.c / p.sonicRadius) p.sonicRadius := by
  obtain ⟨S, m, hMach, _, hVelocity, _, hSlope⟩ := bondi_isothermal_classical_global_solution p
  refine ⟨S, ?_, hSlope⟩
  have hr := bondi_sonicRadius_pos p
  have hMachSonic := (hMach 1 one_pos).2.2.2.2 rfl
  simp only [hVelocity, div_self hr.ne', hMachSonic, bondiVelocity, mul_one]

end Coelestis.Astrophysics
