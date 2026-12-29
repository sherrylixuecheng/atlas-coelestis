import Coelestis.Astrophysics.BondiIsothermalPositiveAxisUniqueness

/-! AC-16 · A physical sonic state and agreement of every selected branch there. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) :
    ∃ S : BondiGlobalSolution p,
      IsBondiIsothermalTransonic p S.v ∧ 0 < S.ρ p.sonicRadius ∧ S.v p.sonicRadius = p.c ∧
      ∀ T : BondiGlobalSolution p, IsBondiIsothermalTransonic p T.v →
        T.ρ p.sonicRadius = S.ρ p.sonicRadius := by
  obtain ⟨S, hS, _, hUnique⟩ := bondi_isothermal_positive_axis_exists_unique p
  have hrs := bondi_sonicRadius_pos p
  exact ⟨S, hS, (S.positive p.sonicRadius hrs).1, hS.2.1,
    fun T hT => (hUnique T hT).1 hrs⟩

end Coelestis.Astrophysics
