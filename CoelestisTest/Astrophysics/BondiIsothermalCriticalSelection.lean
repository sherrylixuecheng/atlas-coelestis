import Coelestis.Astrophysics.BondiIsothermalCriticalSelection

/-! AC-16 · The reconstructed fields meet the selection hypotheses. With unit
physical parameters their mass flux is π exp(3/2). -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example :
    let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
    ∃ S : BondiGlobalSolution p, IsBondiIsothermalTransonic p S.v ∧
      4 * Real.pi * (1 / 4) ^ 2 * S.ρ (1 / 4) * S.v (1 / 4) =
        Real.pi * Real.exp (3 / 2) := by
  let p : BondiPhysicalParameters := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  obtain ⟨S, hBranch, hDiff, _⟩ := bondi_isothermal_positive_axis_exists_unique p
  have hSamplePos : (0 : ℝ) < 1 / 4 := by norm_num
  have hSampleInside : (1 / 4 : ℝ) < p.sonicRadius := by
    norm_num [p, BondiPhysicalParameters.sonicRadius]
  obtain ⟨hRate, T, hDensity, hSpeed, hSelected⟩ := bondi_isothermal_critical_of_supersonic p
    (4 * Real.pi * (1 / 4) ^ 2 * S.ρ (1 / 4) * S.v (1 / 4)) S.ρ S.v
    (fun r hr => ⟨(S.positive r hr).1, (S.positive r hr).2,
      (hDiff r hr).1, (hDiff r hr).2.differentiableAt⟩)
    (fun r hr => (S.continuity r hr).trans (S.continuity _ hSamplePos).symm)
    S.bernoulli S.farFieldDensity S.farFieldVelocity
    ⟨1 / 4, hSamplePos, hBranch.1 _ hSamplePos hSampleInside⟩
  refine ⟨T, hSelected, ?_⟩
  rw [hDensity, hSpeed, hRate]
  norm_num [p, BondiPhysicalParameters.massFlux, isothermalBondiLambda]
  ring

end Coelestis.Astrophysics
