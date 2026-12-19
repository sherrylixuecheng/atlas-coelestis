import Coelestis.AMOPhysics.GrossPitaevskiiLattice

/-! A two-site model with positive hopping and onsite repulsion, and its known ground density. -/

namespace Coelestis.AMOPhysics.Test

open scoped BigOperators

private noncomputable def twoSiteEnergy : (Fin 2 → ℝ) → ℝ :=
  gpLatticeEnergy (fun _ => 1) (fun _ _ => 1) 1

example : ∃! ρ, ρ ∈ gpDensities (Fin 2) ∧ IsMinOn twoSiteEnergy (gpDensities (Fin 2)) ρ :=
  gp_lattice_unique_ground_density _ _ _ (fun _ _ => by norm_num) (by norm_num)

private theorem twoSite_uniform_energy : twoSiteEnergy (fun _ => 1 / 2) = -1 / 2 := by
  have hs : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  simp only [twoSiteEnergy, gpLatticeEnergy, Fin.sum_univ_two, one_mul, hs]
  norm_num

example : (fun _ : Fin 2 => 1 / 2) ∈ gpDensities (Fin 2) ∧
    IsMinOn twoSiteEnergy (gpDensities (Fin 2)) (fun _ => 1 / 2) := by
  constructor
  · exact ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
  · intro ρ hρ
    change twoSiteEnergy (fun _ => 1 / 2) ≤ twoSiteEnergy ρ
    rw [twoSite_uniform_energy]
    have hm : ρ 0 + ρ 1 = 1 := by simpa [Fin.sum_univ_two] using hρ.2
    have h₀ : √(ρ 0) * √(ρ 0) = ρ 0 := by rw [← pow_two, Real.sq_sqrt (hρ.1 0)]
    have h₁ : √(ρ 1) * √(ρ 1) = ρ 1 := by rw [← pow_two, Real.sq_sqrt (hρ.1 1)]
    have hnorm : (ρ 0 + ρ 1)^2 = 1 := by rw [hm]; norm_num
    simp only [twoSiteEnergy, gpLatticeEnergy, Fin.sum_univ_two, one_mul, h₀, h₁]
    nlinarith only [hm, hnorm, h₀, h₁, sq_nonneg (ρ 0 - ρ 1),
      sq_nonneg (√(ρ 0) - √(ρ 1))]

end Coelestis.AMOPhysics.Test
