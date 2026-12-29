import Coelestis.CondensedMatter.LandauIsotropicResponse

/-!
# CD-97 · Tests of the isotropic interaction and the static response

A nonzero antisymmetric interaction gives opposite partial derivatives
at unequal spin deviations. The free branch uses two explicitly filled
momentum balls under simultaneous density and spin probes.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

private theorem constantF0 (c : ℝ) : landauF0 (fun _ => c) = c := by
  simp [landauF0, fermiSurfaceAverage, intervalIntegral.integral_const]
  <;> ring

example :
    HasDerivAt (fun z => landauIsotropicInteraction 2 (fun _ => 0) (fun _ => 6) z 1) 6 3 ∧
    HasDerivAt (fun z => landauIsotropicInteraction 2 (fun _ => 0) (fun _ => 6) 3 z) (-6) 1 := by
  have h := landau_isotropic_interaction_partials 2 3 1
    (fun _ => 0) (fun _ => 6) (by norm_num)
  norm_num [constantF0] at h
  exact h

example :
    let up : ℝ → ℝ := fun t =>
      (fermiBallParticleDensity 1 (1 + t * 3) - fermiBallParticleDensity 1 1) / 2
    let down : ℝ → ℝ := fun t =>
      (fermiBallParticleDensity 1 (1 + t) - fermiBallParticleDensity 1 1) / 2
    HasDerivAt (fun t => up t + down t) (fermiDOS 1 1 1 * 2) 0 ∧
    HasDerivAt (fun t => up t - down t) (fermiDOS 1 1 1) 0 := by
  dsimp only
  let up : ℝ → ℝ := fun t =>
    (fermiBallParticleDensity 1 (1 + t * 3) - fermiBallParticleDensity 1 1) / 2
  let down : ℝ → ℝ := fun t =>
    (fermiBallParticleDensity 1 (1 + t) - fermiBallParticleDensity 1 1) / 2
  have hFermi : id (1 : ℝ) = 1 := rfl
  have hDispersion : HasDerivAt id ((1 : ℝ) / 1) 1 := by simp [hasDerivAt_id]
  have hCount (δ : ℝ) :=
    fermi_ball_single_spin_occupation_response id id δ (mass := 1) (pF := 1) (ħ := 1)
      (εF := 1) (by norm_num) (by norm_num) (by norm_num) hFermi continuous_id.continuousAt
      hDispersion (Eventually.of_forall (fun _ => rfl))
  have hUp : HasDerivAt up (fermiDOS 1 1 1 / 2 * 3) 0 := by
    convert (hCount 3).sub_const (fermiBallParticleDensity 1 1 / 2) using 1
    ext t
    dsimp [up]
    ring
  have hDown : HasDerivAt down (fermiDOS 1 1 1 / 2 * 1) 0 := by
    convert (hCount 1).sub_const (fermiBallParticleDensity 1 1 / 2) using 1
    ext t
    dsimp [down]
    ring
  have hz (x y : ℝ) :
      landauIsotropicInteraction (fermiDOS 1 1 1) (fun _ => 0) (fun _ => 0) x y = 0 := by
    simp [landauIsotropicInteraction, constantF0]
  have h := landau_isotropic_static_response id id up down (fun _ => 0) (fun _ => 0)
    (mass := 1) (pF := 1) (ħ := 1) (εF := 1) (μB := 1) (H := 1) (dμ := 2)
    (by norm_num) (by norm_num) (by norm_num) hFermi continuous_id.continuousAt hDispersion
    (Eventually.of_forall (fun _ => rfl)) (by simp [up]) (by simp [down]) hUp hDown
    (by simp [constantF0]) (by simp [constantF0])
    (Eventually.of_forall (fun t => by norm_num [up, hz]))
    (Eventually.of_forall (fun t => by norm_num [down, hz]))
  simpa [constantF0] using h

end Coelestis.CondensedMatter
