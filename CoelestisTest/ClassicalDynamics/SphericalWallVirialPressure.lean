import Coelestis.ClassicalDynamics.SphericalWallVirialPressure

/-! MD-19 tests: a stationary particle, and a compressed two-particle configuration in the
unit ball that discharges every hypothesis of `spherical_wall_virial_pressure` with a nonzero
wall load. Two particles sit at `±e₀` on the wall; a repulsive pair force of magnitude 2
pushes them apart and the wall pushes each back with load 2. -/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open ClassicalMechanics Matrix Filter
open scoped Topology

private def stationaryParticle : ParticleSystem (Fin 1) where
  m := fun _ => 1
  x := fun _ _ => 0
  v := fun _ _ => 0
  a := fun _ _ => 0
  F := fun _ _ _ => 0
  Fe := fun _ _ => 0
  hasDerivAt_x t _ := hasDerivAt_const t 0
  hasDerivAt_v t _ := hasDerivAt_const t 0
  newton := by simp
  reaction := by simp

example : ∃ C : ℝ, ∀ t,
    |∑ i, stationaryParticle.m i * (stationaryParticle.x t i ⬝ᵥ stationaryParticle.v t i)| ≤ C := by
  exact ⟨0, by simp [stationaryParticle]⟩

example : 3 * ((4 / 3 : ℝ) * Real.pi * 2 ^ 3) * (5 / (4 * Real.pi * 2 ^ 2)) = 10 := by
  have hp := Real.pi_pos.ne'
  field_simp
  norm_num

/-- The unit vector along the first axis. -/
private def e₀ : Vec := ![1, 0, 0]

/-- The side of particle `i`: `+1` for particle 0 and `-1` for particle 1. -/
private def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def twoParticles : ParticleSystem (Fin 2) where
  m := fun _ => 1
  x := fun _ i => side i • e₀
  v := fun _ _ => 0
  a := fun _ _ => 0
  F := fun _ i j => if i = j then 0 else (2 * side i) • e₀
  Fe := fun _ i => (-2 * side i) • e₀
  hasDerivAt_x t _ := hasDerivAt_const t _
  hasDerivAt_v t _ := hasDerivAt_const t 0
  newton := by
    intro t i
    ext k
    fin_cases i <;> simp [Fin.sum_univ_two, side] <;> ring
  reaction := by
    intro t i j
    ext k
    fin_cases i <;> fin_cases j <;> simp [side] <;> ring

/-- A constant radial wall load of 2 on each particle. -/
private def wallLoad : ℝ → Fin 2 → ℝ := fun _ _ => 2

private lemma twoParticles_wall (t : ℝ) (i : Fin 2) :
    twoParticles.Fe t i = (-(wallLoad t i / 1)) • twoParticles.x t i := by
  ext k
  simp only [twoParticles, wallLoad, Pi.smul_apply, smul_eq_mul]
  ring

private lemma twoParticles_contact (t : ℝ) (i : Fin 2) (_ : wallLoad t i ≠ 0) :
    normSq (twoParticles.x t i) = 1 ^ 2 := by
  fin_cases i <;>
    simp [twoParticles, side, e₀, normSq, dotProduct, Fin.sum_univ_three]

private lemma twoParticles_virial_bounded :
    ∃ C : ℝ, ∀ t, |∑ i, twoParticles.m i * (twoParticles.x t i ⬝ᵥ twoParticles.v t i)| ≤ C :=
  ⟨0, fun t => by simp [twoParticles]⟩

/-- Known answer: the pair-force virial `½ Σᵢ Σⱼ (xᵢ - xⱼ)·Fᵢⱼ` equals `(4 + 4)/2 = 4`. -/
example (t : ℝ) :
    (∑ i, ∑ j, (twoParticles.x t i - twoParticles.x t j) ⬝ᵥ twoParticles.F t i j) / 2 = 4 := by
  norm_num [twoParticles, side, e₀, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three]

/-- Known answer: with `R = 1` and total load 4, `3 V P = 3 · (4π/3) · (4/(4π)) = 4`, matching
the pair virial, while the kinetic energy of the static configuration is zero. -/
example : 3 * ((4 / 3 : ℝ) * Real.pi * 1 ^ 3) * ((2 + 2) / (4 * Real.pi * 1 ^ 2)) = 4 ∧
    twoParticles.kinetic 0 = 0 := by
  constructor
  · have hp := Real.pi_pos.ne'
    field_simp <;> ring
  · simp [ParticleSystem.kinetic, twoParticles, normSq]

/-- Non-vacuity witness: every hypothesis of `spherical_wall_virial_pressure` holds for the
compressed two-particle system with `R = 1` and nonzero wall load. -/
example :
    let V := (4 / 3 : ℝ) * Real.pi * 1 ^ 3
    let P := fun t => (∑ i, wallLoad t i) / (4 * Real.pi * 1 ^ 2)
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
      (2 * twoParticles.kinetic t +
        (∑ i, ∑ j, (twoParticles.x t i - twoParticles.x t j) ⬝ᵥ twoParticles.F t i j) / 2 -
          3 * V * P t)) atTop (𝓝 0) :=
  spherical_wall_virial_pressure twoParticles 1 one_pos wallLoad twoParticles_wall
    twoParticles_contact (fun _ => continuous_const) twoParticles_virial_bounded

end Coelestis.ClassicalDynamics
