import Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index

/-!
# Tests for the self-adjoint torus Dirac operators (PP-10)

Witness: the unit torus with one flux quantum (`K = 2π`, `Lₓ = L_y = 1`, `N = 1`) satisfies
every hypothesis. Known answers: the self-adjoint `L²` Dirac operator then has exactly one zero
mode, and on `T² × T²` with one flux quantum per plane the four-dimensional operator has exactly
one zero mode. Known answer for the block structure: the block of `(e_{0,0}, 0)` is a singleton
`{(true, (0, 0))}`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

/-- `0 < 1` as a `Fact`, for the unit tori. -/
instance l2IndexFactOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma l2Index_unit_flux : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

/-- Witness and known answer: one flux quantum gives one `L²` zero mode, and `D̸` is
essentially self-adjoint. -/
example : (transportOp (l2Dirac (2 * Real.pi) 1 1)
      UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
    Module.finrank ℂ ((LinearMap.ker (l2Dirac (2 * Real.pi) 1 1)).map
      (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
        (E := TorusL2 (2 * Real.pi) 1 1)).toLinearMap) = 1 := by
  obtain ⟨h1, -, h3, -⟩ := torus_l2_zero_modes_unconditional (K := 2 * Real.pi) (Lx := 1)
    (Ly := 1) (by positivity) 1 one_pos l2Index_unit_flux
  exact ⟨h1, h3⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness and known answer: one flux quantum per plane gives one zero mode of `D̸₄` in the
Hilbert tensor product. -/
example : Module.finrank ℂ ((productZeroModes (l2Dirac (2 * Real.pi) 1 1)
    (l2Dirac (2 * Real.pi) 1 1)).map (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
      (E := TensorProduct ℂ (TorusL2 (2 * Real.pi) 1 1)
        (TorusL2 (2 * Real.pi) 1 1))).toLinearMap) = 1 :=
  (torus_four_dim_l2_zero_modes (K₁ := 2 * Real.pi) (K₂ := 2 * Real.pi) (L₀ := 1) (L₁ := 1)
    (L₂ := 1) (L₃ := 1) (by positivity) (by positivity) 1 1 one_pos one_pos
    l2Index_unit_flux l2Index_unit_flux).2.2

/-- Known answer: the lowest-level block `(0, 0)` contains only `(true, (0, 0))`. -/
example : torusLandauBlock 1 ⁻¹' {((0 : ℕ), (0 : Fin 1))} = {(true, ((0 : ℕ), (0 : Fin 1)))} := by
  ext ⟨b, l, j⟩
  cases b <;> simp [torusLandauBlock, Fin.eq_zero j]

end CoelestisTest.ParticlePhysics
