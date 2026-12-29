import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2Index

/-!
# The negative-flux magnetic torus Dirac closure

For a rectangular magnetic two-torus with positive periods and negative quantized flux
of magnitude N, the smooth Dirac operator is essentially self-adjoint in the completion
for the cell inner product. Its closure has exactly the N-dimensional image of the
smooth kernel. Every smooth representative of a closed zero mode has negative chirality.
The proof transports the positive-flux Landau blocks by reflection and spinor exchange.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable section

variable {K Lx Ly : ℝ}

/-- The self-adjoint closure at negative quantized flux and its smooth zero-mode kernel. -/
theorem torus_l2_zero_modes_negative_flux [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : K < 0)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = -(2 * Real.pi * N)) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = -ψ := by
  sorry

end

end Coelestis.ParticlePhysics
