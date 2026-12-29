import CoelestisStatements.ParticlePhysics.AxialAnomalySignedT4Closure

/-!
# Periodic zero-field plane and four-torus Dirac graph closure at integral flux

Both periods of each rectangular factor are positive. In the zero-field plane the existing
magnetic periodicity reduces to ordinary periodicity. Its smooth Dirac operator is
essentially self-adjoint in the cell completion. In four dimensions the closure of the full
jointly smooth graph agrees with the closure of the product Dirac graph for independently
signed integral fluxes, including one zero or two zero fluxes. Fourier modes supply the
finite spinor blocks of every zero-field factor.

This is the periodic spin structure and constant Landau gauge of the existing cell model.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

/-- At zero field the periodic two-torus Dirac operator is essentially self-adjoint. -/
theorem torus_dirac_zero_flux_esa {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (transportOp (l2Dirac 0 Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint := by
  sorry

/-- The full jointly smooth graph closes to the self-adjoint product Dirac graph for
any integer flux in each plane, including either or both planes with zero flux. -/
theorem smooth_twisted_torus_dirac_graph_closure_integral_flux
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  sorry

end

end Coelestis.ParticlePhysics
