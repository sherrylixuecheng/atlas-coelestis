import CoelestisStatements.ParticlePhysics.AxialAnomalySmoothT4Graph

/-!
# Four-torus Dirac closure for signed planar magnetic flux

On a product of two rectangular magnetic two-tori, each planar constant magnetic flux is a
nonzero integer multiple of the flux quantum. The smooth product restriction of the Dirac
operator is essentially self-adjoint on the four-component cell Hilbert space. Its closed
kernel is the embedded product of the planar smooth kernels and has dimension
`|n₁| |n₂|`. The full jointly smooth twisted-periodic graph has the same closure.
The signs may be independent; zero flux is a separate setting.
-/

set_option autoImplicit false

open MeasureTheory LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

/-- The self-adjoint cell Dirac closure and its kernel for two nonzero signed fluxes. -/
theorem signed_torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = n₁.natAbs * n₂.natAbs := by
  sorry

/-- The full jointly smooth four-torus graph closes to the signed product Dirac graph. -/
theorem signed_smooth_twisted_torus_dirac_graph_closure
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  sorry

end

end Coelestis.ParticlePhysics
