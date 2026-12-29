import CoelestisStatements.ParticlePhysics.AxialAnomalyT4CellL2
import CoelestisShared.ParticlePhysics.AxialAnomalySmoothT4Graph

/-!
# The full smooth twisted-periodic core of the four-torus Dirac operator

Catalogue id: PP-63, related parent PP-10. Written by GPT-6.2 Sol medium.
We reuse the planar Dirac symmetry and the product-core essential self-adjointness
proved in the PP-10 component files by Claude Opus 5.5 medium.

On two rectangular magnetic tori with positive lengths and positive quantized flux on
both planes, the full jointly smooth, twisted-periodic Dirac graph has the same closure as
the graph from finite sums of tensor products. The coordinate derivatives remain jointly
continuous by the chain rule, giving square integrability of each field and its Dirac
image on the compact cell. The two-dimensional integration-by-parts identities apply
on fixed-coordinate slices and pass to the cell inner product by Fubini. The resulting
smooth graph lies in the adjoint graph of the essentially self-adjoint product restriction.
Every product graph pair lies in the smooth graph, giving the reverse inclusion after
closure. The construction uses the constant-field Landau gauge and positive quantized
flux on each plane from the existing product-core theorem.
-/

set_option autoImplicit false

open LinearPMap

namespace Coelestis.ParticlePhysics

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

theorem smooth_twisted_torus_dirac_graph_closure
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  sorry

end Coelestis.ParticlePhysics
