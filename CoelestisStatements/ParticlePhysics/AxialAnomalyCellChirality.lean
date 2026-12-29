import CoelestisStatements.ParticlePhysics.AxialAnomalySmoothT4Graph
import CoelestisShared.ParticlePhysics.AxialAnomalyCellChirality

/-!
# Cell L² chirality for the full smooth magnetic four-torus Dirac operator

PP-64. Written by GPT-6.2 Sol medium. The product zero-mode chirality is from
Claude Opus 5.5 medium's PP-10.93. PP-63 identifies the closed product Dirac
graph with the closure of the full smooth twisted-periodic graph.

The diagonal chiral signs give an involutive linear isometry on the full cell
L² space. At positive periods and positive quantized flux in both planes the
closed smooth Dirac graph has only positive-chirality zero modes. The proof
intertwines the cell operator with the algebraic tensor chirality and uses the
previously proved description of the kernel of the product closure.
-/

set_option autoImplicit false

open MeasureTheory LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

/-- The cell chirality fixes each zero mode of the closed full smooth Dirac graph. -/
theorem fullSmoothDirac4_zero_mode_positive_chirality
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂)
    (u : CellL2Four L₀ L₁ L₂ L₃)
    (hMode : (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂))) :
    cellChirality4 L₀ L₁ L₂ L₃ u = u := by
  sorry

/-- Applying the cell chirality twice gives the identity. -/
theorem cellChirality4_involutive (L₀ L₁ L₂ L₃ : ℝ) :
    Function.Involutive (cellChirality4 L₀ L₁ L₂ L₃) := by
  sorry

end

end Coelestis.ParticlePhysics
