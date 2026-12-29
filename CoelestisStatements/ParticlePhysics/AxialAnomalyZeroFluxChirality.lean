import CoelestisStatements.ParticlePhysics.AxialAnomalyCellChirality
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Chirality of full four-torus Dirac zero modes with a zero-flux plane · PP-71

Take positive periods in both rectangular planes with periodic spin structure and signed
integral magnetic fluxes.
With at least one zero flux, the two chiral subspaces of the closed smooth Dirac kernel
are complementary and have equal dimensions. Each has dimension two at double zero
flux and the magnitude of the nonzero flux at mixed flux. Swapping the spin components in a
zero-flux plane preserves its constant zero modes and reverses product chirality.
-/

set_option autoImplicit false

open LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

/-- The cell zero modes of the closed Dirac graph, realized using the product operator. -/
def fullSmoothDirac4ZeroModes (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ)
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)] :
    Submodule ℂ (CellL2Four L₀ L₁ L₂ L₃) :=
  let T := transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)
  T.closure.graph.comap (LinearMap.id.prod 0)

/-- At least one zero planar flux gives a direct sum with the same multiplicity of each chirality. -/
theorem fullSmoothDirac4_zero_mode_zero_flux_chirality
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (hZero : n₁ = 0 ∨ n₂ = 0) :
    let Z := fullSmoothDirac4ZeroModes K₁ L₀ L₁ K₂ L₂ L₃
    let Γ : Module.End ℂ (CellL2Four L₀ L₁ L₂ L₃) := (cellChirality4 L₀ L₁ L₂ L₃).toLinearMap
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    let m := if n₁ = 0 then (if n₂ = 0 then 2 else n₂.natAbs) else n₁.natAbs
    P ⊔ N = Z ∧ Disjoint P N ∧ Module.finrank ℂ P = m ∧ Module.finrank ℂ N = m := by
  sorry

end

end Coelestis.ParticlePhysics
