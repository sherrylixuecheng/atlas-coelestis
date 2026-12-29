import CoelestisStatements.ParticlePhysics.AxialAnomalyIntegralT4Closure

/-!
# Dirac zero modes on rectangular tori with vanishing magnetic flux

The rectangular factors carry the periodic spin structure and have positive periods.
At zero field, the two independent constant spinors span the planar kernel and have
opposite chirality. The planar closed kernel is the image of that smooth kernel.

For integral magnetic fluxes, the four-torus closed kernel is precisely the embedded
product of the planar kernels. A zero-flux plane contributes a factor of two to the
dimension, and a nonzero flux contributes its absolute value. These results use the
constant-field cell model and the full jointly smooth graph of PP-69.

Catalogue id: PP-70.
-/

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

/-- The zero-field smooth planar kernel has an orthonormal basis of two constant spinors
of opposite chirality, exchanged by swapping the spin components. -/
theorem torus_dirac_zero_flux_constant_basis {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ w : Bool → TorusL2 0 Lx Ly,
      Orthonormal ℂ w ∧
      LinearMap.ker (l2Dirac 0 Lx Ly) = Submodule.span ℂ (Set.range w) ∧
      (∀ s, l2Chirality 0 Lx Ly (w s) = (if s then (1 : ℂ) else -1) • w s) ∧
      (∀ s x y, ((w s).1.1 x y, (w s).2.1 x y) = ((w s).1.1 0 0, (w s).2.1 0 0)) ∧
      ∀ s, (((w s).2, (w s).1) : TorusL2 0 Lx Ly) = w (!s) := by
  sorry

/-- The planar periodic zero-field Dirac closure has two zero modes, all coming from
the smooth kernel. -/
theorem torus_dirac_zero_flux_closed_kernel {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    let j := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 0 Lx Ly)
    let T := transportOp (l2Dirac 0 Lx Ly) j
    (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype =
      (LinearMap.ker (l2Dirac 0 Lx Ly)).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker T.closure.toFun).map T.closure.domain.subtype) = 2 := by
  sorry

/-- Planar smooth kernel dimension at integral flux, including zero. -/
theorem integral_torus_dirac_kernel_finrank {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * n) :
    FiniteDimensional ℂ (LinearMap.ker (l2Dirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (l2Dirac K Lx Ly)) = (if n = 0 then 2 else n.natAbs) := by
  sorry

/-- The cell Dirac closure has the embedded product kernel at any two integral fluxes.
Each zero-flux factor contributes dimension two and each nonzero factor contributes
the absolute value of its flux integer. -/
theorem integral_torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    let E := t4Embed K₁ L₀ L₁ K₂ L₂ L₃
    let D₁ := l2Dirac K₁ L₀ L₁
    let D₂ := l2Dirac K₂ L₂ L₃
    let T := transportOp (dirac4 D₁ (l2Chirality K₁ L₀ L₁) D₂) E
    T.IsEssentiallySelfAdjoint ∧
      (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype =
        (productZeroModes D₁ D₂).map E.toLinearMap ∧
      Module.finrank ℂ ((productZeroModes D₁ D₂).map E.toLinearMap) =
        (if n₁ = 0 then 2 else n₁.natAbs) * (if n₂ = 0 then 2 else n₂.natAbs) := by
  sorry

/-- The zero modes of the closure of the full smooth Dirac graph are the same embedded
products of planar zero modes. -/
theorem fullSmoothDirac4_zero_mode_iff_mem_product {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (u : CellL2Four L₀ L₁ L₂ L₃) :
    (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) ↔
      u ∈ (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap := by
  sorry

end

end Coelestis.ParticlePhysics
