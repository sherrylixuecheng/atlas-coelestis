import CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space

/-!
# Cell chirality for the magnetic four-torus

PP-64. The four components inherit the product of the planar signs, giving a
linear isometry on the cell L² direct sum. This shared construction keeps the
operator and its isometry proof identical on the two sides of the comparator.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable section

/-- The planar chiral signs used on each factor of the four-component basis. -/
def cellT4Sign (i : Fin 2) : ℂ := ![1, -1] i

private def cellChirality4Lin (L₀ L₁ L₂ L₃ : ℝ) :
    CellL2Four L₀ L₁ L₂ L₃ →ₗ[ℂ] CellL2Four L₀ L₁ L₂ L₃ where
  toFun v := WithLp.toLp 2 fun ij => (cellT4Sign ij.1 * cellT4Sign ij.2) • v ij
  map_add' u v := by
    refine PiLp.ext fun ij => ?_
    change (cellT4Sign ij.1 * cellT4Sign ij.2) • (u ij + v ij) =
      (cellT4Sign ij.1 * cellT4Sign ij.2) • u ij + (cellT4Sign ij.1 * cellT4Sign ij.2) • v ij
    exact smul_add _ _ _
  map_smul' c u := by
    refine PiLp.ext fun ij => ?_
    change (cellT4Sign ij.1 * cellT4Sign ij.2) • (c • u ij) =
      c • ((cellT4Sign ij.1 * cellT4Sign ij.2) • u ij)
    exact smul_comm _ _ _

private theorem norm_cellT4Sign (i : Fin 2) : ‖cellT4Sign i‖ = 1 := by
  fin_cases i <;> simp [cellT4Sign]

/-- The diagonal chirality isometry on the four cell spinor components. -/
def cellChirality4 (L₀ L₁ L₂ L₃ : ℝ) :
    CellL2Four L₀ L₁ L₂ L₃ →ₗᵢ[ℂ] CellL2Four L₀ L₁ L₂ L₃ where
  toLinearMap := cellChirality4Lin L₀ L₁ L₂ L₃
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun ij _ => ?_
    change ‖(cellT4Sign ij.1 * cellT4Sign ij.2) • u ij‖ ^ 2 = ‖u ij‖ ^ 2
    simp only [norm_smul, norm_mul, norm_cellT4Sign, one_mul]

end

end Coelestis.ParticlePhysics
