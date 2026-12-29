import Coelestis.ParticlePhysics.AxialAnomalyZeroFluxChirality

/-! Check both chiral multiplicities in the field-free and mixed-flux unit cells. -/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem fluxZero : (0 : ℝ) * 1 * 1 = 2 * Real.pi * ((0 : ℤ) : ℝ) := by simp
private theorem fluxNegative : (-6 * Real.pi) * 1 * 1 = 2 * Real.pi * ((-3 : ℤ) : ℝ) := by
  push_cast
  ring

example :
    let Z := fullSmoothDirac4ZeroModes 0 1 1 0 1 1
    let Γ : Module.End ℂ (CellL2Four 1 1 1 1) := (cellChirality4 1 1 1 1).toLinearMap
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    Module.finrank ℂ P = 2 ∧ Module.finrank ℂ N = 2 := by
  exact (fullSmoothDirac4_zero_mode_zero_flux_chirality 0 0 fluxZero fluxZero (Or.inl rfl)).2.2

example :
    let Z := fullSmoothDirac4ZeroModes 0 1 1 (-6 * Real.pi) 1 1
    let Γ : Module.End ℂ (CellL2Four 1 1 1 1) := (cellChirality4 1 1 1 1).toLinearMap
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    Module.finrank ℂ P = 3 ∧ Module.finrank ℂ N = 3 := by
  simpa using (fullSmoothDirac4_zero_mode_zero_flux_chirality
    0 (-3) fluxZero fluxNegative (Or.inl rfl)).2.2

example :
    let Z := fullSmoothDirac4ZeroModes (-6 * Real.pi) 1 1 0 1 1
    let Γ : Module.End ℂ (CellL2Four 1 1 1 1) := (cellChirality4 1 1 1 1).toLinearMap
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    Module.finrank ℂ P = 3 ∧ Module.finrank ℂ N = 3 := by
  simpa using (fullSmoothDirac4_zero_mode_zero_flux_chirality
    (-3) 0 fluxNegative fluxZero (Or.inr rfl)).2.2

example : ∃ u : CellL2Four 1 1 1 1, u ≠ 0 ∧
    (u, 0) ∈ _root_.closure (smoothTwistedT4Graph 0 1 1 0 1 1 (dirac4Field 0 0)) ∧
    cellChirality4 1 1 1 1 u = -u := by
  let Z := fullSmoothDirac4ZeroModes 0 1 1 0 1 1
  let Γ : Module.End ℂ (CellL2Four 1 1 1 1) := (cellChirality4 1 1 1 1).toLinearMap
  let N := Z ⊓ Γ.eigenspace (-1)
  have hDim : Module.finrank ℂ N = 2 :=
    (fullSmoothDirac4_zero_mode_zero_flux_chirality 0 0 fluxZero fluxZero (Or.inl rfl)).2.2.2
  have hPos : 0 < Module.finrank ℂ N := by rw [hDim]; norm_num
  have : FiniteDimensional ℂ N := FiniteDimensional.of_finrank_pos hPos
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  refine ⟨u, fun h => hu (Subtype.ext h), ?_, ?_⟩
  · rw [smooth_twisted_torus_dirac_graph_closure_integral_flux 0 0 fluxZero fluxZero]
    exact u.2.1
  · change Γ (u : CellL2Four 1 1 1 1) = -(u : CellL2Four 1 1 1 1)
    exact (Module.End.mem_eigenspace_iff.mp u.2.2).trans (neg_one_smul ℂ _)

end

end CoelestisTest.ParticlePhysics
