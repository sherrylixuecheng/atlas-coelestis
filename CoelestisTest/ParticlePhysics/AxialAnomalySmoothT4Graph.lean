import Coelestis.ParticlePhysics.AxialAnomalySmoothT4Graph

/-!
# One flux quantum per plane

On unit cells with one flux quantum in each plane, the closed full smooth Dirac graph
has a nonzero zero-mode pair, obtained from the known rank-one product zero-mode space.
-/

set_option autoImplicit false

open LinearPMap

namespace Coelestis.ParticlePhysics

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev unitFlux : ℝ := 2 * Real.pi

private theorem unitFlux_pos : 0 < unitFlux := by unfold unitFlux; positivity

private theorem unitFlux_quantized : unitFlux * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  simp [unitFlux]

example :
    ∃ u : CellL2Four 1 1 1 1, u ≠ 0 ∧
      (u, 0) ∈ _root_.closure (smoothTwistedT4Graph unitFlux 1 1 unitFlux 1 1
        (dirac4Field unitFlux unitFlux)) := by
  let E := t4Embed unitFlux 1 1 unitFlux 1 1
  let D := dirac4 (l2Dirac unitFlux 1 1) (l2Chirality unitFlux 1 1) (l2Dirac unitFlux 1 1)
  let T := transportOp D E
  let Z := (productZeroModes (l2Dirac unitFlux 1 1) (l2Dirac unitFlux 1 1)).map E.toLinearMap
  obtain ⟨_, hKer, hDim⟩ := torus_four_dim_cell_zero_modes
    unitFlux_pos unitFlux_pos 1 1 (by norm_num) (by norm_num) unitFlux_quantized unitFlux_quantized
  have hRank : Module.finrank ℂ Z = 1 := by simpa using hDim
  have hPos : 0 < Module.finrank ℂ Z := by rw [hRank]; exact Nat.zero_lt_one
  have : FiniteDimensional ℂ Z := FiniteDimensional.of_finrank_pos hPos
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  refine ⟨(u : CellL2Four 1 1 1 1), ?_, ?_⟩
  · exact fun h => hu (Subtype.ext h)
  · rw [smooth_twisted_torus_dirac_graph_closure
      unitFlux_pos unitFlux_pos 1 1 (by norm_num) (by norm_num) unitFlux_quantized unitFlux_quantized]
    have hMember : (u : CellL2Four 1 1 1 1) ∈
        (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype :=
      hKer.symm ▸ u.2
    obtain ⟨v, hv, hVu⟩ := hMember
    exact T.closure.mem_graph_iff.mpr ⟨v, hVu, LinearMap.mem_ker.mp hv⟩

end

end Coelestis.ParticlePhysics
