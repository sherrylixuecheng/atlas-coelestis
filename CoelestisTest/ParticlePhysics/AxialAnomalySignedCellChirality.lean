import Coelestis.ParticlePhysics.AxialAnomalySignedCellChirality

/-! Nonzero mixed-flux and double-negative zero modes of the full smooth cell graph. -/

set_option autoImplicit false

open LinearPMap

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev Kpos : ℝ := 2 * Real.pi
private abbrev Kneg : ℝ := -Kpos

private theorem fluxPos : Kpos * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by simp
private theorem fluxNeg : Kneg * 1 * 1 = 2 * Real.pi * ((-1 : ℤ) : ℝ) := by simp [Kneg]

private theorem exists_signed_mode {K₁ K₂ : ℝ} (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * 1 * 1 = 2 * Real.pi * n₁) (hFlux₂ : K₂ * 1 * 1 = 2 * Real.pi * n₂) :
    ∃ u : CellL2Four 1 1 1 1, u ≠ 0 ∧
      (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ 1 1 K₂ 1 1 (dirac4Field K₁ K₂)) ∧
      cellChirality4 1 1 1 1 u = ((n₁ * n₂).sign : ℂ) • u := by
  let E := t4Embed K₁ 1 1 K₂ 1 1
  let D := dirac4 (l2Dirac K₁ 1 1) (l2Chirality K₁ 1 1) (l2Dirac K₂ 1 1)
  let T := transportOp D E
  let Z := (productZeroModes (l2Dirac K₁ 1 1) (l2Dirac K₂ 1 1)).map E.toLinearMap
  obtain ⟨_, hKer, hDim⟩ := signed_torus_four_dim_cell_zero_modes n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂
  have hRank : Module.finrank ℂ Z = n₁.natAbs * n₂.natAbs := hDim
  have hPos : 0 < Module.finrank ℂ Z := by
    rw [hRank]
    exact Nat.mul_pos (Int.natAbs_pos.mpr hn₁) (Int.natAbs_pos.mpr hn₂)
  have : FiniteDimensional ℂ Z := FiniteDimensional.of_finrank_pos hPos
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  have hMode : ((u : CellL2Four 1 1 1 1), 0) ∈
      _root_.closure (smoothTwistedT4Graph K₁ 1 1 K₂ 1 1 (dirac4Field K₁ K₂)) := by
    rw [signed_smooth_twisted_torus_dirac_graph_closure n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂]
    have hMember : (u : CellL2Four 1 1 1 1) ∈
        (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype := hKer.symm ▸ u.2
    obtain ⟨v, hv, hVu⟩ := hMember
    exact T.closure.mem_graph_iff.mpr ⟨v, hVu, LinearMap.mem_ker.mp hv⟩
  exact ⟨u, fun h => hu (Subtype.ext h), hMode,
    fullSmoothDirac4_zero_mode_signed_chirality n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂ u hMode⟩

example : ∃ u : CellL2Four 1 1 1 1, u ≠ 0 ∧
    (u, 0) ∈ _root_.closure (smoothTwistedT4Graph Kpos 1 1 Kneg 1 1 (dirac4Field Kpos Kneg)) ∧
    cellChirality4 1 1 1 1 u = -u := by
  have hSign : Int.sign (1 * (-1) : ℤ) = -1 := Int.sign_eq_neg_one_of_neg (by norm_num)
  simpa only [hSign, Int.cast_neg, Int.cast_one, neg_one_smul] using
    exists_signed_mode 1 (-1) (by norm_num) (by norm_num) fluxPos fluxNeg

example : ∃ u : CellL2Four 1 1 1 1, u ≠ 0 ∧
    (u, 0) ∈ _root_.closure (smoothTwistedT4Graph Kneg 1 1 Kneg 1 1 (dirac4Field Kneg Kneg)) ∧
    cellChirality4 1 1 1 1 u = u := by
  simpa [Int.sign] using exists_signed_mode (-1) (-1) (by norm_num) (by norm_num) fluxNeg fluxNeg

end

end CoelestisTest.ParticlePhysics
