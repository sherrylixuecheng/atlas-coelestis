import CoelestisStatements.CriticalPhenomena.BerlinKacCondensedAction

/-!
# CP-57 · Uniform Fourier cells for the periodic hypercube (part of CP-19)

Partition the unit cube by half-open cells with a left-endpoint Fourier
label in each coordinate. Each carries exactly the reciprocal cardinality.
The continuum dispersion uses 1 − cos, matching berlinKacTorusGap rather
than the twice-as-large convention used for the infrared test.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

noncomputable def bkCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun _ => Ico 0 1

noncomputable def bkTile {d L : ℕ} (k : Fin d → Fin (L+1)) : Set (Fin d → ℝ) :=
  Set.pi univ fun j => Ico ((k j).val / (L+1:ℝ)) (((k j).val + 1:ℝ) / (L+1:ℝ))

noncomputable def bkCell {d : ℕ} (L : ℕ) (x : Fin d → ℝ) (j : Fin d) : Fin (L+1) :=
  if h : ⌊x j * (L+1:ℝ)⌋₊ < L+1 then ⟨_,h⟩ else 0

noncomputable def bkCubeGap {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j, (1 - Real.cos (2 * Real.pi * x j))

variable {d L : ℕ}

theorem bk_cube_measurable (d : ℕ) : MeasurableSet (bkCube d) := by
  sorry

theorem bk_tile_subset (k : Fin d → Fin (L+1)) : bkTile k ⊆ bkCube d := by
  sorry

theorem bk_tile_index (k : Fin d → Fin (L+1)) (x : Fin d → ℝ) (hx : x ∈ bkCube d) :
    x ∈ bkTile k ↔ bkCell L x = k := by
  sorry

theorem bk_tile_volume (k : Fin d → Fin (L+1)) :
    (volume.restrict (bkCube d)).real (bkTile k) =
      (Fintype.card (Fin d → Fin (L+1)) : ℝ)⁻¹ := by
  sorry

theorem bk_uniform_cells (d L : ℕ) :
    BKCells (volume.restrict (bkCube d)) (bkCell (d := d) L) := by
  sorry

theorem bk_cube_mesh_error (d L : ℕ) :
    ∀ᵐ x ∂volume.restrict (bkCube d),
      |berlinKacTorusGap d L (bkCell L x) - bkCubeGap x| ≤
        (d:ℝ) * (2 * Real.pi / (L+1:ℝ)) := by
  sorry

/-- Actual torus saddles. The positivity and integrability hypotheses
concern only the continuum cosine symbol, not the discrete sums. -/
theorem berlinKac_torus_condensed_limit (d : ℕ) (β : ℝ) (hb : 0 < β)
    (hg : ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x)
    (hl : IntegrableOn (fun x => Real.log (bkCubeGap x)) (bkCube d))
    (hi : IntegrableOn (fun x => (bkCubeGap x)⁻¹) (bkCube d))
    (hc : (∫ x in bkCube d, (bkCubeGap x)⁻¹) ≤ β) :
    ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L+1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L+1)) : ℝ)) atTop
        (𝓝 (-(∫ x in bkCube d, Real.log (bkCubeGap x)))) := by
  sorry

end Coelestis.CriticalPhenomena
