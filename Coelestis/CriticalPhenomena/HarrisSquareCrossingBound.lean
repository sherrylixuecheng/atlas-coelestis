import Coelestis.CriticalPhenomena.HarrisFixedAspectReduction
import PaperLib.Probability.Percolation.PlanarCrossing

/-!
# CP-126 · The self-dual square bound for ordinary rectangular events

The existing self-dual crossing theorem uses a rectangle of lattice height
(n-1) with some boundary bonds omitted. Every such crossing is a crossing
of the ordinary closed (n)-by-(n) square. Therefore any ordinary
integer rectangle with positive horizontal length (n) and vertical
width at least (n) has horizontal crossing probability at least one half
at density one half.

The result supplies the square starting estimate, and excludes no
boundary bonds from the ordinary rectangle. The positive uniform bound
for crossings in the long direction of rectangles is separate. See
Bollobás and Riordan, arXiv:math/0410359, Corollary 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- The bond-restricted self-dual rectangle crossing is an ordinary closed-square crossing. -/
theorem harris_selfDualRectangleCrossing_subset_square (n : ℕ) :
    rectLRCrossing n ⊆ harrisOpenRectangleCrossing n n := by
  intro ω h
  obtain ⟨a, b, ha₀, haN, hb₀, hbN, P, hEdges⟩ := mem_rectLRCrossing.mp h
  let S : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ n}
  let H := gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω)
  have hTransfer : ∀ e ∈ P.edges, e ∈ H.edgeSet := by
    intro e he
    obtain ⟨hGrid, hOpen⟩ := by
      have hOpenEdge := P.edges_subset_edgeSet he
      rw [bondOpenGraph_edgeSet] at hOpenEdge
      exact hOpenEdge
    obtain ⟨g, hg⟩ := hEdges e he
    have hInside : ∀ p ∈ e, p ∈ S := by
      intro p hp
      obtain ⟨hp₀, hpN, hq₀, hqN⟩ :=
        mem_rectPrimalVertices.mp (mem_rectPrimalVertices_of_mem_rectPrimalEdges hg hp)
      exact ⟨hp₀, hpN, hq₀, hqN.le⟩
    change e ∈ (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω)).edgeSet
    rw [bondOpenGraph_edgeSet]
    exact ⟨hGrid, by simpa only [harrisOpenStripConfig, harrisStripConfig,
      MeasurableEquiv.apply_symm_apply, ite_eq_left hInside] using hOpen⟩
  exact ⟨(0, a), ⟨le_rfl, by omega, ha₀, haN.le⟩, rfl,
    ((n : ℤ), b), ⟨by omega, le_rfl, hb₀, hbN.le⟩, rfl, ⟨P.transfer H hTransfer⟩⟩

/-- At density one half, an ordinary rectangle crossed along its shorter dimension
has crossing probability at least one half. -/
theorem harris_half_le_openRectangleCrossing_of_length_le_width {n : ℕ} {W : ℤ}
    (hn : 0 < n) (hWide : (n : ℤ) ≤ W) :
    ENNReal.ofReal (1 / 2) ≤ gridGraphZ2.bondMeasure harrisHalf (harrisOpenRectangleCrossing n W) := by
  let μ := gridGraphZ2.bondMeasure harrisHalf
  have h0 : (1 : ℝ) / 2 ≤ μ.real (rectLRCrossing n) :=
    half_le_bondMeasure_real_rectLRCrossing hn
  have hSelfDual : ENNReal.ofReal (1 / 2) ≤ μ (rectLRCrossing n) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal h0
  exact hSelfDual.trans ((measure_mono (harris_selfDualRectangleCrossing_subset_square n)).trans
    (measure_mono (harris_openRectangleCrossing_subset (by omega) le_rfl hWide)))

end Coelestis.CriticalPhenomena
