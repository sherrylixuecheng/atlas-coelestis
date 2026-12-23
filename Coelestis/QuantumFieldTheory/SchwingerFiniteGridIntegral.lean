import Coelestis.QuantumFieldTheory.SchwingerProductLimit

/-!
# QF-156 · Finite regulated transverse-grid pair-production log identity

For field strength `b > 0`, mass `m > 0` and a regulator `0 < ε < 1`, the
regulated occupation of a transverse mode `(x, y)` is
`ε * exp (-π (m² + x² + y²) / b)` (`schwingerRegulatedOccupation`). For a
supplied finite set of grid bins with momenta `grid i` and natural-number
multiplicities `count i`, minus the logarithm of the no-pair product
`spinorVacuumProduct` equals the multiplicity-weighted sum of the individual
terms `-log (1 - occupation)`.

Proof sketch: each unregulated occupation is an exponential of a negative
number, hence in `(0, 1)`; multiplying by `ε < 1` keeps every regulated
occupation below `1`, and `spinorVacuumProduct_rate` (with unit rate
denominator) gives the logarithmic identity.

This excludes the Dirac scattering connection, continuum or infinite-grid
limits, longitudinal mode counting, and identification with the one-loop
vacuum-decay rate. Catalogue: QF-156 (proposition QF-156.1), scope-closed
child of QF-25.
-/

open scoped BigOperators
namespace Coelestis.QuantumFieldTheory
set_option autoImplicit false

noncomputable def schwingerRegulatedOccupation (b m ε x y : ℝ) : ℝ :=
  ε * schwingerModeOccupation b m x y

theorem schwinger_finite_grid_pair_integral
    (b m ε : ℝ) (hb : 0 < b) (hm : 0 < m) (hε : 0 < ε) (hε1 : ε < 1)
    {ι : Type*} (grid : ι → ℝ × ℝ) (bins : Finset ι) (count : ι → ℕ) :
    -Real.log (spinorVacuumProduct bins count
      (fun i => schwingerRegulatedOccupation b m ε (grid i).1 (grid i).2)) =
      ∑ i ∈ bins, (count i : ℝ) *
        (-Real.log (1 - schwingerRegulatedOccupation b m ε (grid i).1 (grid i).2)) := by
  have hq : ∀ x y : ℝ, schwingerModeOccupation b m x y < 1 := by
    intro x y
    unfold schwingerModeOccupation
    apply Real.exp_lt_one_iff.mpr
    have hnum : 0 < Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) := by positivity
    have hneg := neg_lt_zero.mpr (div_pos hnum hb)
    convert hneg using 1 <;> ring
  have hOcc : ∀ i ∈ bins,
      schwingerRegulatedOccupation b m ε (grid i).1 (grid i).2 < 1 := by
    intro i hi
    unfold schwingerRegulatedOccupation
    have hpos : 0 < schwingerModeOccupation b m (grid i).1 (grid i).2 :=
      Real.exp_pos _
    have hlt : schwingerModeOccupation b m (grid i).1 (grid i).2 < 1 := hq _ _
    calc
      ε * schwingerModeOccupation b m (grid i).1 (grid i).2 <
          1 * schwingerModeOccupation b m (grid i).1 (grid i).2 :=
        mul_lt_mul_of_pos_right hε1 hpos
      _ < 1 := by simpa using hlt
  have h := spinorVacuumProduct_rate bins count
    (fun i => schwingerRegulatedOccupation b m ε (grid i).1 (grid i).2) 1 hOcc
  simpa [div_one, mul_one] using h

end Coelestis.QuantumFieldTheory
