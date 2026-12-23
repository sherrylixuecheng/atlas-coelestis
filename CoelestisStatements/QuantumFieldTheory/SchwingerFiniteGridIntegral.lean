import CoelestisStatements.QuantumFieldTheory.SchwingerProductLimit

/-!
# QF-156 · Finite regulated transverse-grid pair-production identity (part of QF-25)

For a finite transverse grid, positive field strength and mass, and a regulator
in `(0,1)`, the independent-mode no-pair product has an exact logarithmic
identity. The grid and multiplicities are supplied data. This does not derive
the Dirac connection, the continuum limit, or the complete vacuum-decay rate.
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
  sorry

end Coelestis.QuantumFieldTheory
