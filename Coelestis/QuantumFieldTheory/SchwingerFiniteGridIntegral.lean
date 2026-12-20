import Coelestis.QuantumFieldTheory.SchwingerProductLimit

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
    have : 0 < Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) / b := by positivity
    linarith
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
