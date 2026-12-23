import Coelestis.Microstructure.MullinsSekerkaFiniteSector

/-! MK-12 finite-sector nonpositivity: non-vacuity and a known answer. -/
set_option autoImplicit false

namespace Coelestis.Microstructure

/-- With Δ = Γ = R = M = 1 the modes m = 1, 2 have growth 1·(1 − 14) = −13 and
2·(1 − 22) = −42, so the unit-weight sum is −55. -/
example : ∑ m ∈ ({1, 2} : Finset ℕ), (1 : ℝ) * mullinsSekerkaModeGrowth m 1 1 1 1 = -55 := by
  simp only [one_mul]
  rw [Finset.sum_pair (by norm_num), mullinsSekerkaModeGrowth_factor 1 1 1 1 1 one_pos,
    mullinsSekerkaModeGrowth_factor 2 1 1 1 1 one_pos]
  simp [mullinsSekerkaModeFactor]
  norm_num

/-- The hypotheses hold together at R = 1 ≤ 14 with unit weights on {1, 2}. -/
example : ∑ m ∈ ({1, 2} : Finset ℕ), (1 : ℝ) * mullinsSekerkaModeGrowth m 1 1 1 1 ≤ 0 :=
  mullinsSekerka_finite_sector_nonpositive {1, 2} (fun _ => 1) 1 1 1 1
    one_pos zero_le_one one_pos (by norm_num) one_pos (fun _ _ => zero_le_one)

end Coelestis.Microstructure
