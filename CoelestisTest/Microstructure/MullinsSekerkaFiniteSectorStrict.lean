import Coelestis.Microstructure.MullinsSekerkaFiniteSectorStrict

/-! MK-12 strict finite-sector decay: non-vacuity at a radius below threshold and a known answer. -/
set_option autoImplicit false

namespace Coelestis.Microstructure

/-- R = 1 < 14 = 14Γ/Δ with positive modes {1, 2} and unit weights. -/
example : ∑ m ∈ ({1, 2} : Finset ℕ), (1 : ℝ) * mullinsSekerkaModeGrowth m 1 1 1 1 < 0 :=
  mullinsSekerka_finite_sector_strict_negative {1, 2} (fun _ => 1) 1 1 1 1
    one_pos zero_le_one one_pos (by norm_num) one_pos ⟨1, by simp⟩
    (fun m hm => by simp at hm; omega) (fun _ _ => one_pos)

/-- Known answer just below the threshold: Δ = Γ = M = 1, R = 13 < 14 and the single
quadrupole mode m = 1 with unit weight. The growth is 1·1/13³·(13 − 14) = −1/2197, which the
theorem certifies as strictly negative. -/
example : ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) * mullinsSekerkaModeGrowth m 1 1 13 1 < 0 ∧
    ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) * mullinsSekerkaModeGrowth m 1 1 13 1 = -1 / 2197 := by
  refine ⟨mullinsSekerka_finite_sector_strict_negative {1} (fun _ => 1) 1 1 13 1
    one_pos zero_le_one (by norm_num) (by norm_num) one_pos ⟨1, by simp⟩
    (fun m hm => by simp at hm; omega) (fun _ _ => one_pos), ?_⟩
  rw [Finset.sum_singleton, one_mul, mullinsSekerkaModeGrowth_factor 1 1 1 13 1 (by norm_num)]
  norm_num [mullinsSekerkaModeFactor]

end Coelestis.Microstructure
