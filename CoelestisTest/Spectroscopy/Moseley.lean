import Coelestis.Spectroscopy.Moseley

/-! Exact model checks for the Fe and Co Kα frequencies (SP-19). -/

namespace Coelestis.Spectroscopy

-- The choice ER = 4 and h = 3 sets the common frequency coefficient to 1.
-- Fe and Co then have model frequencies 25² and 26², respectively.
example : ∃ νFe νCo : ℝ,
    3 * νFe = unitScreenedHydrogenicEnergy 4 26 2 - unitScreenedHydrogenicEnergy 4 26 1 ∧
    3 * νCo = unitScreenedHydrogenicEnergy 4 27 2 - unitScreenedHydrogenicEnergy 4 27 1 ∧
    νCo / νFe = 676 / 625 ∧ Real.sqrt νCo / Real.sqrt νFe = 26 / 25 := by
  have hFe : 3 * (625 : ℝ) =
      unitScreenedHydrogenicEnergy 4 26 2 - unitScreenedHydrogenicEnergy 4 26 1 := by
    norm_num [unitScreenedHydrogenicEnergy]
  have hCo : 3 * (676 : ℝ) =
      unitScreenedHydrogenicEnergy 4 27 2 - unitScreenedHydrogenicEnergy 4 27 1 := by
    norm_num [unitScreenedHydrogenicEnergy]
  refine ⟨625, 676, hFe, hCo, rfl, ?_⟩
  rw [moseley_kAlpha_sqrt_frequency (by norm_num) (by norm_num) (by norm_num) hCo,
    moseley_kAlpha_sqrt_frequency (by norm_num) (by norm_num) (by norm_num) hFe]
  norm_num [Real.sqrt_one]

-- At the same normalization the model has a unit square-root step from Fe to Co.
example : Real.sqrt ((((27 : ℕ) : ℝ) - 1) ^ 2) -
    Real.sqrt ((((26 : ℕ) : ℝ) - 1) ^ 2) = 1 := by
  let ν (Z : ℕ) : ℝ := ((Z : ℝ) - 1) ^ 2
  have hPhoton (Z : ℕ) (_hZ : 2 ≤ Z) : 3 * ν Z =
      unitScreenedHydrogenicEnergy 4 Z 2 - unitScreenedHydrogenicEnergy 4 Z 1 := by
    norm_num [ν, unitScreenedHydrogenicEnergy] <;> ring
  change Real.sqrt (ν (26 + 1)) - Real.sqrt (ν 26) = 1
  rw [moseley_kAlpha_sqrt_frequency_step (Z := 26)
    (by norm_num) (by norm_num) (by norm_num) hPhoton]
  norm_num [Real.sqrt_one]

end Coelestis.Spectroscopy
