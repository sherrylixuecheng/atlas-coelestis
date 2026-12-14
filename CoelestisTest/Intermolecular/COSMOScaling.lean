import Coelestis.Intermolecular.COSMOScaling

/-! # Tests for the COSMO dielectric scaling (IM-10) -/

open Filter Topology Set Real Coelestis.Intermolecular

namespace Coelestis.Intermolecular.COSMOTest

/-- The hypotheses can hold together: `ε = 2`, `x = 0` and `x = ½` satisfy `ε ≥ 1`, `x ≥ 0`,
and the monotonicity theorem applies to `1 < 2`. -/
example : cosmoScaling 0 1 < cosmoScaling 0 2 :=
  cosmoScaling_strictMonoOn le_rfl (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num)) (by norm_num)

example : cosmoScaling (1 / 2) 1 < cosmoScaling (1 / 2) 2 :=
  cosmoScaling_strictMonoOn (by norm_num) (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num))
    (by norm_num)

/-- Known answers at water-like `ε = 80`: `f₀ = 79/80`, `f_{1/2} = 158/161`. -/
example : cosmoScaling 0 80 = 79 / 80 := by norm_num [cosmoScaling]

example : cosmoScaling (1 / 2) 80 = 158 / 161 := by norm_num [cosmoScaling]

/-- Known answer: at `ε = 2` the difference is `(2 − 1)/(2·4 + 2) = 1/10 ≤ 1/4`. -/
example : cosmoScaling 0 2 - cosmoScaling (1 / 2) 2 = 1 / 10 := by
  rw [cosmoScaling_zero_sub_half (by norm_num)]; norm_num

example : |cosmoScaling 0 2 - cosmoScaling (1 / 2) 2| ≤ 1 / 4 := by
  have := abs_cosmoScaling_zero_sub_half_le (ε := 2) (by norm_num)
  norm_num at this ⊢
  exact this

/-- The conductor limit along `ε = 1, 2, 3, …`, specialised to `x = ½`. -/
example : Tendsto (fun n : ℕ => cosmoScaling (1 / 2) n) atTop (𝓝 1) :=
  (cosmoScaling_tendsto_one _).comp tendsto_natCast_atTop_atTop

/-- The Born link at `ε = 2`: `ΔG_solv = −(q²/(8π ε₀ a)) · ½`. -/
example (q : ℝ) : bornSolvationEnergy q 1 2 1 = -(q ^ 2 / (8 * π)) * (1 / 2) := by
  rw [bornSolvationEnergy_eq_cosmoScaling q one_pos (by norm_num) one_pos]
  norm_num [cosmoScaling]

end Coelestis.Intermolecular.COSMOTest
