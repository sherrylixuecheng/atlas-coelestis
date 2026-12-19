import Coelestis.CondensedMatter.BCSFreeEnergyGap

open Coelestis.CondensedMatter

example : bcsLevelEnergy 0 2 = 2 := by
  have h : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
  simpa [bcsLevelEnergy] using h

example :
    HasDerivAt (bcsFiniteFreeEnergy (fun _ : Unit => 0)
      (2 * Real.cosh 1 / Real.sinh 1) 2) 0 1 := by
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  have hc := Real.cosh_pos 1
  apply (bcs_finite_gap_iff_stationary (ξ := fun _ : Unit => 0)
    (g := 2 * Real.cosh 1 / Real.sinh 1) (Δ := 1) (β := 2)
    (div_pos (mul_pos (by norm_num) hc) hs) (by norm_num) (by norm_num)).mpr
  simp [bcsLevelEnergy]
  field_simp [hc.ne', hs.ne']
