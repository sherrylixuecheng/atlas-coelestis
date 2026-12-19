import Coelestis.Plasma.BohmSheath

/-! # Cold-ion Bohm threshold tests (PL-20) -/

namespace Coelestis.Plasma

example : bohmCharge 2 0 = 0 := (bohm_charge_edge 2).1

example : (1 : ℝ) / 2 = (Real.sqrt (1 + 2 * (3 / 2)))⁻¹ := by
  apply bohm_ion_density_of_flux_energy (s := 2) <;> norm_num

private theorem threshold_right_min : IsLocalMinOn (bohmCharge 1) (Set.Ici 0) 0 := by
  apply IsMinOn.isLocalMinOn
  intro x hx
  have hx' : 0 ≤ x := hx
  rw [(bohm_charge_edge 1).1]
  have hs : 0 < Real.sqrt (1 + 2 * x) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt (1 + 2 * x) ≤ Real.exp x := by
    apply le_trans _ (show 1 + x ≤ Real.exp x from by simpa [add_comm] using Real.add_one_le_exp x)
    exact (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  change 0 ≤ bohmCharge 1 x
  unfold bohmCharge
  rw [neg_one_mul, Real.exp_neg, sub_nonneg]
  exact inv_anti₀ hs hle

example : Real.sqrt ((1 : ℝ) / 1) ≤ 1 := by
  apply bohm_entrance_speed (M := 1) (T := 1) (u := 1) (by norm_num) (by norm_num) (by norm_num)
  simpa using threshold_right_min

end Coelestis.Plasma
