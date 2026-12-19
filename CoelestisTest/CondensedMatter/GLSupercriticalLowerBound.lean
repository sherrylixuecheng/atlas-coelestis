import Coelestis.CondensedMatter.GLSupercriticalLowerBound

/-! CD-20 · Calibration equality in the superconducting bulk and a supercritical witness. -/

set_option autoImplicit false
open Set

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example (κ : ℝ) : glPlanarDensity κ 1 0 0 0 = 0 := by
  simp [glPlanarDensity]

example : (glInterfaceEnergies 1).Nonempty ∧ BddBelow (glInterfaceEnergies 1) ∧
    sInf (glInterfaceEnergies 1) < 0 := by
  obtain ⟨L, _, hL⟩ := gl_exact_whole_line_trial
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
  exact ⟨⟨_, hL 1⟩, gl_interface_energies_bddBelow 1,
    gl_supercritical_infimum_strictly_negative ((div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by simpa only [one_mul] using hs))⟩

end CoelestisTest.CondensedMatter
