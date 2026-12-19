import Coelestis.CondensedMatter.GLSurfaceEnergySign

/-! CD-20 · Tests for the surface-energy sign assembly: the hypothesis 0 < κ of the headline
holds on each side of κ = 1/√2 (κ = 1/2 and κ = 1), and known answers for the sign of the
infimum and the critical minimum. -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

private theorem half_lt_crit : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem crit_lt_one : 1 / Real.sqrt 2 < (1 : ℝ) := by
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 2), one_mul]
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  rwa [Real.sqrt_one] at h

/-- Known answer (type I side): at κ = 1/2 the surface energy is positive. -/
example : 0 < sInf (glInterfaceEnergies (1 / 2)) :=
  ((gl_surface_energy_sign (1 / 2) (by norm_num)).2.1) half_lt_crit

/-- Known answer (type II side): at κ = 1 the surface energy is negative, and the iff form
rules out a positive value. -/
example : sInf (glInterfaceEnergies 1) < 0 ∧ ¬ 0 < sInf (glInterfaceEnergies 1) := by
  have h := gl_surface_energy_sign_iff 1 one_pos
  exact ⟨h.2.2.2 crit_lt_one, fun hpos => absurd (h.1.1 hpos) (not_lt.2 crit_lt_one.le)⟩

/-- Known answer at criticality: the infimum is 0 and is attained. -/
example : sInf (glInterfaceEnergies (1 / Real.sqrt 2)) = 0 ∧
    IsLeast (glInterfaceEnergies (1 / Real.sqrt 2)) 0 :=
  (gl_surface_energy_sign (1 / Real.sqrt 2) (by positivity)).2.2.1 rfl

/-- Non-vacuity: the admissible set is nonempty at every κ (the critical profile is a trial
state), so the infimum is not the junk value `sInf ∅`; here at κ = 1. -/
example : (glInterfaceEnergies 1).Nonempty := by
  obtain ⟨L, -, hL⟩ := gl_exact_whole_line_trial
  exact ⟨_, hL 1⟩

end Coelestis.CondensedMatter
