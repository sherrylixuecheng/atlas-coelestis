import Coelestis.ContinuumMechanics.KelvinHelmholtz

namespace Coelestis.ContinuumMechanics

/-- Equal density and unit opposite velocities admit unit real growth at unit wavenumber. -/
example : ∃ a b : ℂ, a = 1 - Complex.I ∧ -b = 1 + Complex.I ∧
    (1 - Complex.I) * a = (1 + Complex.I) * b := by
  have h := (kelvin_helmholtz_dispersion_iff (ρl := 1) (ρu := 1)
    (Ul := -1) (Uu := 1) (lam := 1) (k := 1) (by norm_num)).mpr
  norm_num at h
  have hzero : (1 - Complex.I) ^ 2 + (1 + Complex.I) ^ 2 = 0 := by
    linear_combination 2 * Complex.I_sq
  simpa [sub_eq_add_neg] using h (by simpa [sub_eq_add_neg] using hzero)

end Coelestis.ContinuumMechanics
