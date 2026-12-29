import Coelestis.NuclearPhysics.SquareWellEffectiveRange

/-! NP-10 · Matched square-well examples at finite length and threshold resonance. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics

/-- At radius 1 and κ = π the exterior zero-energy wave is `1 − r`. -/
example : squareWellScatteringWave Real.pi 1 0 2 = -1 := by
  have h := (squareWell_zero_energy_exterior Real.pi_pos (R := 1)).1 2 (by norm_num)
  norm_num [Real.sin_pi, Real.cos_pi] at h ⊢
  exact h

/-- At κR = π the nonzero scattering length is one and the effective range is
`2/3 − 1/π²`. At this depth the well already supports a bound state. -/
example : HasEffectiveRange (squareWellScatteringPhase Real.pi 1) 1
    (2 / 3 - (Real.pi ^ 2)⁻¹) := by
  have h := (squareWell_hasEffectiveRange Real.pi_pos (R := 1) (by norm_num)
    (by norm_num [Real.sin_pi, Real.cos_pi])).1
  convert h using 1 <;> norm_num [Real.sin_pi, Real.cos_pi, div_eq_mul_inv] <;> ring

/-- At the first threshold resonance the inverse length vanishes and the range is the well radius. -/
example : HasEffectiveRange (squareWellScatteringPhase (Real.pi / 2) 1) 0 1 := by
  have h := (squareWell_hasEffectiveRange (half_pos Real.pi_pos) (R := 1) (by norm_num)
    (by simp [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.pi_pos.ne'])).1
  simpa [Real.sin_pi_div_two, Real.cos_pi_div_two] using h

end CoelestisTest.NuclearPhysics
