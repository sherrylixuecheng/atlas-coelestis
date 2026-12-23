import Coelestis.SoftMatter.OnsagerQuadrupoleSubspinodal

/-!
# PS-13 · Tests for the Onsager quadrupole subspinodal estimate

Non-vacuity: the hard-rod theorem needs `c π L² D = 398/25`; the rods `L = D = 1` with
concentration `c = 398/(25 π)` satisfy it, so `onsager_hard_rod_subspinodal` gives a
nematic trial state of lower free energy below the isotropic spinodal `cπL²D = 16`. Known
answers: the isotropic entropy vanishes, the trial quadrupole equals `1` at the pole, and
`onsager_quadrupole_pair_at` gives the isotropic excluded volume `π L² D / 2`.
-/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

/-- Known answer: zero entropy cost for the isotropic state. -/
example : onsagerQuadrupoleEntropy 0 = 0 := by
  simp [onsagerQuadrupoleEntropy]

/-- Known answer: the trial density at the pole. -/
example : 1 + (1 / 10 : ℝ) * onsagerTrialQuadrupole 1 = 11 / 10 := by
  norm_num [onsagerTrialQuadrupole]

/-- Known answer through `onsager_quadrupole_pair_at`: unit rods have isotropic excluded
volume `π / 2`. -/
example : onsagerQuadrupolePairAt 1 1 0 = Real.pi / 2 := by
  rw [onsager_quadrupole_pair_at]
  ring

/-- Through the entropy subspinodal theorem. -/
example : onsagerQuadrupoleEntropy (1 / 10) < (199 / 2000) * (1 / 10) ^ 2 :=
  sub_neg.mp onsager_quadrupole_subspinodal.2

/-- Non-vacuity: unit rods at `c = 398/(25 π)` satisfy the hypothesis of the hard-rod
theorem, which yields an ordered state of lower free energy. -/
example : ∃ c L D : ℝ, 0 < c ∧ 0 < L ∧ 0 < D ∧ c * (Real.pi * L ^ 2 * D) < 16 ∧
    onsagerQuadrupoleEntropy (1 / 10) + c / 2 * onsagerQuadrupolePairAt L D (1 / 10) <
      c / 2 * onsagerQuadrupolePairAt L D 0 :=
  ⟨398 / 25 / Real.pi, 1, 1, by positivity, one_pos, one_pos,
    onsager_hard_rod_subspinodal _ 1 1 (by
      simp only [one_pow, mul_one]
      exact div_mul_cancel₀ _ Real.pi_ne_zero)⟩

end CoelestisTest.SoftMatter
