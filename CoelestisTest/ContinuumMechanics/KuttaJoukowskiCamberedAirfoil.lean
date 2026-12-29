import CoelestisStatements.ContinuumMechanics.KuttaJoukowskiCamberedAirfoil

/-! Known answers for the actual cambered endpoint chord and selected pressure lift. -/

set_option autoImplicit false

noncomputable section

open Complex

namespace Coelestis.ContinuumMechanics

private abbrev testCenter : ℂ := camberedAirfoilCenter 1 1 1

private theorem testCenter_re : testCenter.re < 0 := by
  norm_num [testCenter, camberedAirfoilCenter, Complex.mul_re]

/-- A genuinely cambered circle at zero incidence maps its tip to 2 and its
opposite radius gives a chord of length 20 / √13. -/
example :
    camberedAirfoilInverse 1 testCenter 2 = 1 ∧
    sharpAirfoilChord 1 testCenter = 20 / Real.sqrt 13 := by
  have hTip : sharpAirfoilMap 1 1 = 2 := by norm_num [sharpAirfoilMap]
  have hMem := (sharp_airfoil_geometry 1 testCenter (by norm_num) testCenter_re).2.1
  have hInv := (cambered_airfoil_closed_inverse 1 testCenter (by norm_num) testCenter_re).2.2.1 hMem
  change camberedAirfoilInverse 1 testCenter (sharpAirfoilMap 1 1) = 1 at hInv
  rw [hTip] at hInv
  refine ⟨hInv, ?_⟩
  have hA : ‖(1 : ℂ) - testCenter‖ ^ 2 = 5 := by
    rw [Complex.sq_norm]
    norm_num [testCenter, camberedAirfoilCenter, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have hZ : ‖2 * testCenter - (1 : ℂ)‖ = Real.sqrt 13 := by
    rw [Complex.norm_def]
    congr 1
    norm_num [testCenter, camberedAirfoilCenter, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [(cambered_airfoil_mapped_chord 1 testCenter (by norm_num) testCenter_re).2.2.2, Complex.ofReal_one,
    hA, hZ]
  norm_num

/-- Zero incidence still gives positive lift in this cambered geometry. -/
example : camberedAirfoilLift 1 1 1 1 0 1 0 = 4 * Real.pi := by
  have h := (cambered_airfoil_lift_coeff 1 1 1 1 0 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1
  norm_num at h
  exact h

end Coelestis.ContinuumMechanics
