import Coelestis.Thermodynamics.JouleThomson

/-! Local enthalpy and van der Waals inversion checks for TH-21. -/

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics

-- An enthalpy law H(T,P) = 3T + 2P gives the nonzero isenthalpic slope −2/3.
example : (-(2 / 3) : ℝ) = ((1 : ℝ) * 0 - 2) / 3 := by
  let enthalpy : ℝ × ℝ → ℝ := fun x => 3 * x.1 + 2 * x.2
  let temperature : ℝ → ℝ := fun p => 1 - 2 / 3 * p
  have hTemperature : HasDerivAt temperature (-(2 / 3)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 3)) using 1 <;> first | rfl | simp
  have hEnthalpy : HasFDerivAt enthalpy
      ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (temperature 0, 0) := by
    exact ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hIsenthalpic : HasDerivAt (fun p => enthalpy (temperature p, p)) 0 0 := by
    convert hasDerivAt_const (0 : ℝ) (3 : ℝ) using 1
    ext p
    dsimp [enthalpy, temperature]
    ring
  simpa [temperature] using
    jouleThomson_coefficient (cp := 3) (v := 2) (vT := 0) hTemperature
      (by simpa using hEnthalpy) hIsenthalpic (by norm_num)

-- v(T)=T is tangent to the isobar at (T,v)=(2,2), where the inversion pressure is 1.
example : vdwMolarPressure 4 1 1 2 2 = 1 := by
  have hFirst : HasDerivAt (fun t : ℝ => t / (t - 1)) (-1) 2 := by
    convert (hasDerivAt_id (2 : ℝ)).div ((hasDerivAt_id (2 : ℝ)).sub_const 1)
      (by norm_num) using 1 <;> first | rfl | norm_num
  have hSecond : HasDerivAt (fun t : ℝ => 4 / t ^ 2) (-1) 2 := by
    convert (hasDerivAt_const (2 : ℝ) (4 : ℝ)).div ((hasDerivAt_id (2 : ℝ)).pow 2)
      (by norm_num) using 1 <;> first | rfl | norm_num
  have hIsobaric : HasDerivAt (fun t : ℝ => vdwMolarPressure 4 1 1 t t) 0 2 := by
    convert hFirst.sub hSecond using 1
    · ext t
      simp [vdwMolarPressure]
    · norm_num
  have hInversion := vdw_jouleThomson_inversion (cp := 1) (volume := fun t => t)
    (a := 4) (b := 1) (R := 1) (T := 2) (vT := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hasDerivAt_id 2) hIsobaric
  exact hInversion.mp (by norm_num) |>.2.trans (by norm_num)

end CoelestisTest.Thermodynamics
