import Coelestis.MaterialsResponse.LindhardLimits

/-! Concrete checks for the Lindhard Thomas–Fermi limit and Kohn-point singularity. -/

set_option autoImplicit false

open DFT.Continuum.HEG.LinearResponse (lindhard)

namespace Coelestis.MaterialsResponse

/- Known answers of the vendored branches: `F(0) = 1` and `F(1) = 1/2`. -/
example : lindhard 0 = 1 := by norm_num [lindhard]

example : lindhard 1 = 1 / 2 := by norm_num [lindhard]

/- Known answer: with all constants 1, `k_TF² = 1/π²`. -/
example : thomasFermiWavevectorSq 1 1 1 1 1 1 = 1 / Real.pi ^ 2 := by
  norm_num [thomasFermiWavevectorSq]

/- Known answer: at `z = 1/2` the closed-form derivative is
`1 − (5/4) log 3`. -/
example : lindhardDeriv (1 / 2) = 1 - 5 / 4 * (Real.log (3 / 2) - Real.log (1 / 2)) := by
  norm_num [lindhardDeriv]

/- Non-vacuity of the MR-17 gluing hypotheses: unit constants with `η = 1/2`
(so `k T η = ħ² k_F²/(2m) = 1/2`). -/
example : Stoodfast.Materials.ThomasFermi.specTF 1 1 1 1 1 1 1 (1 / 2) ^ 2 *
    thomasFermiWavevectorSq 1 1 1 1 1 1 = 1 :=
  specTF_sq_mul_thomasFermiWavevectorSq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/- Non-vacuity of the derivative hypotheses on each side of the Kohn point. -/
example : HasDerivAt lindhard (lindhardDeriv (1 / 2)) (1 / 2) :=
  lindhard_hasDerivAt (by norm_num) (by norm_num)

example : HasDerivAt lindhard (lindhardDeriv 2) 2 :=
  lindhard_hasDerivAt (by norm_num) (by norm_num)

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.MaterialsResponse

/-! Lindhard's static dielectric function from the response integral. Known answer: at the
Kohn point `q = 2k_F` (`F(1) = 1/2`) with `ħ = m = k_F = 1` the static response is `−1/(2π²)`. -/

example : staticLindhardResponse 1 1 1 2 = -(1 / (2 * Real.pi ^ 2)) := by
  rw [staticLindhardResponse_eq one_ne_zero one_ne_zero one_pos two_pos,
    show (2 : ℝ) / (2 * 1) = 1 by norm_num]
  norm_num [lindhard]

/-! Non-vacuity: the hypotheses hold for physical parameters, and the RPA dielectric function is
then Lindhard's `1 + (k_TF²/q²) F(q/(2k_F))`. -/

example : rpaStaticDielectric 11 (885 / 100) (16 / 10) (91 / 10) (105 / 100) 1 (1 / 2) =
    lindhardDielectric 11 (885 / 100) (16 / 10) (91 / 10) (105 / 100) 1 (1 / 2) :=
  rpaStaticDielectric_eq_lindhardDielectric (by norm_num) (by norm_num) one_pos (by norm_num)

end Coelestis.MaterialsResponse
