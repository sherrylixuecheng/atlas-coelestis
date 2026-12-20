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

/- Non-vacuity of the MR-18 gluing hypotheses: unit constants with `η = 1/2`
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
