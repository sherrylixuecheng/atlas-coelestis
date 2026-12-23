import Coelestis.Spectroscopy.LippertMataga

/-! # Tests for the Lippert–Mataga solvatochromic Stokes shift (SP-11) -/

open Real Coelestis.Intermolecular Coelestis.Spectroscopy

namespace Coelestis.Spectroscopy.LippertMatagaTest

/-- Known answer: for an acetonitrile-like solvent idealised to `ε = 37`, `n² = 2`
(`n = √2`), `Δf = 36/75 − 1/5 = 7/25`. -/
example : orientationPolarizability 37 (Real.sqrt 2) = 7 / 25 := by
  rw [orientationPolarizability_eq _ (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Known answer: a nonpolar solvent with `ε = n²` has `Δf = 0` (no orientational shift). -/
example (n : ℝ) : orientationPolarizability (n ^ 2) n = 0 := by
  simp [orientationPolarizability]

/-- The slow reaction field of the hypotheses, at `ε₀ = 1/(4π)`, `ε = 37`, `n = √2`, `a = 1`. -/
private noncomputable def slowField (μ : ℝ) : ℝ :=
  onsagerReactionCoeff μ (1 / (4 * π)) 37 1 - onsagerReactionCoeff μ (1 / (4 * π)) (Real.sqrt 2 ^ 2) 1

/-- The fast field `R_{n²}` (any choice would do for the shift). -/
private noncomputable def fastField (μ : ℝ) : ℝ :=
  onsagerReactionCoeff μ (1 / (4 * π)) (Real.sqrt 2 ^ 2) 1

/-- Non-vacuity witness: all hypotheses of the Gaussian Lippert–Mataga theorem hold together
(`h = c = a = 1`, `μ_g = 1`, `μ_e = 3`, gas-phase energies `E⁰_abs = E⁰_em = 0`, and the
absorption and emission energies defined by the Franck–Condon and relaxation hypotheses), and the
shift is the known answer `2 · (7/25) · (3 − 1)² = 56/25`. -/
example :
    let Eabs := 0 + noneqSolvationEnergy fastField slowField 3 1
      - noneqSolvationEnergy fastField slowField 1 1
    let Eem := 0 + noneqSolvationEnergy fastField slowField 3 3
      - noneqSolvationEnergy fastField slowField 1 3
    (Eabs - Eem) / (1 * 1) = 56 / 25 := by
  intro Eabs Eem
  rw [lippertMataga_stokesShift_gaussian fastField slowField (ε := 37) (n := Real.sqrt 2)
    (by norm_num) one_pos one_pos one_pos (fun μ => rfl) rfl rfl,
    orientationPolarizability_eq _ (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- The same witness satisfies the hypotheses of the nonnegativity theorem (`ε = 37 ≥ n² = 2 ≥ 1`). -/
example :
    0 ≤ ((0 + noneqSolvationEnergy fastField slowField 3 1
      - noneqSolvationEnergy fastField slowField 1 1)
      - (0 + noneqSolvationEnergy fastField slowField 3 3
      - noneqSolvationEnergy fastField slowField 1 3)) / (1 * 1) :=
  lippertMataga_stokesShift_nonneg fastField slowField (ε := 37) (n := Real.sqrt 2)
    (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) one_pos one_pos one_pos le_rfl
    (fun μ => rfl) rfl rfl

/-- Equilibrium limit: with the split above, a relaxed solvent gives the IM-09 energy. -/
example (μ : ℝ) :
    noneqSolvationEnergy fastField slowField μ μ
      = reactionFieldEnergy μ (onsagerReactionCoeff μ (1 / (4 * π)) 37 1) :=
  noneqSolvationEnergy_self fastField slowField (fun μ => by simp [fastField, slowField]) μ

end Coelestis.Spectroscopy.LippertMatagaTest
