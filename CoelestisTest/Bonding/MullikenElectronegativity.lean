import Coelestis.Bonding.MullikenElectronegativity

/-!
# Tests for CB-05 · Mulliken electronegativity

Data: hydrogen with `I = 68/5` (13.6 eV) and `A = 3/4` (0.75 eV), energies measured from `H⁺`:
`E(H⁺) = 0`, `E(H) = -68/5`, `E(H⁻) = -287/20`.

1. **The hypotheses can hold together:** these data are convex (`A ≤ I`, the hypothesis of
   `threeSector_numberEnsembleEnergy`) and have `I ≠ A` (so the kink of CB-05.4 is real).
2. **Known answers.** `χ_M = 287/40` (7.175 eV); the quadratic slope at `N` is `-287/40`; the
   one-sided slopes are `-68/5` and `-3/4`; the piecewise-linear model at `x = 1/2` is `-559/40`,
   and so is lean_dft's ensemble energy at `ν = 3/2` electrons.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding

/-- Test 1: convex data with a genuine derivative discontinuity exist. -/
example : ∃ Em E0 Ep : ℝ, electronAffinity E0 Ep ≤ ionizationEnergy Em E0 ∧
    ionizationEnergy Em E0 ≠ electronAffinity E0 Ep :=
  ⟨0, -68 / 5, -287 / 20, by
    simp only [electronAffinity, ionizationEnergy]
    norm_num⟩

/-- Test 2a: `I = 68/5`, `A = 3/4`, `χ_M = 287/40`. -/
example : ionizationEnergy 0 (-68 / 5) = 68 / 5 ∧ electronAffinity (-68 / 5) (-287 / 20) = 3 / 4 ∧
    mullikenElectronegativity (68 / 5) (3 / 4) = 287 / 40 := by
  simp only [ionizationEnergy, electronAffinity, mullikenElectronegativity]
  norm_num

/-- Test 2b: the quadratic slope at `N` is `-χ_M = -287/40` (via CB-05.1). -/
example : deriv (threePointQuad 0 (-68 / 5) (-287 / 20)) 0 = -287 / 40 := by
  have h := mulliken_eq_neg_deriv_threePointQuad (0 : ℝ) (-68 / 5) (-287 / 20)
  simp only [ionizationEnergy, electronAffinity, mullikenElectronegativity] at h
  linarith

/-- Test 2c: one-sided slopes `-68/5` and `-3/4`, and no derivative at `N` (via CB-05.3/4). -/
example :
    HasDerivWithinAt (pieceLinEnergy 0 (-68 / 5) (-287 / 20)) (-(68 / 5)) (Set.Iic 0) 0 ∧
      HasDerivWithinAt (pieceLinEnergy 0 (-68 / 5) (-287 / 20)) (-(3 / 4)) (Set.Ici 0) 0 ∧
      ¬ DifferentiableAt ℝ (pieceLinEnergy 0 (-68 / 5) (-287 / 20)) 0 := by
  have hI : ionizationEnergy (0 : ℝ) (-68 / 5) = 68 / 5 := by
    simp only [ionizationEnergy]; norm_num
  have hA : electronAffinity (-68 / 5 : ℝ) (-287 / 20) = 3 / 4 := by
    simp only [electronAffinity]; norm_num
  obtain ⟨hl, hr⟩ := pieceLinEnergy_hasDerivWithinAt (0 : ℝ) (-68 / 5) (-287 / 20)
  rw [hI] at hl
  rw [hA] at hr
  refine ⟨hl, hr, fun hd => ?_⟩
  have := (pieceLinEnergy_differentiableAt_iff (0 : ℝ) (-68 / 5) (-287 / 20)).1 hd
  rw [hI, hA] at this
  norm_num at this

/-- Test 2d: the piecewise-linear model at `x = 1/2` is `E0 - A/2 = -559/40`, from the
definition. -/
example : pieceLinEnergy 0 (-68 / 5) (-287 / 20) (1 / 2) = -559 / 40 := by
  simp only [pieceLinEnergy, ionizationEnergy, electronAffinity]
  norm_num

/-- Test 2e: lean_dft's ensemble energy of `H⁺, H, H⁻` at `3/2` electrons is `-559/40`
(via CB-05.7). -/
example : DFT.Lattice.KohnSham.numberEnsembleEnergy (threeSectorEnergies 0 (-68 / 5) (-287 / 20))
    (1 + 1 / 2) = -559 / 40 := by
  have hConvex : electronAffinity (-68 / 5 : ℝ) (-287 / 20) ≤ ionizationEnergy 0 (-68 / 5) := by
    simp only [electronAffinity, ionizationEnergy]; norm_num
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [threeSector_numberEnsembleEnergy (0 : ℝ) (-68 / 5) (-287 / 20) hConvex hx]
  simp only [pieceLinEnergy, ionizationEnergy, electronAffinity]
  norm_num

end Coelestis.Bonding.Test
