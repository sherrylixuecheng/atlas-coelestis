import CoelestisStatements.DFT.ThomasFermi

/-!
# Checks for atomic Thomas–Fermi scaling

The empty atom is admissible with zero energy. A dilation by two
multiplies the density at the origin by 64 and the admissible mass by 8.
-/

namespace CoelestisTest.DFT

open Coelestis.DFT MeasureTheory

example : tfAdmissible 0 (fun _ => 0) := by
  have hRepulsion : tfRepulsionIntegrand (fun _ => 0) = fun _ => 0 := by
    funext xy
    simp [tfRepulsionIntegrand]
  simp [tfAdmissible, hRepulsion, Real.zero_rpow (show (5 / 3 : ℝ) ≠ 0 by norm_num)]

example (Z : ℝ) : tfAtomicEnergy Z (fun _ => 0) = 0 := by
  simp [tfAtomicEnergy, tfRepulsionIntegrand, Real.zero_rpow
    (show (5 / 3 : ℝ) ≠ 0 by norm_num)]

example (ρ : TFSpace → ℝ) :
    tfScaleDensity 2 ρ 0 = 64 * ρ 0 := by
  norm_num [tfScaleDensity]

example {N : ℝ} {ρ : TFSpace → ℝ} (hρ : tfAdmissible N ρ) :
    tfAdmissible (8 * N) (tfScaleDensity 2 ρ) := by
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    tfAdmissible_scale (show (0 : ℝ) < 2 by norm_num) hρ

end CoelestisTest.DFT
