import Coelestis.VibrationRotation.FermiResonance

/-! VR-15 checks the resonant case with a negative, nonzero off-diagonal coupling. -/

namespace Coelestis.VibrationRotation

open Matrix

example : fermiHamiltonian 0 0 (-2) = !![0, -2; -2, 0] := rfl

private theorem resonantGap : fermiGap 0 0 (-2) = 4 := by
  unfold fermiGap
  convert Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num) using 1; norm_num

example : ∃ u v : Fin 2 → ℝ,
    fermiHamiltonian 0 0 (-2) *ᵥ u = (2 : ℝ) • u ∧
    fermiHamiltonian 0 0 (-2) *ᵥ v = (-2 : ℝ) • v ∧
    fermiStrength 1 0 u = 1/2 ∧ fermiStrength 1 0 v = 1/2 := by
  obtain ⟨u, v, hu, hv, _, _, _, hsu, hsv, _, _, _⟩ :=
    fermi_mixing_strengths 0 0 (-2) 1 0 (by norm_num) (by norm_num) rfl
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · norm_num [fermiUpper, resonantGap] at hu
    exact hu
  · norm_num [fermiLower, resonantGap] at hv ⊢
    exact hv
  · norm_num [fermiUpper, resonantGap, fermiStrength] at hsu ⊢
    exact hsu
  · norm_num [fermiUpper, resonantGap, fermiStrength] at hsv ⊢
    exact hsv

end Coelestis.VibrationRotation
