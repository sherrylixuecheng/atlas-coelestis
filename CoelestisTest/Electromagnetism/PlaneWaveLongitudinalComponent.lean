import Coelestis.Electromagnetism.PlaneWaveLongitudinalComponent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

example : ∀ z z' : ℝ, (∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z)) =
    ∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z') := by
  exact plane_wave_longitudinal_constant (fun _ : Fin 1 => 1) (fun _ _ => 2)
    (by intro i; fun_prop) (by simp)

example : (∑ _ : Fin 1, (1 : ℝ) * 2) = 2 := by norm_num

/-! ### A non-constant two-component witness

`k = (1, 1)`, `E₀(z) = 2 + sin z`, `E₁(z) = −sin z`. Both components vary, the Gauss condition
`cos z − cos z = 0` holds non-trivially, and the theorem gives `k · E ≡ 2`. -/

private def kW : Fin 2 → ℝ := ![1, 1]

private noncomputable def EW : Fin 2 → ℝ → ℝ := ![fun x => 2 + Real.sin x, fun x => -Real.sin x]

private lemma EW_gauss (z : ℝ) :
    (∑ i, deriv (fun t : ℝ => EW i (z + kW i * t)) 0) = 0 := by
  have h0 : HasDerivAt (fun t : ℝ => EW 0 (z + kW 0 * t)) (Real.cos z) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add z).sin).const_add 2
    convert this using 1
    · funext t; simp [EW, kW]
    · simp
  have h1 : HasDerivAt (fun t : ℝ => EW 1 (z + kW 1 * t)) (-Real.cos z) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add z).sin).neg
    convert this using 1
    · funext t; simp [EW, kW]
    · simp
  rw [Fin.sum_univ_two, h0.deriv, h1.deriv]
  ring

example : ∀ z z' : ℝ, (∑ i, kW i * EW i z) = ∑ i, kW i * EW i z' :=
  plane_wave_longitudinal_constant kW EW
    (by intro i; fin_cases i <;> simp [EW] <;> fun_prop) EW_gauss

/-- Known answer: the longitudinal component is `2` at every `z`. -/
example (z : ℝ) : (∑ i, kW i * EW i z) = 2 := by
  simp [kW, EW, Fin.sum_univ_two]

end Coelestis.Electromagnetism
