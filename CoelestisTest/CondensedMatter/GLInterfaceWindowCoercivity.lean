import Coelestis.CondensedMatter.GLInterfaceWindowCoercivity

/-! CD-20 · The constant derivative target is admissible for the window bound. -/

open Coelestis.CondensedMatter

example : 1 / 1024 ≤ ∫ _ in (0 : ℝ)..1, ((0 : ℝ) - 1 / 4) ^ 2 + 0 ^ 2 := by
  simpa using
    gl_unit_window_residual_lower 0 (fun _ => 0) (fun _ => 0) (fun _ => 1 / 4)
      (fun x => hasDerivAt_const x 0) continuous_const continuous_const (fun _ _ => le_rfl)

example : (∫ _ in (0 : ℝ)..1, ((0 : ℝ) - 1 / 4) ^ 2 + 0 ^ 2) = 1 / 16 := by
  norm_num [intervalIntegral.integral_const]

example : ∃ ε : ℝ, 0 < ε ∧ ∀ E ∈ glInterfaceEnergies (1 / 2), ε ≤ E :=
  gl_interface_uniform_positive (1 / 2) (by norm_num)
