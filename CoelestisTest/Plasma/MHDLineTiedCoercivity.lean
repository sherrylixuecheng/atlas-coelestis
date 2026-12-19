import Coelestis.Plasma.MHDLineTiedCoercivity

set_option autoImplicit false

open Coelestis.Plasma

example : (1 : ℝ) * (∫ _ in (0 : ℝ)..1, (0 : ℝ) ^ 2) ≤
    (1 : ℝ) ^ 2 * ∫ _ in (0 : ℝ)..1, (1 : ℝ) * (0 : ℝ) ^ 2 := by
  apply mhd_line_tied_coercivity 1 1 one_pos one_pos
    (fun _ => 0) (fun _ => 0) (fun _ => 1)
  · exact fun x => hasDerivAt_const x (0 : ℝ)
  · exact continuous_const
  · exact continuous_const
  · rfl
  · exact fun _ _ => le_rfl
