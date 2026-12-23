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

/-- PL-56: a moving pinned displacement `u x = x` under variable tension `T x = 1 + x ≥ 1`
on `[0, 1]`. The mass norm is `∫₀¹ x² = 1/3`, so the bound reads `1/3 ≤ ∫₀¹ (1 + x) = 3/2`. -/
example : (1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ 2) ≤
    (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, (1 + x) * (1 : ℝ) ^ 2 ∧
    (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
  refine ⟨mhd_line_tied_coercivity 1 1 one_pos one_pos (fun x => x) (fun _ => 1)
    (fun x => 1 + x) (fun x => hasDerivAt_id' x) continuous_const (by fun_prop) rfl
    (fun x hx => by linarith [hx.1]), ?_⟩
  norm_num [integral_pow]
