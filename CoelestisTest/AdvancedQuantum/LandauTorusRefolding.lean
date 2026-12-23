import Coelestis.AdvancedQuantum.LandauTorusRefolding

/-! QA-19 · Tests for `LandauTorusRefolding`: known answers for the inverse
unfolding at negative Fourier labels (flux 1 and flux 2), and a witness for
`landau_matched_profile_refold_norm` at flux `N = 2` and cell length `L = 1`. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open Coelestis.AdvancedQuantum

/-- At unit flux the negative Fourier label samples the next cell. -/
example (u : Fin 1 → ℝ → ℂ) :
    ((landauMatchedProfileEquiv 1 (by decide) 2).symm u).val (-1) 0 = u 0 2 := by
  change u _ (0 - ((-1 : ℤ) / 1) • (2 : ℝ)) = u 0 2
  norm_num

/-- At flux 2 the label `-1` has residue 1 and cell `-1`, so it samples `u 1` at `x + L`. -/
example (u : Fin 2 → ℝ → ℂ) :
    ((landauMatchedProfileEquiv 2 (by decide) 3).symm u).val (-1) 0 = u 1 3 := by
  change u _ (0 - ((-1 : ℤ) / 2) • (3 : ℝ)) = u 1 3
  have hcell : (0 : ℝ) - ((-1 : ℤ) / 2) • (3 : ℝ) = 3 := by norm_num
  rw [hcell]
  congr 1

/-- Witness: the positivity hypotheses hold at `N = 2`, `L = 1`, for every profile pair. -/
example (u : Fin 2 → ℝ → ℂ) :
    (∑ i : Fin 2, ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 1,
      ‖((landauMatchedProfileEquiv 2 (by decide) 1).symm u).val ((i.val : ℤ) - n * ((2 : ℕ) : ℤ)) x‖ₑ ^ 2) =
    ∑ i : Fin 2, ∫⁻ x, ‖u i x‖ₑ ^ 2 :=
  landau_matched_profile_refold_norm 2 (by decide) 1 one_pos u
