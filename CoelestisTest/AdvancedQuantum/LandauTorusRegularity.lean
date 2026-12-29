import Coelestis.AdvancedQuantum.LandauTorusRegularity

/-!
# Tests for `C²` regularity on the flux-`N` torus (QA-19)

1. **The hypotheses can hold together**: with `m = e = B = Lx = 1`, `Ly = 2πħN` the flux condition
   holds, and the zero wave function is `C²`, solves `H ψ = ħ ω_c (n + 1/2) ψ` and both boundary
   conditions; the known answer below (two states) shows nonzero `C²` solutions exist as well.
2. **Known answers**: in the Landau gauge `T_(0,Ly)` is the plain translation `y ↦ y − Ly`;
   with two flux quanta the `C²` level `3` has exactly two states, and with one flux quantum the
   `C²` lowest level has one.
-/

open Complex Constants
open scoped Real ContDiff

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- Witness: the flux condition with `m = e = B = Lx = 1`, `Ly = 2πħN`, and the zero function
satisfies the `C²`, eigenvalue and boundary hypotheses together. -/
example (N n : ℕ) :
    (1 : ℝ) * 1 * (1 * (2 * π * (ℏ : ℝ) * N)) = 2 * π * (ℏ : ℝ) * N ∧
      ContDiff ℝ 2 (Function.uncurry (0 : ℝ → ℝ → ℂ)) ∧
      magneticHamiltonian 0 1 1 1 (0 : ℝ → ℝ → ℂ) = (landauLevel 1 1 1 n : ℂ) • 0 ∧
      magneticTranslation 0 1 1 1 0 (0 : ℝ → ℝ → ℂ) = 0 ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ) * N) (0 : ℝ → ℝ → ℂ) = 0 := by
  refine ⟨by ring, contDiff_const, ?_, ?_, ?_⟩
  · have h0 := magneticHamiltonian_smul (α := 0) (e := 1) (B := 1) 1 0 0
    simp only [zero_smul] at h0
    rw [h0, smul_zero]
  · funext x y; simp [magneticTranslation]
  · funext x y; simp [magneticTranslation]

/-- Known answer: in the Landau gauge `T_(0,Ly)` is the plain translation in `y`. -/
example (e B Ly : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    magneticTranslation 0 e B 0 Ly ψ x y = ψ x (y - Ly) := by
  simp [magneticTranslation, magneticPhase]

/-- Known answer: two flux quanta give exactly two `C²` states in the third Landau level. -/
example : Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ |
    ContDiff ℝ 2 (Function.uncurry ψ) ∧
      magneticHamiltonian 0 1 1 1 ψ = (landauLevel 1 1 1 3 : ℂ) • ψ ∧
      magneticTranslation 0 1 1 1 0 ψ = ψ ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ) * 2) ψ = ψ}) = 2 := by
  have := ℏ_pos
  exact landau_torus_contDiff_two_finrank one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring) 3

/-- Known answer: one flux quantum gives a single `C²` lowest-level state. -/
example : Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ |
    ContDiff ℝ 2 (Function.uncurry ψ) ∧
      magneticHamiltonian 0 1 1 1 ψ = (landauLevel 1 1 1 0 : ℂ) • ψ ∧
      magneticTranslation 0 1 1 1 0 ψ = ψ ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) ψ = ψ}) = 1 := by
  have := ℏ_pos
  exact landau_torus_contDiff_two_finrank (N := 1) one_pos one_pos one_pos one_pos
    (by positivity) (by push_cast; ring) 0

end Coelestis.AdvancedQuantum.Test
