import Coelestis.AdvancedQuantum.LandauTorusWeakCoefficient

/-!
# Tests for coefficient-wise weak eigenfunctions on the flux-`N` torus (QA-19)

1. **The hypotheses can hold together**: with `m = e = B = Lx = 1`, `Ly = 2πħN` the flux
   condition holds, and the zero function is `C¹`, satisfies both boundary conditions and the
   coefficient-wise weak Weber equation; the known answers below show nonzero weak states exist.
2. **Known answers**: with two flux quanta the weak level `3` has exactly two states, and with
   one flux quantum the weak lowest level has one.
-/

open Complex Constants MeasureTheory
open scoped Real ContDiff

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- Witness: the zero function satisfies all hypotheses together. -/
example (N n : ℕ) :
    (1 : ℝ) * 1 * (1 * (2 * π * (ℏ : ℝ) * N)) = 2 * π * (ℏ : ℝ) * N ∧
      ContDiff ℝ 1 (Function.uncurry (0 : ℝ → ℝ → ℂ)) ∧
      magneticTranslation 0 1 1 1 0 (0 : ℝ → ℝ → ℂ) = 0 ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ) * N) (0 : ℝ → ℝ → ℂ) = 0 ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ) * N),
              cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ) * N) * t : ℝ) : ℂ))) *
                (0 : ℝ → ℝ → ℂ) x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / (2 * π * (ℏ : ℝ) * N) : ℝ) : ℂ) -
                ((1 * 1 * x : ℝ) : ℂ)) ^ 2 - 2 * ((1 : ℝ) : ℂ) * (landauLevel 1 1 1 n : ℂ)) /
                ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ) * N),
                cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ) * N) * t : ℝ) : ℂ))) *
                  (0 : ℝ → ℝ → ℂ) x t) := by
  refine ⟨by ring, contDiff_const, ?_, ?_, fun k φ _ _ => by simp⟩
  · funext x y; simp [magneticTranslation]
  · funext x y; simp [magneticTranslation]

/-- Known answer: two flux quanta give exactly two weak states in the third Landau level. -/
example : Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ |
    ContDiff ℝ 1 (Function.uncurry ψ) ∧
      magneticTranslation 0 1 1 1 0 ψ = ψ ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ) * 2) ψ = ψ ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ) * 2),
              cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ) * 2) * t : ℝ) : ℂ))) * ψ x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / (2 * π * (ℏ : ℝ) * 2) : ℝ) : ℂ) -
                ((1 * 1 * x : ℝ) : ℂ)) ^ 2 - 2 * ((1 : ℝ) : ℂ) * (landauLevel 1 1 1 3 : ℂ)) /
                ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ) * 2),
                cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ) * 2) * t : ℝ) : ℂ))) * ψ x t)}) =
    2 := by
  have := ℏ_pos
  exact landau_torus_weak_coeff_finrank one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring) 3

/-- Known answer: one flux quantum gives a single weak lowest-level state. -/
example : Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ |
    ContDiff ℝ 1 (Function.uncurry ψ) ∧
      magneticTranslation 0 1 1 1 0 ψ = ψ ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) ψ = ψ ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ)),
              cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ)) * t : ℝ) : ℂ))) * ψ x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / (2 * π * (ℏ : ℝ)) : ℝ) : ℂ) -
                ((1 * 1 * x : ℝ) : ℂ)) ^ 2 - 2 * ((1 : ℝ) : ℂ) * (landauLevel 1 1 1 0 : ℂ)) /
                ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..(2 * π * (ℏ : ℝ)),
                cexp (-(I * ((2 * π * k / (2 * π * (ℏ : ℝ)) * t : ℝ) : ℂ))) * ψ x t)}) = 1 := by
  have := ℏ_pos
  exact landau_torus_weak_coeff_finrank (N := 1) one_pos one_pos one_pos one_pos
    (by positivity) (by push_cast; ring) 0

end Coelestis.AdvancedQuantum.Test
