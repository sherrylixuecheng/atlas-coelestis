import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.Trigonometric

/-!
# QA-03 · Finite dimension cannot be dropped from Wigner's theorem

Setting: a complex Hilbert space with a Hilbert basis indexed by `ℕ`. The unilateral shift
preserves all transition moduli, but it is not a phase times a surjective linear or conjugate-linear
isometry. Hence `wigner_theorem`, whose conclusion provides such a surjective isometry, is false
when `FiniteDimensional ℂ E` is removed.

Proof idea. If `S x` is a phase times `U x` on unit vectors and `U` is onto, then `S` is onto up to
phases; since `S` is linear, it is onto. The shift misses the zeroth basis vector.

Catalogue id QA-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.AdvancedQuantum

/-- **QA-03 · Obstruction.** A linear isometry that is not onto preserves transition moduli and
violates both alternatives of `wigner_theorem`. -/
theorem nonsurjective_isometry_not_wigner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : E →ₗᵢ[ℂ] E) (hNotSurj : ¬ Function.Surjective S) :
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪S x, S y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ∧
      ¬ ((∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, ‖x‖ = 1 →
            ∃ θ : ℝ, S x = Complex.exp (θ * Complex.I) • U x) ∨
          (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x, ‖x‖ = 1 →
            ∃ θ : ℝ, S x = Complex.exp (θ * Complex.I) • U x)) := by
  sorry

/-- **QA-03 · The shift.** On every Hilbert space with a Hilbert basis indexed by `ℕ` there is a
linear isometry that is not onto. -/
theorem exists_nonsurjective_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) :
    ∃ S : E →ₗᵢ[ℂ] E, ¬ Function.Surjective S := by
  sorry

/-- **QA-03 · Counterexample.** `wigner_theorem` fails on `ℓ²(ℕ)`: its hypothesis holds for some map
for which neither alternative holds. -/
theorem wigner_theorem_false_on_l2 :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2,
      (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ∧
        ¬ ((∃ U : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ x, ‖x‖ = 1 →
              ∃ θ : ℝ, T x = Complex.exp (θ * Complex.I) • U x) ∨
            (∃ U : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ x, ‖x‖ = 1 →
              ∃ θ : ℝ, T x = Complex.exp (θ * Complex.I) • U x)) := by
  sorry

end Coelestis.AdvancedQuantum
