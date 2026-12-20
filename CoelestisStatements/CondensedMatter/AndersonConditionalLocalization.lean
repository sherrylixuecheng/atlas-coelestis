import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open Coelestis.CondensedMatter
namespace Coelestis.CondensedMatter
theorem anderson_conditional_localization_package
    (V u : ℕ → ℝ) (E r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (hA : IsUnit A.det)
    (hB : ∀ t : ℝ, IsUnit (A + Matrix.single k k (t : ℂ)).det)
    (hw : ((A⁻¹ k k)⁻¹).im < 0)
    (ρ : ℝ → ℝ) (M : ℝ) (hρ : Measurable ρ)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hρM : ∀ t, ρ t ≤ M)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∀ n, |u n| ≤ |u 0| * r ^ n) ∧
      (let G := fun t : ℝ => ((A + Matrix.single k k (t : ℂ))⁻¹ k k).im
       (∫ t in s, ρ t * G t) ≤ M * Real.pi) := by sorry
end Coelestis.CondensedMatter
