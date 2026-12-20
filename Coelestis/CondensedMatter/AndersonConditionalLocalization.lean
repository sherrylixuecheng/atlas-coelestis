import Coelestis.CondensedMatter.AndersonForbiddenRegionDecay
import Coelestis.CondensedMatter.AndersonSpectralWindowBound

/-!
# CD-07 · Conditional localization package

The rigorous one-dimensional human route separates a deterministic forbidden
region estimate from probabilistic spectral averaging.  This parent-facing
theorem keeps both hypotheses explicit and returns the two reusable bounds in
one interface.  It does not identify the random spectrum or prove the full
Anderson theorem.
-/

set_option autoImplicit false
open MeasureTheory Set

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
       (∫ t in s, ρ t * G t) ≤ M * Real.pi) := by
  refine ⟨anderson_forbidden_region_exp_decay V u E r hr hr₁ hrec hgap hzero,
    ?_⟩
  exact anderson_single_site_spectral_window_bound A k hA hB hw ρ M hρ hρ₀ hρM s hs

end Coelestis.CondensedMatter
