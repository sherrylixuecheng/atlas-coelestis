import Coelestis.SoftMatter.MaierSaupeContinuumCoexistence

/-!
# PS-14 · Explicit continuum coexistence jump

Package the continuum Maier–Saupe coexistence theorem as a direct statement
about the molecular field and the free-energy jump. The angular partition
function and its analytic estimates are supplied by the preceding module.
-/

set_option autoImplicit false
open Set

namespace Coelestis.SoftMatter

/-- The continuum prolate branch has a nonzero coexistence field and a global
nonnegative free-energy difference at the coexistence coupling. -/
theorem maierSaupe_continuum_jump_exists :
    ∃ (b y : ℝ), 1 / 10 < b ∧ 0 < y ∧
      b * (0 : ℝ) ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (0 * ((3 * u ^ 2 - 1) / 2)) / 2) = 0 ∧
      b * y ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (y * ((3 * u ^ 2 - 1) / 2)) / 2) = 0 ∧
      (∀ x, 0 ≤ x →
        0 ≤ b * x ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (x * ((3 * u ^ 2 - 1) / 2)) / 2)) := by
  obtain ⟨b, y, hb, hy, h0, hy0, hnonneg, _, _⟩ :=
    maierSaupe_continuum_prolate_coexistence
  refine ⟨b, y, hb, hy, ?_, ?_, ?_⟩
  · change b * (0 : ℝ) ^ 2 - Real.log (maierSaupeAngularZ 0) = 0
    exact h0
  · change b * y ^ 2 - Real.log (maierSaupeAngularZ y) = 0
    exact hy0
  · change ∀ x, 0 ≤ x → 0 ≤ b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    exact hnonneg

end Coelestis.SoftMatter
