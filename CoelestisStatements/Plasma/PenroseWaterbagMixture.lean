import CoelestisStatements.Plasma.PenroseWaterbag
import Mathlib.Basic.Complex.BigOperators

/-!
# Penrose unstable root for finite positive symmetric waterbag mixtures (PL-13)

Superpose finitely many symmetric two-band velocity distributions with
nonnegative heights. The zero-speed susceptibility is the sum of their
Penrose threshold contributions. At an imaginary phase speed above all
outer band edges every contribution is nonpositive. The summed response
is continuous, so a wavenumber below the summed threshold has a strictly
positive imaginary root. This gives a sufficient condition for growing
modes, leaving general equilibria and a necessity statement open.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Plasma

/-- A positive symmetric waterbag mixture has an imaginary root below its threshold. -/
theorem penrose_waterbag_mixture_growing_mode {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B)
    (hThreshold : k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i)) :
    ∃ η : ℝ, 0 < η ∧ η < B ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2 := by
  sorry

end Coelestis.Plasma
