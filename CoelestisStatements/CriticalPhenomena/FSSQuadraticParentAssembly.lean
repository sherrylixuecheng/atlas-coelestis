import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz
import Mathlib
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
theorem fss_parent_quadratic_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (a : ι → ℝ) :
    0 ≤ a ⬝ᵥ ((Matrix.of fun i j =>
      Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ a) := by
  exact fss_reflection_quadratic_nonneg S J hJ u a
end Coelestis.CriticalPhenomena
