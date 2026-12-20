import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz
import Mathlib
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
theorem fss_parent_reflection_kernel {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ) :
    (Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))).PosSemidef := by
  exact fss_reflection_kernel S J hJ u
end Coelestis.CriticalPhenomena
