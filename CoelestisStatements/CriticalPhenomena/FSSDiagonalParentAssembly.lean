import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz
import Mathlib
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
theorem fss_parent_diagonal_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (i : ι) :
    0 ≤ Real.exp (∑ k ∈ S, J k * (u k i * u k i)) := by
  exact fss_reflection_kernel_diag_nonneg S J hJ u i
end Coelestis.CriticalPhenomena
