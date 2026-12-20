import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
/-- Human reference: reflection positivity gives nonnegative diagonal kernel
weights in the FSS framework, https://doi.org/10.1007/BF01217745. -/
theorem fss_parent_diagonal_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (i : ι) :
    0 ≤ Real.exp (∑ k ∈ S, J k * (u k i * u k i)) :=
  fss_reflection_kernel_diag_nonneg S J hJ u i
end Coelestis.CriticalPhenomena
