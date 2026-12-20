import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
/-- Human reference: finite-volume reflection-positive kernels in the
FSS framework, https://doi.org/10.1007/BF01217745. -/
theorem fss_parent_reflection_kernel {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ) :
    (Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))).PosSemidef :=
  fss_reflection_kernel S J hJ u
end Coelestis.CriticalPhenomena
