import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz
set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
/-- Human reference: reflection positivity and the associated quadratic
inequality follow the Fröhlich--Israel--Lieb--Simon framework,
https://doi.org/10.1007/BF01217745. -/
theorem fss_parent_reflection_cauchy {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (a b : ι → ℝ) :
    let K : Matrix ι ι ℝ := Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))
    (a ⬝ᵥ (K *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (K *ᵥ a)) * (b ⬝ᵥ (K *ᵥ b)) :=
  fss_reflection_cauchy_schwarz S J hJ u a b
end Coelestis.CriticalPhenomena
