import Coelestis.ParticlePhysics.ChiralConstantSymbolLimit
set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology BigOperators
namespace Coelestis.ParticlePhysics
/-- Human reference: the heat-kernel coefficient expansion underlying this
finite diagonal limit is standard Seeley--DeWitt asymptotics; see Gilkey,
https://doi.org/10.1007/978-3-642-31011-3. -/
theorem chiral_heat_parent_assembly {ι : Type*} [Fintype ι]
    (s eigenvalue : ι → ℝ) (h₀ : ∑ i, s i = 0) (h₁ : ∑ i, s i * eigenvalue i = 0) :
    Tendsto (fun t : ℝ => (∑ i, s i * Real.exp (t * eigenvalue i)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, s i * (eigenvalue i ^ 2 / 2))) :=
  chiral_diagonal_heat_limit s eigenvalue h₀ h₁
end Coelestis.ParticlePhysics
