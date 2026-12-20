import CoelestisStatements.ParticlePhysics.ChiralConstantSymbolLimit
import Mathlib
set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology BigOperators
namespace Coelestis.ParticlePhysics
theorem chiral_heat_parent_assembly {ι : Type*} [Fintype ι]
    (s eigenvalue : ι → ℝ) (h₀ : ∑ i, s i = 0) (h₁ : ∑ i, s i * eigenvalue i = 0) :
    Tendsto (fun t : ℝ => (∑ i, s i * Real.exp (t * eigenvalue i)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, s i * (eigenvalue i ^ 2 / 2))) := by
  exact chiral_diagonal_heat_limit s eigenvalue h₀ h₁
end Coelestis.ParticlePhysics
