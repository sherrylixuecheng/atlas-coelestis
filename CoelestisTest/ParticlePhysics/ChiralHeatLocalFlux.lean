import Coelestis.ParticlePhysics.ChiralHeatLocalFlux

/-! Concrete boundary flux and complete-volume cancellation for PP-10. -/

open NormedSpace
open scoped Matrix.Norms.Operator BigOperators
namespace Coelestis.ParticlePhysics

example :
    (∑ i ∈ ({0} : Finset (Fin 2)),
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] -
       (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i i) = 1 := by
  norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

example (Γ D : Matrix (Fin 2) (Fin 2) ℂ) (h : Γ * D = -(D * Γ)) (t : ℝ) :
    2 * (∑ i : Fin 2, (Γ * D ^ 2 * exp ((-t) • D ^ 2)) i i) = 0 := by
  simpa using chiral_heat_region_flux Γ D h t Finset.univ

end Coelestis.ParticlePhysics
