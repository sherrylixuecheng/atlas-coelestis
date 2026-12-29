import Coelestis.Plasma.GradShafranovSolovevSurfaces

/-! PL-11 · Concrete nonconstant equilibrium and closed positive-radius flux level. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

example : gradShafranovOperator 2 (deriv (fun r => solovevFlux 1 2 2 r 1) 2)
    (deriv (deriv (fun r => solovevFlux 1 2 2 r 1)) 2)
    (deriv (deriv (solovevFlux 1 2 2 2)) 1) = 48 := by
  rw [solovev_flux_operator 1 2 2 2 1 (by norm_num)]
  norm_num

-- Level eight lies below the axis threshold sixteen, and (2,1) is on that level.
example : IsCompact {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux 1 2 2 x.1 x.2 = 8} ∧
    (2, 1) ∈ {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux 1 2 2 x.1 x.2 = 8} := by
  refine ⟨solovev_flux_level_compact (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  change (0 : ℝ) < 2 ∧ solovevFlux 1 2 2 2 1 = 8
  norm_num [solovevFlux]

end Coelestis.Plasma
