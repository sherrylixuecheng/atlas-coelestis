import Mathlib
set_option autoImplicit false
namespace Coelestis.Elasticity

noncomputable def affineEllipsoidStress (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  lam * (∑ k, ((M k k + M k k) / 2)) * if i = j then 1 else 0 +
    2 * μ * ((M i j + M j i) / 2)

def affineEllipsoidBulkEquilibriumStatement : Prop := ∀ (lam μ : ℝ)
  (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
  ∑ q, deriv (fun t : ℝ =>
    (lam * (∑ k, ((M k k + M k k) / 2)) * if i = q then (1 : ℝ) else 0 +
      2 * μ * ((M i q + M q i) / 2))) 0 = 0

end Coelestis.Elasticity
