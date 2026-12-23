import Coelestis.Microstructure.AllenCahnIntervalComparison
import Coelestis.Microstructure.AllenCahnSphericalBarrier

/-!
# MK-52 · Scope-closed Allen–Cahn interval and spherical barrier comparison

This module assembles two pieces. (1) Finite-interval comparison: a
continuous `f(t, x)`, differentiable in time and twice differentiable in
space, nonpositive initially on `[a, b]` and on both ends for `t ∈ [0, T]`,
and satisfying `∂ₜ f ≤ D ∂ₓ² f + L f` wherever `f > 0` in the interior, with
`T > 0`, `a < b` and `D ≥ 0`, is nonpositive on `[0, T] × [a, b]`.
(2) Local spherical barrier residuals: for the Allen–Cahn travelling wave
`allenCahnWave ε` with `ε > 0`, a dimension factor `m ≥ 0`, a tube of
half-width `δ ≥ 0` around radius `R > δ` containing `ρ`, and a speed at least
`m δ / (R (R - δ))`, the upper barrier residual is nonnegative and the lower
barrier residual is nonpositive at every `s`.

Proof sketch: the conjunction of `allenCahn_interval_comparison`,
`allenCahn_sphere_upper_residual` and `allenCahn_sphere_lower_residual`.

It does not assert a sharp-interface limit, convergence of zero level sets,
or general mean-curvature flow. Catalogue: MK-52 (proposition MK-52.1),
scope-closed child of MK-14.
-/
set_option autoImplicit false
namespace Coelestis.Microstructure
open Set

theorem allenCahn_barrier_scope_closed
    (f : ℝ × ℝ → ℝ) (T a b D L : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc a b, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a) ≤ 0 ∧ f (t, b) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤ D * deriv (deriv (fun y => f (t, y))) x + L * f (t, x))
    (ε s m R δ ρ speed : ℝ) (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ)
    (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, f (t, x) ≤ 0) ∧
      (0 ≤ deriv (allenCahnWave ε) s * (m / R + speed) - (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) + (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2) ∧
      (deriv (allenCahnWave ε) s * (m / R - speed) - (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) + (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 ≤ 0) := by
  exact ⟨allenCahn_interval_comparison f T a b D L hT hab hD hCont hTime hSpace hSecond hInitial hBoundary hPDE,
    allenCahn_sphere_upper_residual ε s m R δ ρ speed hε hm hδ hR hρ hspeed,
    allenCahn_sphere_lower_residual ε s m R δ ρ speed hε hm hδ hR hρ hspeed⟩
end Coelestis.Microstructure
