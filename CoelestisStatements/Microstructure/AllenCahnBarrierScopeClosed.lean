import CoelestisStatements.Microstructure.AllenCahnIntervalComparison
import CoelestisStatements.Microstructure.AllenCahnSphericalBarrier

/-!
# MK-52 · Scope-closed one-dimensional and radial barrier comparison (part of MK-14)

This child records only finite-interval parabolic comparison and the local
spherical signed-distance barrier residual.  It assumes the stated classical
regularity, interval boundary data, positive radius tube, and prescribed
curvature speed.  It does not assert a sharp-interface limit, convergence of
zero level sets, or general mean-curvature flow.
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
      deriv (fun s => f (s, x)) t ≤
        D * deriv (deriv (fun y => f (t, y))) x + L * f (t, x))
    (ε s m R δ ρ speed : ℝ)
    (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ)
    (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, f (t, x) ≤ 0) ∧
      (0 ≤ deriv (allenCahnWave ε) s * (m / R + speed) -
        (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
        (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2) ∧
      (deriv (allenCahnWave ε) s * (m / R - speed) -
        (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
        (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 ≤ 0) := by
  sorry
end Coelestis.Microstructure
