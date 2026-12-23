import CoelestisStatements.Microstructure.AllenCahnMovingCubic
import CoelestisStatements.Microstructure.AllenCahnSphericalBarrier

/-!
# MK-14 · Radial Allen–Cahn interface confinement

On a moving tube around a sphere with R' = -m/R, compare a classical
solution against the two translated standing waves. The radius error is
at most the initial margin plus the accumulated speed allowance, provided
ordering holds initially and at the two lateral boundaries. This is a
local result before extinction, not global convergence for general fronts.
-/

set_option autoImplicit false
open Set
namespace Coelestis.Microstructure

noncomputable def acRadialWave (ε : ℝ) (r : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  allenCahnWave ε (p.2 - r p.1)

theorem ac_wave_regular (ε : ℝ) :
    Differentiable ℝ (allenCahnWave ε) ∧ Differentiable ℝ (deriv (allenCahnWave ε)) := by
  sorry

theorem ac_wave_shift_deriv (ε a : ℝ) :
    deriv (fun x => allenCahnWave ε (x - a)) = fun x => deriv (allenCahnWave ε) (x - a) := by
  sorry

theorem ac_radial_residual {ε : ℝ} (hε : 0 < ε) (r : ℝ → ℝ) (t x v m : ℝ)
    (hr : HasDerivAt r v t) :
    deriv (fun s => acRadialWave ε r (s,x)) t -
      (deriv (deriv (fun y => acRadialWave ε r (t,y))) x +
        m / x * deriv (fun y => acRadialWave ε r (t,y)) x +
        1 / ε ^ 2 * (acRadialWave ε r (t,x) - acRadialWave ε r (t,x) ^ 3)) =
      deriv (allenCahnWave ε) (x - r t) * (-v - m / x) := by
  sorry

theorem ac_radial_zero_trapping (u : ℝ × ℝ → ℝ) (R η : ℝ → ℝ)
    (T ε m δ : ℝ) (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 < δ)
    (hr : Differentiable ℝ R) (he : Differentiable ℝ η)
    (hR : ∀ t ∈ Icc 0 T, δ < R t)
    (hflow : ∀ t ∈ Ioc 0 T, HasDerivAt R (-(m / R t)) t)
    (hspeed : ∀ t ∈ Ioc 0 T, m * δ / (R t * (R t - δ)) ≤ deriv η t)
    (hu : Continuous u)
    (hut : ∀ x, Differentiable ℝ (fun t => u (t,x)))
    (hux : ∀ t, Differentiable ℝ (fun x => u (t,x)))
    (huxx : ∀ t, Differentiable ℝ (deriv (fun x => u (t,x))))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (R t - δ) (R t + δ),
      deriv (fun s => u (s,x)) t = deriv (deriv (fun y => u (t,y))) x +
        m / x * deriv (fun y => u (t,y)) x + 1 / ε ^ 2 * (u (t,x) - u (t,x) ^ 3))
    (hbd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (R t - δ) (R t + δ),
      t = 0 ∨ x = R t - δ ∨ x = R t + δ →
      acRadialWave ε (R + η) (t,x) ≤ u (t,x) ∧ u (t,x) ≤ acRadialWave ε (R - η) (t,x)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (R t - δ) (R t + δ), u (t,x) = 0 → |x - R t| ≤ η t := by
  sorry

end Coelestis.Microstructure
