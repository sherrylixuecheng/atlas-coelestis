import CoelestisStatements.Microstructure.AllenCahnIntervalComparison

/-!
# MK-14 · Parabolic comparison on a moving radial interval

On a continuous moving interval, prescribe nonpositive signed difference on
the initial slice and both moving boundaries. At a positive interior maximum,
the radial drift vanishes, diffusion is nonpositive and a backward time
direction is available even on the final slice. Exponential rescaling
then proves comparison. The diffusion and interior drift coefficients may
vary in time and radius, as in the radial Allen–Cahn equation on an annulus.
The statement assumes smooth subsolution and supersolution difference data.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- A one-sided parabolic inequality implies comparison on a moving interval. -/
theorem allenCahn_moving_interval_comparison (f : ℝ × ℝ → ℝ) (a b : ℝ → ℝ)
    (diffusion drift : ℝ × ℝ → ℝ) (T L : ℝ)
    (hT : 0 < T) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ t ∈ Icc (0 : ℝ) T, a t < b t) (hDiffusion : ∀ p, 0 ≤ diffusion p)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc (a 0) (b 0), f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a t) ≤ 0 ∧ f (t, b t) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (a t) (b t), 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤
        diffusion (t, x) * deriv (deriv (fun y => f (t, y))) x +
        drift (t, x) * deriv (fun y => f (t, y)) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (a t) (b t), f (t, x) ≤ 0 := by
  sorry

end Coelestis.Microstructure
