import CoelestisStatements.Microstructure.AllenCahnMovingInterval

/-!
# MK-14 · Cubic Allen–Cahn comparison on a moving interval

The cubic reaction has a global one-sided Lipschitz bound because
the cube is monotone. Applying the moving-interval maximum principle
to the difference proves comparison directly from smooth upper and
lower PDE inequalities with nonnegative diffusion and arbitrary drift.
This includes radial Allen–Cahn on a moving annulus, with drift
(n−1)/r. A sharp-interface limit additionally needs trapping barriers
ordered on the time-zero and lateral boundaries.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set

/-- Classical sub- and supersolutions stay ordered on the moving interval. -/
theorem allenCahn_moving_cubic_comparison (u v diffusion drift : ℝ × ℝ → ℝ)
    (a b : ℝ → ℝ) (T c : ℝ)
    (hT : 0 < T) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ t ∈ Icc (0 : ℝ) T, a t < b t)
    (hD : ∀ p, 0 ≤ diffusion p) (hc : 0 ≤ c)
    (hu : Continuous u) (hv : Continuous v)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (hvTime : ∀ x, Differentiable ℝ (fun t => v (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (hvSpace : ∀ t, Differentiable ℝ (fun x => v (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hvSecond : ∀ t, Differentiable ℝ (deriv (fun x => v (t, x))))
    (hInitial : ∀ x ∈ Icc (a 0) (b 0), u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, u (t, a t) ≤ v (t, a t) ∧ u (t, b t) ≤ v (t, b t))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (a t) (b t),
      deriv (fun s => u (s, x)) t ≤ diffusion (t, x) * deriv (deriv (fun y => u (t, y))) x +
        drift (t, x) * deriv (fun y => u (t, y)) x +
        c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (a t) (b t),
      diffusion (t, x) * deriv (deriv (fun y => v (t, y))) x +
        drift (t, x) * deriv (fun y => v (t, y)) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s => v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (a t) (b t), u (t, x) ≤ v (t, x) := by
  sorry

end Coelestis.Microstructure
