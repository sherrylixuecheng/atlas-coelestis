import Coelestis.Microstructure.AllenCahnMovingCubic

/-!
# MK-14 · Fixed interval specialization of moving-interval comparison

The moving-boundary comparison specializes to a fixed bounded interval by taking
constant endpoints. This packages the result in the form used by the standard
one-dimensional Allen–Cahn initial-boundary problem.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure
open Set

theorem allenCahn_fixed_interval_cubic_comparison
    (u v diffusion drift : ℝ × ℝ → ℝ) (a b T c : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : ∀ p, 0 ≤ diffusion p) (hc : 0 ≤ c)
    (hu : Continuous u) (hv : Continuous v)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (hvTime : ∀ x, Differentiable ℝ (fun t => v (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (hvSpace : ∀ t, Differentiable ℝ (fun x => v (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hvSecond : ∀ t, Differentiable ℝ (deriv (fun x => v (t, x))))
    (hInitial : ∀ x ∈ Icc a b, u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T,
      u (t, a) ≤ v (t, a) ∧ u (t, b) ≤ v (t, b))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      deriv (fun s => u (s, x)) t ≤ diffusion (t, x) * deriv (deriv (fun y => u (t, y))) x +
        drift (t, x) * deriv (fun y => u (t, y)) x + c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      diffusion (t, x) * deriv (deriv (fun y => v (t, y))) x +
        drift (t, x) * deriv (fun y => v (t, y)) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s => v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, u (t, x) ≤ v (t, x) := by
  simpa only [show (fun _ : ℝ => a) = fun _ => a from rfl,
    show (fun _ : ℝ => b) = fun _ => b from rfl]
    using allenCahn_moving_cubic_comparison u v diffusion drift
      (fun _ => a) (fun _ => b) T c hT (continuous_const) (continuous_const)
      (fun _ _ => hab) hD hc hu hv huTime hvTime huSpace hvSpace huSecond hvSecond
      hInitial hBoundary hSub hSuper

end Coelestis.Microstructure
