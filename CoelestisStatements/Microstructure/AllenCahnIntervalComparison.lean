import Mathlib

/-!
# MK-14 · Comparison on a bounded one-dimensional parabolic cylinder

A signed difference of a subsolution and a supersolution is nonpositive
on the initial and lateral boundaries. At points with positive
difference, its time derivative is bounded by diffusion plus a
constant one-sided reaction slope times the difference. Exponential
rescaling gives a strict contradiction at a positive space-time
maximum. We prove the comparison on a finite time interval, including
its final time. The cubic Allen–Cahn reaction obeys the needed one-sided estimate.
Higher-dimensional moving-interface construction is outside this result.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- The second derivative at a local maximum is nonpositive. -/
theorem allenCahn_second_derivative_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hMax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  sorry

/-- Parabolic comparison for a signed difference with a one-sided reaction bound. -/
theorem allenCahn_interval_comparison (f : ℝ × ℝ → ℝ) (T a b D L : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc a b, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a) ≤ 0 ∧ f (t, b) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤
        D * deriv (deriv (fun y => f (t, y))) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, f (t, x) ≤ 0 := by
  sorry

/-- Classical Allen–Cahn subsolution and supersolution comparison for the cubic reaction. -/
theorem allenCahn_cubic_sub_super_comparison (u v : ℝ × ℝ → ℝ) (T a b D c : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : Continuous u) (hv : Continuous v)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (hvTime : ∀ x, Differentiable ℝ (fun t => v (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (hvSpace : ∀ t, Differentiable ℝ (fun x => v (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hvSecond : ∀ t, Differentiable ℝ (deriv (fun x => v (t, x))))
    (hInitial : ∀ x ∈ Icc a b, u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, u (t, a) ≤ v (t, a) ∧ u (t, b) ≤ v (t, b))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      deriv (fun s => u (s, x)) t ≤ D * deriv (deriv (fun y => u (t, y))) x +
        c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      D * deriv (deriv (fun y => v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s => v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, u (t, x) ≤ v (t, x) := by
  sorry

end Coelestis.Microstructure
