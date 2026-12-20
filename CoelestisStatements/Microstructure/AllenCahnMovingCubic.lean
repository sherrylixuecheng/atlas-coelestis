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
  have hdSpace (t : ℝ) :
      deriv (fun x => u (t, x) - v (t, x)) =
        fun x => deriv (fun y => u (t, y)) x - deriv (fun y => v (t, y)) x :=
    funext fun x => deriv_fun_sub (huSpace t x) (hvSpace t x)
  have h := allenCahn_moving_interval_comparison (fun p => u p - v p) a b
    diffusion drift T c hT ha hb hab hD
    (hu.sub hv) (fun x => (huTime x).sub (hvTime x)) (fun t => (huSpace t).sub (hvSpace t))
    (fun t => by rw [hdSpace]; exact (huSecond t).sub (hvSecond t))
    (fun x hx => sub_nonpos.mpr (hInitial x hx))
    (fun t ht => ⟨sub_nonpos.mpr (hBoundary t ht).1, sub_nonpos.mpr (hBoundary t ht).2⟩) (by
      intro t ht x hx hPos
      change deriv (fun s => u (s, x) - v (s, x)) t ≤
        diffusion (t, x) * deriv (deriv (fun y => u (t, y) - v (t, y))) x +
        drift (t, x) * deriv (fun y => u (t, y) - v (t, y)) x + c * (u (t, x) - v (t, x))
      rw [deriv_fun_sub (huTime x t) (hvTime x t), hdSpace,
        deriv_fun_sub (huSecond t x) (hvSecond t x)]
      simp only [mul_sub]
      have hSq : 0 ≤ u (t, x) ^ 2 + u (t, x) * v (t, x) + v (t, x) ^ 2 := by
        nlinarith [sq_nonneg (u (t, x) + v (t, x)), sq_nonneg (u (t, x)),
          sq_nonneg (v (t, x))]
      have hCube : 0 ≤ u (t, x) ^ 3 - v (t, x) ^ 3 := by
        have hFactor : u (t, x) ^ 3 - v (t, x) ^ 3 =
            (u (t, x) - v (t, x)) * (u (t, x) ^ 2 + u (t, x) * v (t, x) + v (t, x) ^ 2) := by ring
        rw [hFactor]
        exact mul_nonneg hPos.le hSq
      linarith [hSub t ht x hx, hSuper t ht x hx, mul_nonneg hc hCube])
  exact fun t ht x hx => sub_nonpos.mp (h t ht x hx)

end Coelestis.Microstructure
