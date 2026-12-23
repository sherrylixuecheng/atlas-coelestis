import Coelestis.ParticlePhysics.FroissartChebyshevProjection

/-! # PP-21 · Chebyshev mode one and the degree-two Legendre projection -/

set_option autoImplicit false
open Polynomial Polynomial.Chebyshev Set

namespace Coelestis.ParticlePhysics

/-- A nonzero one-mode expansion satisfies the geometric majorant and
gives the explicit (1) bound at (l=2) with (M=2), (q=1/2). -/
example : |froissartLegendreProjection (fun x => x) 2| ≤ 1 := by
  let c : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  have hCoeff (n : ℕ) : |c n| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    by_cases hn : n = 1
    · norm_num [c, hn]
    · simp only [c, if_neg hn, abs_zero]
      positivity
  have hSeries (x : ℝ) (_ : x ∈ Icc (-1 : ℝ) 1) :
      x = ∑' n : ℕ, c n * (T ℝ (n : ℤ)).eval x := by
    rw [tsum_eq_single 1]
    · simp [c, T_one]
    · intro n hn
      simp [c, hn]
  have h := froissart_projection_of_chebyshev_series (fun x => x) continuous_id c
    2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) hCoeff hSeries 2 (by norm_num)
  norm_num at h
  exact h

/-- The same mode has exactly zero projection at degree two. -/
example : froissartLegendreProjection (fun x => x) 2 = 0 := by
  have h := froissart_projection_of_polynomial_error (fun x => x) continuous_id 2
    X (by simp) 0 le_rfl (by intro x hx; simp)
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end Coelestis.ParticlePhysics
