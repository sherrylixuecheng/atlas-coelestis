import Mathlib

/-!
# CP-20 · Third cumulants and concavity of finite Gibbs response

For a finite nonempty configuration space with log weights u+t y,
the first derivative of the x-mean is its covariance with y.
The second derivative is the third cumulant of x,y,y. Its sign
on the nonnegative field ray gives the corresponding concavity.
The sign for ferromagnetic Ising weights is a separate inequality.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def ghsMean {Ω : Type*} [Fintype Ω] (u y : Ω → ℝ) (t : ℝ) (x : Ω → ℝ) : ℝ :=
  (∑ s, x s * Real.exp (u s + t * y s)) / (∑ s, Real.exp (u s + t * y s))

noncomputable def ghsThird {Ω : Type*} [Fintype Ω] (u y : Ω → ℝ) (t : ℝ)
    (x a b : Ω → ℝ) : ℝ :=
  ghsMean u y t (fun s => x s * a s * b s) -
    ghsMean u y t x * ghsMean u y t (fun s => a s * b s) -
    ghsMean u y t a * ghsMean u y t (fun s => x s * b s) -
    ghsMean u y t b * ghsMean u y t (fun s => x s * a s) +
    2 * ghsMean u y t x * ghsMean u y t a * ghsMean u y t b

theorem ghs_mean_hasDerivAt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (u y x : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun v => ghsMean u y v x)
      (ghsMean u y t (fun s => x s * y s) - ghsMean u y t x * ghsMean u y t y) t := by
  let A (p : Ω → ℝ) (v : ℝ) := ∑ s, p s * Real.exp (u s + v * y s)
  let Z (v : ℝ) := ∑ s, Real.exp (u s + v * y s)
  have hZ : 0 < Z t := Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty
  have hA (p : Ω → ℝ) : HasDerivAt (A p) (A (fun s => p s * y s) t) t := by
    apply HasDerivAt.fun_sum
    intro s _
    have ht := ((hasDerivAt_id t).mul_const (y s)).const_add (u s)
    apply (ht.exp.const_mul (p s)).congr_deriv
    dsimp
    ring
  have hZd : HasDerivAt Z (A y t) t := by
    simpa [A, Z] using hA (fun _ => 1)
  apply ((hA x).div hZd hZ.ne').congr_deriv
  change (A (fun s => x s * y s) t * Z t - A x t * A y t) / Z t ^ 2 =
    A (fun s => x s * y s) t / Z t - A x t / Z t * (A y t / Z t)
  field_simp [hZ.ne'] <;> ring

theorem ghs_mean_deriv_hasDerivAt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (u y x : Ω → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun v => ghsMean u y v x)) (ghsThird u y t x y y) t := by
  have he : deriv (fun v => ghsMean u y v x) = fun v =>
      ghsMean u y v (fun s => x s * y s) - ghsMean u y v x * ghsMean u y v y := by
    funext v
    exact (ghs_mean_hasDerivAt u y x v).deriv
  rw [he]
  have h := (ghs_mean_hasDerivAt u y (fun s => x s * y s) t).sub
    ((ghs_mean_hasDerivAt u y x t).mul (ghs_mean_hasDerivAt u y y t))
  apply h.congr_deriv
  unfold ghsThird
  ring

theorem ghs_concave_of_third_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (u y x : Ω → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ghsThird u y t x y y ≤ 0) :
    ConcaveOn ℝ (Set.Ici 0) (fun t => ghsMean u y t x) := by
  apply concaveOn_of_deriv2_nonpos' (convex_Ici 0)
  · exact fun t _ => (ghs_mean_hasDerivAt u y x t).differentiableAt.differentiableWithinAt
  · exact fun t _ => (ghs_mean_deriv_hasDerivAt u y x t).differentiableAt.differentiableWithinAt
  · intro t ht
    change deriv (deriv (fun v => ghsMean u y v x)) t ≤ 0
    rw [(ghs_mean_deriv_hasDerivAt u y x t).deriv]
    exact h t ht

end Coelestis.CriticalPhenomena