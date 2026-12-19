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
  sorry

theorem ghs_mean_deriv_hasDerivAt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (u y x : Ω → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun v => ghsMean u y v x)) (ghsThird u y t x y y) t := by
  sorry

theorem ghs_concave_of_third_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (u y x : Ω → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ghsThird u y t x y y ≤ 0) :
    ConcaveOn ℝ (Set.Ici 0) (fun t => ghsMean u y t x) := by
  sorry

end Coelestis.CriticalPhenomena
