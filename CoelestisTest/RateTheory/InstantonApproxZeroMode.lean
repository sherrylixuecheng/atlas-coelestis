import Coelestis.RateTheory.InstantonApproxZeroMode

/-!
# Tests for the primed determinant from an approximate zero mode (RT-13)

* Known answer: for the `1 × 1` matrix `!![a]` the eigenvalue is `a` and the primed determinant
  is the empty product `1`; `primedDet_near_zero_bound` then holds with `D = 1`, `C = 0`.
* Non-vacuity: `sampled_bounce_primedDet_continuum` for the periodic orbit `q = sin` of
  `m q̈ = V₁(q)` (`m = 1`, `V₁(x) = −x`, `V₂ = −1`, period `2π`), with solution families of the
  shifted Jacobi equation built by `jacobi_solution_exists`; `discrete_primedDet_near_zero` for
  `W = 0`.
-/

set_option autoImplicit false

open Filter Topology Set Matrix
open scoped Real

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem azm_one_by_one_hermitian (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
  ext i j
  fin_cases i; fin_cases j; simp

/-- Known answer: `det' !![a] = 1` and the eigenvalue of `!![a]` is `a`. -/
theorem azm_one_by_one_known (a : ℝ) :
    primedDet (azm_one_by_one_hermitian a) 0 = 1 ∧
      (azm_one_by_one_hermitian a).eigenvalues 0 = a := by
  have hP : primedDet (azm_one_by_one_hermitian a) 0 = 1 := by simp [primedDet]
  refine ⟨hP, ?_⟩
  have h := det_eq_eigenvalue_mul_primedDet _ (azm_one_by_one_hermitian a) 0
  rw [hP, mul_one, Matrix.det_fin_one_of] at h
  exact h.symm

/-- Non-vacuity of the algebraic bound: `!![1/2]`, `c = D = 1`, `C = 0`. -/
theorem azm_one_by_one_bound :
    |1 * primedDet (azm_one_by_one_hermitian (1 / 2)) 0 - 1| ≤
      0 * |(azm_one_by_one_hermitian (1 / 2)).eigenvalues 0| := by
  refine primedDet_near_zero_bound _ (azm_one_by_one_hermitian (1 / 2)) 1 1 0 0 (fun ε _ => ?_) ?_
  · have h1 : (!![(1 / 2 : ℝ)] + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 / 2 + ε := by
      rw [Matrix.det_fin_one]; simp
    rw [h1, Matrix.det_fin_one_of]; simp
  · rw [(azm_one_by_one_known (1 / 2)).2]; norm_num [abs_of_pos]

/-- Non-vacuity: the uniform near-zero bound for `W = 0`. -/
theorem azm_free_uniform :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hA : A.IsHermitian),
      (∀ ε : ℝ, (A + ε • (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)).det =
        (periodicJacobiMatrix (k + 3) 1 (1 / (k + 3)) (fun t => (fun _ : ℝ => (0 : ℝ)) t + ε)).det) →
      ∀ i : Fin (k + 3), |hA.eigenvalues i| ≤ 1 →
        |((1 / (k + 3)) ^ 2 / 1) ^ (k + 3) * primedDet hA i -
            discreteTraceDeriv 1 1 (fun _ => 0) k| ≤ C * |hA.eigenvalues i| :=
  discrete_primedDet_near_zero 1 1 (fun _ => 0) one_pos one_pos continuous_const

/-- Non-vacuity: the sine orbit feeds the continuum primed determinant. -/
theorem azm_sine_orbit :
    ∃ uF u'F vF v'F : ℝ → ℝ → ℝ, ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))).eigenvalues i| ≤
        1 / 10 ∧
      (sampledFluctuation N 1 (2 * π) Real.sin (fun _ => -1)).det =
        (periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))) i ∧
      |((2 * π / (N + 3)) ^ 2 / 1) ^ (N + 3) *
          primedDet (periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
            (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))) i -
        monodromyTraceDeriv 1 (2 * π) (uF 0) (u'F 0) (vF 0) (v'F 0)| ≤ 1 / 10 := by
  have hU := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => (fun _ : ℝ => (-1 : ℝ)) (Real.sin s) + ε) one_pos
      (by fun_prop) 1 0
  have hV := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => (fun _ : ℝ => (-1 : ℝ)) (Real.sin s) + ε) one_pos
      (by fun_prop) 0 1
  choose uF u'F hu hu' hu0 hu'0 using hU
  choose vF v'F hv hv' hv0 hv'0 using hV
  exact ⟨uF, u'F, vF, v'F, sampled_bounce_primedDet_continuum 1 (2 * π) Real.sin Real.cos
    (fun x => -x) (fun _ => -1) one_pos (by positivity) Real.hasDerivAt_sin
    (fun t => by simpa using Real.hasDerivAt_cos t)
    (fun x => hasDerivAt_neg x) continuous_const Real.sin_periodic
    ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩ uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0
    (1 / 10) (by norm_num)⟩

end CoelestisTest.RateTheory
