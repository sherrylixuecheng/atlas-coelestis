import Coelestis.RateTheory.InstantonSampledZeroMode

/-!
# Tests for the near-zero mode of the sampled bounce (RT-13)

* Known answers: the cyclic neighbours `cycNext 3 2 = 0`, `cycPrev 3 0 = 2`, `cycNext 5 1 = 2`.
* Non-vacuity: `sampled_bounce_small_eigenvalue` for the periodic orbit `q = sin` of
  `m q̈ = V₁(q)` with `m = 1`, `V₁(x) = −x`, `V₂ = −1`, period `2π`.
-/

set_option autoImplicit false

open Filter Topology Set Matrix
open scoped Real

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem cyc_known : cycNext 3 2 = 0 ∧ cycPrev 3 0 = 2 ∧ cycNext 5 1 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cycNext, cycPrev]

/-- Non-vacuity: the sine orbit has a near-zero discrete eigenvalue for many beads. -/
theorem sine_orbit_small_eigenvalue :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))).eigenvalues i| ≤
        1 / 10 ∧
      (sampledFluctuation N 1 (2 * π) Real.sin (fun _ => -1)).det =
        (periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) 1 (2 * π / (N + 3))
          (fun τ => (fun _ : ℝ => (-1 : ℝ)) (Real.sin (τ - 2 * π / (N + 3))))) i :=
  sampled_bounce_small_eigenvalue 1 (2 * π) Real.sin Real.cos (fun x => -x) (fun _ => -1)
    one_pos (by positivity) Real.hasDerivAt_sin
    (fun t => by simpa using Real.hasDerivAt_cos t)
    (fun x => hasDerivAt_neg x) continuous_const Real.sin_periodic
    ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩ (1 / 10) (by norm_num)

end CoelestisTest.RateTheory
