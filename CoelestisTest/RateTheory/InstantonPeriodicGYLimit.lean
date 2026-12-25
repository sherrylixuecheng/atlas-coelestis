import Coelestis.RateTheory.InstantonPeriodicGYLimit

/-!
# Tests for the continuum periodic Gel'fand–Yaglom limit (RT-13)

* Known answer: the free monodromy (`u = 1`, `v = τ`) has trace `2`.
* Non-vacuity of `periodic_gelfand_yaglom`: the free fundamental solutions satisfy every
  hypothesis, and the limit `tr M(L) − 2` is `0`.
* Non-vacuity of `stormer_tendsto`: `y = τ` for `W = 0`.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- Known answer: the free monodromy has trace `2`. -/
theorem free_monodromy_trace (L : ℝ) :
    (monodromy (fun _ => 1) (fun _ => 0) (fun t => t) (fun _ => 1) L).trace = 2 := by
  simp [monodromy, trace_fin_two]
  norm_num

/-- Non-vacuity: the free periodic determinants tend to `0`. -/
theorem free_periodic_limit (m L : ℝ) (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) (fun _ => 0)).det)) atTop (𝓝 0) := by
  have h := periodic_gelfand_yaglom m L (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun t => t)
    (fun _ => 1) hm hL continuous_const (fun _ => hasDerivAt_const _ _)
    (fun t => by simpa using hasDerivAt_const t (0 : ℝ)) rfl rfl (fun t => hasDerivAt_id t)
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) rfl rfl
  rwa [free_monodromy_trace, sub_self] at h

/-- Non-vacuity: the scheme for `y = τ`, `W = 0`, converges in value and difference quotient. -/
theorem free_stormer_limit (m L : ℝ) (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ => stormer (L / (N + 1)) m (fun _ => 0) ((fun t : ℝ => t) 0)
        ((fun t : ℝ => t) 0 + L / (N + 1) * (fun _ : ℝ => (1 : ℝ)) 0) (N + 1)) atTop (𝓝 L) :=
  (stormer_tendsto m L (fun _ => 0) (fun t => t) (fun _ => 1) hm hL continuous_const
    (fun t => hasDerivAt_id t) (fun t => by simpa using hasDerivAt_const t (1 : ℝ))).1

end CoelestisTest.RateTheory
