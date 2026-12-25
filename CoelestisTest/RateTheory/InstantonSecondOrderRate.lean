import Coelestis.RateTheory.InstantonSecondOrderRate

/-!
# Tests for the second-order Gel'fand–Yaglom rates (RT-13)

* Known answer: the Störmer scheme with `W = 0` from the constant data `(1, 1)` stays at `1`
  (`stormer 1 1 0 1 1 3 = 1`), and from `(0, 0)` stays at `0`.
* Non-vacuity: for the free particle (`m = 1`, `L = 1`, `W = W₁ = W₂ = 0`) the fundamental
  solutions `y = τ`, `u = 1`, `v = τ` satisfy every hypothesis of `gelfand_yaglom_rate_sq` and
  `periodic_gelfand_yaglom_rate_sq`.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem stormer_constant_known : stormer 1 1 (fun _ => 0) 1 1 3 = 1 := by
  norm_num [stormer]

theorem stormer_zero_known : stormer 1 1 (fun _ => 0) 0 0 4 = 0 :=
  stormer_zero_zero 1 1 (fun _ => 0) 4

/-- Non-vacuity: the Dirichlet second-order rate for the free particle. -/
theorem free_dirichlet_rate_sq :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(jacobiMatrix N 1 (1 / (N + 1)) (fun _ => 0)).det /
          (jacobiMatrix N 1 (1 / (N + 1)) (fun _ => 0)).det - (fun t : ℝ => t) 1 / 1| ≤
        C * (1 / (N + 1)) ^ 2 :=
  gelfand_yaglom_rate_sq 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun t => t) (fun _ => 1)
    one_pos one_pos (fun t => hasDerivAt_const t _) (fun t => hasDerivAt_const t _)
    continuous_const (fun t => hasDerivAt_id' t) (fun t => by simpa using hasDerivAt_const t (1 : ℝ))
    rfl rfl

/-- Non-vacuity: the periodic second-order rate for the free particle. -/
theorem free_periodic_rate_sq :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |((1 / (k + 3)) ^ 2 / 1) ^ (k + 3) *
          (periodicJacobiMatrix (k + 3) 1 (1 / (k + 3)) (fun _ => 0)).det -
        ((monodromy (fun _ => 1) (fun _ => 0) (fun t => t) (fun _ => 1) 1).trace - 2)| ≤
        C * (1 / (k + 3)) ^ 2 :=
  periodic_gelfand_yaglom_rate_sq 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun t => t) (fun _ => 1) one_pos one_pos (fun t => hasDerivAt_const t _)
    (fun t => hasDerivAt_const t _) continuous_const (fun _ => rfl)
    (fun t => hasDerivAt_const t _) (fun t => by simpa using hasDerivAt_const t (0 : ℝ)) rfl rfl
    (fun t => hasDerivAt_id' t) (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) rfl rfl

end CoelestisTest.RateTheory
