import Coelestis.ContinuumMechanics.RankineHugoniot

/-!
# Tests for FL-09 · Rankine–Hugoniot jump condition

Inviscid Burgers equation `u_t + (u²/2)_x = 0` with constant states on either side of the line
`x = s t`.

1. **The hypotheses can hold together** (the statement is not vacuous): constant states are `C¹`
   classical solutions on each side, and the Burgers flux is `C¹`.
2. **Known answer**: for constant states `a ≠ b` the Burgers shock is a weak solution exactly when
   its speed is the average `s = (a + b)/2`. In particular the step from `1` down to `0` moving at
   speed `1/2` is a weak solution, and the same step moving at speed `1` is not.
-/

namespace Coelestis.ContinuumMechanics.Test

open Function

/-- Test 1: every hypothesis of `rankine_hugoniot` holds for constant states and any speed. -/
example (a b s : ℝ) :
    ContDiff ℝ 1 burgers ∧ ContDiff ℝ 1 (uncurry (const2 a)) ∧ ContDiff ℝ 1 (uncurry (const2 b)) ∧
    (∀ t x, x < s * t →
      deriv (fun τ => const2 a τ x) t + deriv (fun y => burgers (const2 a t y)) x = 0) ∧
    (∀ t x, s * t < x →
      deriv (fun τ => const2 b τ x) t + deriv (fun y => burgers (const2 b t y)) x = 0) :=
  ⟨burgers_contDiff, const2_contDiff a, const2_contDiff b, fun t x _ => const2_pde burgers a t x,
    fun t x _ => const2_pde burgers b t x⟩

/-- Test 2b: the step from `1` to `0` moving at speed `1/2` is a weak solution of Burgers. -/
example : IsWeakSolution burgers (shockProfile (1 / 2) (const2 1) (const2 0)) :=
  (burgers_shock_speed 1 0 (1 / 2) one_ne_zero).2 (by norm_num)

/-- Test 2c: the same step moving at speed `1` is not. -/
example : ¬ IsWeakSolution burgers (shockProfile 1 (const2 1) (const2 0)) := by
  rw [burgers_shock_speed 1 0 1 one_ne_zero]
  norm_num

end Coelestis.ContinuumMechanics.Test

namespace RHTest
open Coelestis.ContinuumMechanics

-- RH: the step 5 → -1 is a weak solution exactly at speed 2.
example : IsWeakSolution burgers (shockProfile 2 (const2 5) (const2 (-1))) :=
  (burgers_shock_speed 5 (-1) 2 (by norm_num)).2 (by norm_num)

example : ¬ IsWeakSolution burgers (shockProfile 3 (const2 5) (const2 (-1))) := by
  rw [burgers_shock_speed 5 (-1) 3 (by norm_num)]
  norm_num

end RHTest

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Tests for FL-09.5–FL-09.10 (curved shocks, systems, Euler shock relations)

1. **Non-vacuity, curved shock** (FL-09.5, FL-09.6): the parabolic shock `x = t²` between the
   states `(ρ, F) = (0, −2t)` on the left and `(1, 0)` on the right is a weak solution of
   `ρ_t + F_x = 0`, since `σ'(t) [ρ] = 2t = [F]`.
2. **Known answer, curved shock**: with left flux `−t` instead, the jump condition fails at `t = 1`,
   so the same profile is not a weak solution.
3. **Non-vacuity and known answer, Euler** (FL-09.8–FL-09.10): the stationary shock (`σ = 0`) of a
   `γ = 3` gas between `(ρ, w, p) = (1, 4, 1)` and `(32/19, 19/8, 15/2)`, in conserved variables
   `(1, 4, 17/2)` and `(32/19, 4, 17/2)`. The Euler fluxes agree, so the profile is a weak solution;
   FL-09.10 then gives `p₂/p₁ = normalShockRatio (4/√3) 3`, and both sides equal `15/2`.
-/

namespace Coelestis.ContinuumMechanics.CurvedShockTest

open Coelestis.ContinuumMechanics Function
open scoped ContDiff

private theorem deriv_sq (t : ℝ) : deriv (fun t : ℝ => t ^ 2) t = 2 * t := by
  simp

private theorem contDiff_zero2 (c : ℝ) : ContDiff ℝ 1 (uncurry fun (_ _ : ℝ) => c) := by
  show ContDiff ℝ 1 (fun _ : ℝ × ℝ => c)
  exact contDiff_const

private theorem contDiff_lin (k : ℝ) : ContDiff ℝ 1 (uncurry fun (t _ : ℝ) => k * t) := by
  show ContDiff ℝ 1 (fun p : ℝ × ℝ => k * p.1)
  fun_prop

/-- Test 1: the parabolic shock `x = t²` is a weak solution of the balance law. -/
example : ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (curvedProfile (fun t => t ^ 2) (fun _ _ => 0) (fun _ _ => 1) t x *
        deriv (fun τ => φ τ x) t +
      curvedProfile (fun t => t ^ 2) (fun t _ => -2 * t) (fun _ _ => 0) t x * deriv (φ t) x) = 0 :=
  (balance_rankine_hugoniot (fun t => t ^ 2) (by fun_prop) (fun _ _ => 0) (fun t _ => -2 * t)
    (fun _ _ => 1) (fun _ _ => 0) (contDiff_zero2 0) (contDiff_lin (-2)) (contDiff_zero2 1)
    (contDiff_zero2 0) (fun t x _ => by simp) (fun t x _ => by simp)).2
    (fun t => by rw [deriv_sq]; ring)

/-- Test 2: with left flux `−t` the jump condition fails at `t = 1`. -/
example : ¬ ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (curvedProfile (fun t => t ^ 2) (fun _ _ => 0) (fun _ _ => 1) t x *
        deriv (fun τ => φ τ x) t +
      curvedProfile (fun t => t ^ 2) (fun t _ => -1 * t) (fun _ _ => 0) t x * deriv (φ t) x) = 0 := by
  rw [balance_rankine_hugoniot (fun t => t ^ 2) (by fun_prop) (fun _ _ => 0) (fun t _ => -1 * t)
    (fun _ _ => 1) (fun _ _ => 0) (contDiff_zero2 0) (contDiff_lin (-1)) (contDiff_zero2 1)
    (contDiff_zero2 0) (fun t x _ => by simp) (fun t x _ => by simp)]
  intro h
  have h1 := h 1
  rw [deriv_sq] at h1
  norm_num at h1

/-- Upstream conserved state `(ρ, ρw, E) = (1, 4, 17/2)` of a `γ = 3` gas (`p = 1`). -/
private noncomputable def stateA : Fin 3 → ℝ := ![1, 4, 17 / 2]

/-- Downstream conserved state `(32/19, 4, 17/2)` (`w = 19/8`, `p = 15/2`). -/
private noncomputable def stateB : Fin 3 → ℝ := ![32 / 19, 4, 17 / 2]

private theorem pressureA : eulerPressure 3 stateA = 1 := by
  simp [eulerPressure, stateA]; norm_num

private theorem pressureB : eulerPressure 3 stateB = 15 / 2 := by
  simp [eulerPressure, stateB]; norm_num

private theorem flux_eq : eulerFlux 3 stateA = eulerFlux 3 stateB := by
  funext i
  fin_cases i <;> simp [eulerFlux, eulerPressure, stateA, stateB] <;> norm_num

private theorem const_contDiff (q : Fin 3 → ℝ) (g : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (uncurry fun (_ _ : ℝ) => g q i) := contDiff_zero2 _

private theorem const_pde (q : Fin 3 → ℝ) (i : Fin 3) (t x : ℝ) :
    deriv (fun τ => (fun (_ _ : ℝ) => q) τ x i) t +
      deriv (fun y => eulerFlux 3 ((fun (_ _ : ℝ) => q) t y) i) x = 0 := by
  simp

/-- Test 3a: the stationary shock between `stateA` and `stateB` is a weak solution of the Euler
system. -/
private theorem stationary_weak :
    IsWeakSolutionSystem (eulerFlux 3)
      (curvedProfile (fun _ => 0) (fun _ _ => stateA) (fun _ _ => stateB)) :=
  (rankine_hugoniot_system (eulerFlux 3) (fun _ => 0) contDiff_const (fun _ _ => stateA)
    (fun _ _ => stateB) (const_contDiff stateA (fun q => q)) (const_contDiff stateB (fun q => q))
    (const_contDiff stateA (eulerFlux 3)) (const_contDiff stateB (eulerFlux 3))
    (fun i t x _ => const_pde stateA i t x) (fun i t x _ => const_pde stateB i t x)).2
    (fun t i => by simp [flux_eq])

/-- Test 3b (known answer): FL-09.10 gives `p₂/p₁ = normalShockRatio (4/√3) 3`, and
both sides equal `15/2`. -/
example : eulerPressure 3 stateB / eulerPressure 3 stateA =
      Stoodfast.Fields.Fluids.Compressible.normalShockRatio (4 / Real.sqrt 3) 3 ∧
    eulerPressure 3 stateB / eulerPressure 3 stateA = 15 / 2 ∧
    Stoodfast.Fields.Fluids.Compressible.normalShockRatio (4 / Real.sqrt 3) 3 = 15 / 2 := by
  have h := euler_shock_pressure_ratio 3 (by norm_num) (fun _ => 0) contDiff_const
    (fun _ _ => stateA) (fun _ _ => stateB) (const_contDiff stateA (fun q => q))
    (const_contDiff stateB (fun q => q)) (const_contDiff stateA (eulerFlux 3))
    (const_contDiff stateB (eulerFlux 3)) (fun i t x _ => const_pde stateA i t x)
    (fun i t x _ => const_pde stateB i t x) stationary_weak 0
    (by norm_num [stateA]) (by norm_num [stateB]) (by norm_num [stateA])
    (by rw [pressureA]; norm_num) (by norm_num [stateA, stateB])
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have hN : Stoodfast.Fields.Fluids.Compressible.normalShockRatio (4 / Real.sqrt 3) 3 = 15 / 2 := by
    unfold Stoodfast.Fields.Fluids.Compressible.normalShockRatio
    rw [div_pow, hs]
    norm_num
  refine ⟨?_, by rw [pressureA, pressureB]; norm_num, hN⟩
  rw [h, pressureA]
  simp [stateA]

end Coelestis.ContinuumMechanics.CurvedShockTest
