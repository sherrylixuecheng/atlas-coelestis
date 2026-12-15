import Coelestis.Organic.WinsteinHolness

/-!
# Tests for OR-08 · Winstein–Holness kinetics

1. **The hypotheses can hold together**: with `K = 2`, `k_A = 1`, `k_B = 3`, the pre-equilibrium
   trajectory `A t = e^{−7t/3}`, `B t = 2 e^{−7t/3}` satisfies `hPre` and `hMass` (the same
   trajectory as in the OR-04 tests).
2. **Known answer**: `k_obs = (1 + 2·3)/(1 + 2) = 7/3`, `x_A = 1/3`, `x_B = 2/3`, and
   `x_A k_A + x_B k_B = 1/3 + 2 = 7/3`.
3. **Known answer**: for the trajectory above the integrated law gives
   `A t + B t = 3 e^{−7t/3}`, which agrees with the trajectory itself.
4. **Initial-rate form without pre-equilibrium**: `A t = 1`, `B t = 2 − 7 t` is at
   equilibrium only at `t = 0` (`B 1 ≠ 2 A 1`), yet satisfies the hypotheses of
   `winsteinHolness_initialRate`, which gives initial rate `−7 = −(7/3)·3`.
5. **Equal rate constants**: `k_A = k_B = k` gives `k_obs = k` for every `K > 0`.
-/

namespace Coelestis.Organic.WinsteinHolnessTest

open Real

/-- Conformer `A` along the pre-equilibrium trajectory. -/
noncomputable def A₀ (t : ℝ) : ℝ := exp (-(7 / 3) * t)
/-- Conformer `B = 2 A`. -/
noncomputable def B₀ (t : ℝ) : ℝ := 2 * exp (-(7 / 3) * t)

theorem hasDerivAt_decay (x : ℝ) :
    HasDerivAt (fun s => exp (-(7 / 3) * s)) (exp (-(7 / 3) * x) * (-(7 / 3))) x := by
  simpa using ((hasDerivAt_id x).const_mul (-(7 / 3) : ℝ)).exp

theorem pre : ∀ t, B₀ t = 2 * A₀ t := fun _ => rfl

theorem mass : ∀ t, HasDerivAt (fun s => A₀ s + B₀ s) (-(1 * A₀ t + 3 * B₀ t)) t := by
  intro t
  have h : HasDerivAt (fun s => A₀ s + B₀ s) _ t :=
    (hasDerivAt_decay t).add ((hasDerivAt_decay t).const_mul 2)
  convert h using 1
  simp only [A₀, B₀]; ring

/-- Test 1: the hypotheses of `winsteinHolness_decay` hold together. -/
example : (0 : ℝ) < 2 ∧ (∀ t, B₀ t = 2 * A₀ t) ∧
    (∀ t, HasDerivAt (fun s => A₀ s + B₀ s) (-(1 * A₀ t + 3 * B₀ t)) t) :=
  ⟨by norm_num, pre, mass⟩

/-- Test 2: known values of `k_obs` and of the mole fractions. -/
example : winsteinHolnessRate 2 1 3 = 7 / 3 ∧ conformerFractionA 2 = 1 / 3 ∧
    conformerFractionB 2 = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [winsteinHolnessRate, conformerFractionA, conformerFractionB]

/-- Test 2: the weighted mean equals `7/3` through the theorem. -/
example : conformerFractionA 2 * 1 + conformerFractionB 2 * 3 = 7 / 3 := by
  rw [winsteinHolness_kobs (by norm_num : (0 : ℝ) < 2)]
  norm_num [winsteinHolnessRate]

/-- Test 2: the fractions along the trajectory are `1/3` and `2/3`. -/
example (t : ℝ) : A₀ t / (A₀ t + B₀ t) = 1 / 3 ∧ B₀ t / (A₀ t + B₀ t) = 2 / 3 := by
  have hS : A₀ t + B₀ t ≠ 0 := by simp only [A₀, B₀]; positivity
  have h := winsteinHolness_fractions (by norm_num : (0 : ℝ) < 2) pre hS
  norm_num [conformerFractionA, conformerFractionB] at h
  exact h

/-- Test 3: the integrated law gives `A t + B t = 3 e^{−7t/3}`. -/
example (t : ℝ) : A₀ t + B₀ t = 3 * exp (-(7 / 3 * t)) := by
  rw [winsteinHolness_decay (kA := 1) (kB := 3) (by norm_num) pre mass t]
  norm_num [A₀, B₀, winsteinHolnessRate]

/-- Test 3: the trajectory itself agrees. -/
example (t : ℝ) : A₀ t + B₀ t = 3 * exp (-(7 / 3 * t)) := by
  simp only [A₀, B₀]; ring_nf

/-- Test 4: a trajectory at equilibrium only at `t = 0`. -/
example : (fun _ : ℝ => (2 : ℝ) - 7 * 1) 1 ≠ 2 * (fun _ : ℝ => (1 : ℝ)) 1 ∧
    HasDerivAt (fun s : ℝ => (fun _ : ℝ => (1 : ℝ)) s + (fun s : ℝ => 2 - 7 * s) s)
      (-(winsteinHolnessRate 2 1 3 * ((fun _ : ℝ => (1 : ℝ)) 0 + (fun s : ℝ => 2 - 7 * s) 0))) 0 := by
  refine ⟨by norm_num, ?_⟩
  apply winsteinHolness_initialRate (K := 2) (by norm_num) (by norm_num)
  have h : HasDerivAt (fun s : ℝ => (1 : ℝ) + (2 - 7 * s)) (0 + (0 - 7 * 1)) 0 :=
    (hasDerivAt_const _ _).add ((hasDerivAt_const _ _).sub ((hasDerivAt_id _).const_mul _))
  convert h using 1
  norm_num

/-- Test 5: equal conformer rate constants give `k_obs = k`. -/
example (K k : ℝ) (hK : 0 < K) : winsteinHolnessRate K k k = k := by
  have : (1 + K) ≠ 0 := by positivity
  unfold winsteinHolnessRate
  field_simp

end Coelestis.Organic.WinsteinHolnessTest
