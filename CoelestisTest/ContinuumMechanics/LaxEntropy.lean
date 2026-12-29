import Coelestis.ContinuumMechanics.LaxEntropy

/-!
# Tests for FL-16 · Lax entropy condition

Inviscid Burgers equation `u_t + (u²/2)_x = 0`, whose flux is strictly convex with `f′(u) = u`.

1. The downward step from `1` to `0` is a weak solution at speed `1/2`; the secant-slope
   formula recovers the same speed.
2. **Known answer**: a Burgers shock between constant states `a ≠ b` (speed `(a + b)/2`) satisfies
   Lax's condition `b < (a + b)/2 < a` iff it jumps down, `b < a`. Concretely the step `1 → 0` is
   admissible and the step `0 → 1` is not.
-/

namespace Coelestis.ContinuumMechanics.LaxTest

open Function Set

/-- The speed recovered by FL-16.1 for the step `1 → 0` is the Burgers average. -/
example : (1 + 0) / 2 = (burgers 0 - burgers 1) / (0 - 1) := by
  have hWeak := (burgers_shock_speed 1 0 ((1 + 0) / 2) one_ne_zero).2 rfl
  have h := shock_speed_eq_slope burgers ((1 + 0) / 2) (const2 1) (const2 0)
    burgers_contDiff (const2_contDiff 1) (const2_contDiff 0)
    (fun t x _ => const2_pde burgers 1 t x) (fun t x _ => const2_pde burgers 0 t x)
    hWeak 0 (by simpa only [const2] using (one_ne_zero : (1 : ℝ) ≠ 0))
  simpa only [const2] using h

/-- Test 2c: the downward step `1 → 0` satisfies Lax's condition `0 < 1/2 < 1`. -/
example : (0 : ℝ) < (1 + 0) / 2 ∧ (1 + 0) / 2 < (1 : ℝ) :=
  (burgers_lax_iff 1 0 one_ne_zero).2 (by norm_num)

/-- Test 2d: the upward step `0 → 1` violates it. -/
example : ¬ ((1 : ℝ) < (0 + 1) / 2 ∧ (0 + 1) / 2 < (0 : ℝ)) := by
  rw [burgers_lax_iff 0 1 zero_ne_one]
  norm_num

end Coelestis.ContinuumMechanics.LaxTest

namespace LaxTest
open Coelestis.ContinuumMechanics

-- Lax: Burgers step 5 → -1 at speed 2 is admissible; -1 → 5 is not.
example : (-1 : ℝ) < (5 + -1) / 2 ∧ (5 + -1) / 2 < (5 : ℝ) :=
  (burgers_lax_iff 5 (-1) (by norm_num)).2 (by norm_num)

example : ¬ ((5 : ℝ) < (-1 + 5) / 2 ∧ (-1 + 5) / 2 < (-1 : ℝ)) := by
  rw [burgers_lax_iff (-1) 5 (by norm_num)]
  norm_num

end LaxTest

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! Burgers as a one-component system (`E = ℝ`, `F(v) = v²/2`, `DF v = v`, `λ(v) = v`, `r = 1`,
`ℓ = id`) with the Hugoniot curve `u(ε) = c + ε`, `s(ε) = c + ε/2`: every hypothesis of FL-16.4
holds, and the theorem returns the known answers `s(0) = c` and `s'(0) = 1/2`; FL-16.5 then says
the weak shock `c → c + ε` is admissible iff `ε < 0`, as FL-16.2 gives for Burgers. -/

namespace Coelestis.ContinuumMechanics.LaxKShockTest

open Coelestis.ContinuumMechanics Filter Topology

private theorem burgers_hasFDerivAt (v : ℝ) :
    HasFDerivAt (fun x : ℝ => x ^ 2 / 2) (v • ContinuousLinearMap.id ℝ ℝ) v := by
  have h := ((hasDerivAt_pow 2 v).div_const 2).hasFDerivAt
  convert h using 1
  ext
  simp

private theorem burgers_A (c : ℝ) :
    HasDerivAt (fun ε : ℝ => (c + ε) • ContinuousLinearMap.id ℝ ℝ)
      ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add c).smul_const (ContinuousLinearMap.id ℝ ℝ)
  exact h

/-- FL-16.4 known answer for Burgers: `s(0) = c` and `s'(0) = 1/2`. -/
example (c : ℝ) : c + 0 / 2 = c + 0 ∧ (fun _ : ℝ => (1 : ℝ) / 2) 0 = 1 / 2 :=
  hugoniot_speed_derivatives (F := fun x : ℝ => x ^ 2 / 2)
    (DF := fun v => v • ContinuousLinearMap.id ℝ ℝ) (lam := fun v => v) (r := fun _ => 1)
    (ℓ := ContinuousLinearMap.id ℝ ℝ) (u := fun ε => c + ε) (u' := fun _ => 1) (u₂ := 0)
    (s := fun ε => c + ε / 2) (s' := fun _ => 1 / 2) (lam₁ := 1) (R₁ := 0)
    burgers_hasFDerivAt (fun v => by simp) (fun w => by simp) (by simp)
    (fun ε => (hasDerivAt_id' ε).const_add c) (hasDerivAt_const _ _) rfl
    (fun ε => ((hasDerivAt_id' ε).div_const 2).const_add c) continuousAt_const
    (Eventually.of_forall fun ε => by simp only [smul_eq_mul]; ring) (burgers_A c)
    ((hasDerivAt_id' 0).const_add c) (hasDerivAt_const _ _)

/-- FL-16.5 for Burgers: near `ε = 0`, the Lax inequalities `c + ε < c + ε/2 < c` hold iff
`ε < 0`. -/
example (c : ℝ) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
    (c + ε < c + ε / 2 ∧ c + ε / 2 < c + 0) ↔ 1 * ε < 0 :=
  lax_k_inequalities_iff (F := fun x : ℝ => x ^ 2 / 2)
    (DF := fun v => v • ContinuousLinearMap.id ℝ ℝ) (lam := fun v => v) (r := fun _ => 1)
    (ℓ := ContinuousLinearMap.id ℝ ℝ) (u := fun ε => c + ε) (u' := fun _ => 1) (u₂ := 0)
    (s := fun ε => c + ε / 2) (s' := fun _ => 1 / 2) (lam₁ := 1) (R₁ := 0)
    burgers_hasFDerivAt (fun v => by simp) (fun w => by simp) (by simp)
    (fun ε => (hasDerivAt_id' ε).const_add c) (hasDerivAt_const _ _) rfl
    (fun ε => ((hasDerivAt_id' ε).div_const 2).const_add c) continuousAt_const
    (Eventually.of_forall fun ε => by simp only [smul_eq_mul]; ring) (burgers_A c)
    ((hasDerivAt_id' 0).const_add c) (hasDerivAt_const _ _) one_ne_zero

end Coelestis.ContinuumMechanics.LaxKShockTest
