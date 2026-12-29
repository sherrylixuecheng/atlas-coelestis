import Coelestis.AdvancedQuantum.JostPartialWaveL

/-!
# Tests for `JostPartialWaveL` (QA-07.8–QA-07.20)

1. Known answer (DLMF 10.49.1): `a_k(5/2) = 1, 3, 3` for `k = 0, 1, 2`; hence the `ℓ = 2`
   Riccati–Hankel solution is `e^{ikr}(k² + 3ik/r - 3/r²)`, and the `ℓ = 1` one is
   `e^{ikr}(k + i/r)` (the round-5 `exteriorSolution1`).
2. Witness: the free potential `V = 0` on `[0, 1]` satisfies the standing hypotheses.
3. Known answer: for `V = 0`, `k = 0` the reduced regular solution is `w ≡ 1` (uniqueness part of
   `regularSolutionL_reduced_volterra`), so `φ_ℓ(0, r) = r^{ℓ+1}`.
4. Known answer: for `V = 0` the Jost function is identically `-1` (QA-07.16), for every `ℓ`.
5. Consistency with `jostFunctionL_threshold`: the free problem has no threshold zero, so
   `ℓ φ_ℓ(0, 1) + φ_ℓ'(0, 1) ≠ 0` (here `2ℓ + 1`).
6. Consistency with QA-07.18: the constants of the high-energy rate exist for `ℓ = 2`.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real

namespace Coelestis.AdvancedQuantum.JostPartialWaveLTest

open Coelestis.AdvancedQuantum

/-- DLMF 10.49.1 at `n = 2`: `a₀ = 1`, `a₁ = 3`, `a₂ = 3`. -/
lemma rhCoeff_two : rhCoeff 2 0 = 1 ∧ rhCoeff 2 1 = 3 ∧ rhCoeff 2 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rhCoeff, Nat.factorial] <;> norm_num

/-- The `ℓ = 2` Riccati–Hankel solution in closed form. -/
example (k : ℂ) (r : ℝ) :
    riccatiHankel 2 k r = exp (I * k * r) * (k ^ 2 + 3 * I * k / r - 3 / (r : ℂ) ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := rhCoeff_two
  simp only [riccatiHankel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]
  norm_num
  ring

/-- The `ℓ = 1` Riccati–Hankel solution is `e^{ikr}(k + i/r)`. -/
example (k : ℂ) (r : ℝ) : riccatiHankel 1 k r = exp (I * k * r) * (k + I / r) := by
  have h0 : rhCoeff 1 0 = 1 := by simp [rhCoeff]
  have h1 : rhCoeff 1 1 = 1 := by simp [rhCoeff, Nat.factorial]
  simp only [riccatiHankel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
  norm_num
  ring

/-- The free potential satisfies the hypotheses of the module. -/
lemma free_hypotheses : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (0 : ℂ)) r).im = 0 :=
  ⟨continuousOn_const, fun _ _ => rfl⟩

/-- For `V = 0` and `k = 0` the reduced regular solution is identically `1` on `[0, 1]`. -/
lemma free_reduced (ℓ : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    pwlReduced ℓ (clampedPotential 1 (fun _ => 0)) ((0 : ℂ) ^ 2) r = 1 :=
  ((regularSolutionL_reduced_volterra ℓ 1 (fun _ => 0) zero_le_one continuousOn_const 0).2.2
    (fun _ => 1) continuousOn_const (fun r _ => by simp) r hr).symm

/-- The free zero-energy regular solution is `r^{ℓ+1}`. -/
example (ℓ : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    regularSolutionL ℓ 1 (fun _ => 0) 0 r = (r : ℂ) ^ (ℓ + 1) := by
  rw [regularSolutionL, free_reduced ℓ r hr, mul_one]

/-- The free Jost function is identically `-1`, for every `ℓ` and `k`. -/
lemma free_jost (ℓ : ℕ) (k : ℂ) : jostFunctionL ℓ 1 (fun _ => 0) k = -1 := by
  rw [jostFunctionL_eq_neg_one_sub_integral ℓ 1 (fun _ => 0) one_pos continuousOn_const k]
  simp

/-- Consistency with `jostFunctionL_threshold`: the free problem has no threshold zero. -/
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (ℓ : ℂ) * regularSolutionL ℓ 1 (fun _ => 0) 0 1 +
      ((1 : ℝ) : ℂ) * regularSolutionLDeriv ℓ 1 (fun _ => 0) 0 1 ≠ 0 := by
  intro h
  have hiff := (jostFunctionL_threshold ℓ hℓ 1 (fun _ => 0) one_pos free_hypotheses.1
    free_hypotheses.2).1
  have := hiff.mpr h
  rw [free_jost] at this
  norm_num at this

/-- QA-07.18 for `ℓ = 2` and the free potential: the constants exist (and any `C ≥ 0` works). -/
example : ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ k : ℂ, 0 ≤ k.im → K₀ ≤ ‖k‖ →
    ‖jostFunctionL 2 1 (fun _ => 0) k + 1‖ ≤ C / ‖k‖ :=
  jostFunctionL_add_one_norm_le 2 (by norm_num) 1 (fun _ => 0) one_pos continuousOn_const

/-- Levinson's theorem (QA-07.20) applied to the free `ℓ = 2` problem with the constant argument
`θ ≡ π` of `F₂ ≡ -1`. -/
example : ∃ θ₀ θ₁ : ℝ, Tendsto (fun _ : ℝ => π) (𝓝[>] 0) (𝓝 θ₀) ∧
    Tendsto (fun _ : ℝ => π) atTop (𝓝 θ₁) ∧
    θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL 2 1 (fun _ => 0) k = 0} : ℝ) :=
  jostFunctionL_levinson_unconditional 2 (by norm_num) 1 (fun _ => 0) one_pos continuousOn_const
    free_hypotheses.2 (fun _ => π) continuousOn_const
    (fun k _ => by rw [free_jost]; simp [Complex.exp_pi_mul_I])

/-- The free `ℓ = 2` problem has no bound states, so the winding above is `0`. -/
example : (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL 2 1 (fun _ => 0) k = 0} : ℝ) = 0 := by
  have hset : {k : ℂ | 0 ≤ k.im ∧ jostFunctionL 2 1 (fun _ => 0) k = 0} = ∅ := by
    ext k; simp [free_jost]
  rw [hset]; simp

end Coelestis.AdvancedQuantum.JostPartialWaveLTest
