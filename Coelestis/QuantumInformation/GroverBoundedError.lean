import FQChem.Complexity.SearchOptimality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# QI-101 · Finite bounded-error lower bound for single-marked-item search

A fixed success threshold p>0 for every label implies average success at least
p. Apply the imported success-angle estimate and bound the input angle by
(π/2)/√N using concavity of sin on [0,π/2]. This gives an explicit Ω(√N)
query count for all N>0 and every fixed threshold p in (0,1].
-/

namespace Coelestis.QuantumInformation

open FQChem.Complexity.SearchOptimality

/-- Uniform per-label success p forces a finite square-root query lower bound. -/
theorem grover_bounded_error_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} [NeZero N] (q m : Labels N E) {x : E} (hx : ‖x‖ = 1)
    (g : List (E ≃ₗᵢ[ℂ] E)) {p : ℝ}
    (hp : ∀ i : Fin N, p ≤ ‖(m.space i).starProjection (run q x i g)‖ ^ 2) :
    Real.sqrt N * Real.arcsin (Real.sqrt p) ≤ (2 * g.length + 1) * (Real.pi / 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hAvg : p ≤ averageSuccess m (fun i => run q x i g) := by
    apply (le_div_iff₀ hN).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  have hAngle := (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hAvg)).trans (query_angle_bound q m hx g)
  let z := 1 / Real.sqrt N
  have hRoot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  have hz : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_iff₀ hRoot, one_mul]
    simpa using Real.sqrt_le_sqrt hN1
  have hChord := Real.mul_le_sin (Real.arcsin_nonneg.mpr hz) (Real.arcsin_le_pi_div_two z)
  rw [Real.sin_arcsin (by linarith) hz1] at hChord
  have hBound : Real.sqrt N * Real.arcsin z ≤ Real.pi / 2 := by
    calc
      _ = Real.sqrt N * (2 / Real.pi * Real.arcsin z) * (Real.pi / 2) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ Real.sqrt N * z * (Real.pi / 2) := by gcongr
      _ = _ := by
        dsimp [z]
        field_simp [hRoot.ne']
  have hL := mul_le_mul_of_nonneg_left hAngle hRoot.le
  change _ ≤ Real.sqrt N * ((2 * (g.length : ℝ) + 1) * Real.arcsin z) at hL
  rw [mul_left_comm (Real.sqrt N)] at hL
  exact hL.trans (mul_le_mul_of_nonneg_left hBound (by positivity))

end Coelestis.QuantumInformation
