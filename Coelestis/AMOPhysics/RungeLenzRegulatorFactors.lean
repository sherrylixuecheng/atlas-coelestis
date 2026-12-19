import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# AM-38 · Vanishing scalar Runge–Lenz regulator factors away from the origin

The imported regularized commutator contains the scalar factors
ε²/r(ε)³ and ε²/r(ε)⁵ with r(ε)=sqrt(r²+ε²). For every fixed positive
lower bound δ on r, these factors are bounded uniformly by ε²/δ³ and
ε²/δ⁵ respectively, and tend to zero at fixed r>0. These are scalar
bounds outside the singularity. No operator or domain limit is taken.
-/

namespace Coelestis.AMOPhysics

open Topology

/-- A positive distance from the origin controls every inverse power of the regularized radius. -/
theorem runge_lenz_regulator_factor_bound {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (ε : ℝ) (k : ℕ) :
    0 ≤ ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ k ∧
    ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ k ≤ ε ^ 2 / δ ^ k := by
  have h : δ ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    calc
      δ ≤ r := hr
      _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq (hδ.le.trans hr)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  exact ⟨by positivity, div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
    (pow_le_pow_left₀ hδ.le h k)⟩

/-- At any nonzero radius the scalar regulator correction tends to zero. -/
theorem runge_lenz_regulator_factor_tendsto {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Filter.Tendsto (fun ε : ℝ => ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ k)
      (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun ε : ℝ => ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ k) 0 := by
    apply (continuous_pow 2).continuousAt.div
    · exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).pow k).continuousAt
    · change (Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2)) ^ k ≠ 0
      simp [Real.sqrt_sq hr.le, hr.ne']
  simpa using h.tendsto

end Coelestis.AMOPhysics
