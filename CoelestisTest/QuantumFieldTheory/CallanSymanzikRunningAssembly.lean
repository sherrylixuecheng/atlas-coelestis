import Coelestis.QuantumFieldTheory.CallanSymanzikRunningAssembly

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Known answer: at the reference scale the running coupling is its initial value. -/
example (b g₀ : ℝ) : oneLoopRunningCoupling b g₀ 0 = g₀ := by
  simp [oneLoopRunningCoupling]

/-- Known answer: with `b = 1/4`, `g₀ = 1`, at `t = 3/2` the coupling has doubled,
since `1 − 2 · (1/4) · 1 · (3/2) = 1/4`. -/
example : oneLoopRunningCoupling (1 / 4) 1 (3 / 2) = 2 := by
  have h : (1 : ℝ) - 2 * (1 / 4) * 1 ^ 2 * (3 / 2) = (1 / 2) ^ 2 := by norm_num
  rw [oneLoopRunningCoupling, h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Witness: the hypotheses of `callanSymanzik_oneLoopRunning` hold together for the
explicit running with `b = 1/4`, `g₀ = 1` on `[-1, 1]`, a constant correlator and no field
normalization, and the theorem returns the explicit coupling at `t = 1`. -/
example : oneLoopRunningCoupling (1 / 4) 1 1 = oneLoopRunningCoupling (1 / 4) 1 1 ∧
    (0 : (ℝ × ℝ) →L[ℝ] ℝ) (1, 0) +
      1 / 4 * oneLoopRunningCoupling (1 / 4) 1 1 ^ 3 * (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 1) +
      ((0 : ℕ) : ℝ) * 0 * (fun _ : ℝ × ℝ => (1 : ℝ)) (1, oneLoopRunningCoupling (1 / 4) 1 1)
      = 0 := by
  have hBranch : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < 1 - 2 * (1 / 4) * 1 ^ 2 * t := by
    intro t ht
    nlinarith [ht.2]
  exact callanSymanzik_oneLoopRunning 0 (1 / 4) 1 (-1) 1 1
    (oneLoopRunningCoupling (1 / 4) 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (by norm_num) (by norm_num) hBranch
    (fun t ht => oneLoopRunningCoupling_hasDerivAt _ _ t (hBranch t ht))
    (by simp [oneLoopRunningCoupling])
    (fun t _ => hasDerivAt_const t 0)
    (fun t _ => hasFDerivAt_const 1 _)
    (fun t _ => Eventually.of_forall fun s => by simp)
    1 ⟨by norm_num, le_rfl⟩

end Coelestis.QuantumFieldTheory
