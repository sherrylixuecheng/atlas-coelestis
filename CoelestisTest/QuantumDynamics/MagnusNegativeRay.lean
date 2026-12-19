import Coelestis.QuantumDynamics.MagnusNegativeRay

/-! # QD-11 · The stationary one-dimensional trajectory -/

open Set
namespace Coelestis.QuantumDynamics

example (T : ℝ) (hT : 0 ≤ T) : ∀ r : ℝ, r < 0 → (1 : ℝ) ≠ r • (1 : ℝ) :=
  magnus_no_negative_ray (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 0) T hT
    (fun t _ => hasDerivAt_const t _) continuousOn_const continuousOn_const
    (fun _ _ => by simp) one_ne_zero (by simpa using Real.pi_pos)

example (T : ℝ) (hT : 0 ≤ T) : ∀ r : ℝ, r ≤ 0 → (1 : ℝ) ≠ r • (1 : ℝ) := by
  intro r hNeg
  exact magnus_linear_evolution_no_nonpositive_eigenvalue
    (fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun _ => ContinuousLinearMap.id ℝ ℝ) T hT
    continuousOn_const (fun t _ => by simpa using hasDerivAt_const t (ContinuousLinearMap.id ℝ ℝ))
    rfl (by simpa using Real.pi_pos) 1 one_ne_zero r hNeg

end Coelestis.QuantumDynamics
