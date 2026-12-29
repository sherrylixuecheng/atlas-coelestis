import CoelestisStatements.CriticalPhenomena.OnsagerMomentumQuadrature
import CoelestisStatements.CriticalPhenomena.KramersWannier

/-! CP-35 · A nonzero critical dispersion interval and a supplied finite spectrum. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open MeasureTheory

example : |Real.arcosh 3| ≤ Real.pi := by
  have h := onsager_dispersion_momentum_lipschitz criticalCoupling_pos (1 / 2) 0
  unfold onsagerDispersion at h
  rw [sinh_two_mul_criticalCoupling,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h
  norm_num at h
  calc
    |Real.arcosh 3| ≤ 2 * Real.pi * (1 / 2) := h
    _ = Real.pi := by ring

private noncomputable def criticalLeading (n : ℕ) : ℝ :=
  Real.exp (((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * criticalCoupling)) +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
      onsagerDispersion criticalCoupling (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)))

example :
    |Real.log (criticalLeading 1) / 2 -
      (Real.log (2 * Real.sinh (2 * criticalCoupling)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion criticalCoupling t))| ≤ Real.pi / 4 := by
  have h := onsager_pressure_midpoint_error criticalCoupling criticalCoupling_pos criticalLeading
    (fun n => by rw [criticalLeading, Real.log_exp]) 1
  norm_num at h
  exact h

end Coelestis.CriticalPhenomena
