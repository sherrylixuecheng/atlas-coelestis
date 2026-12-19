import Coelestis.CriticalPhenomena.YangLeePinching

namespace Coelestis.CriticalPhenomena

open Filter Metric
open scoped Topology

-- The volume-one polynomial has its only zero on the boundary of the disk.
example : yangLeePartition (fun _ : Fin 1 => (1 : ℂ)) (1 / 2) = 1 / 2 := by
  norm_num [yangLeePartition, Fin.prod_univ_one]

-- The constant sequence of finite-volume pressures has a pointwise real limit.
-- The hypotheses of the zero-free extension theorem can hold simultaneously.
example :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℝ) 1, (P (x : ℂ)).re = Real.log ‖1 - (x : ℂ)‖ := by
  have hlimit (x : ℝ) (_ : x ∈ ball (0 : ℝ) 1) :
      Tendsto (fun _ : ℕ =>
        (1 : ℝ) * Real.log ‖yangLeePartition (fun _ : Fin 1 => (1 : ℂ)) (x : ℂ)‖)
        atTop (𝓝 (Real.log ‖1 - (x : ℂ)‖)) := by
    simp [yangLeePartition]
  exact yangLee_analyticExtension_of_zeroFree (d := fun _ => 1)
    (fun _ _ => 1) (fun _ => 1) (M := 1)
    (Eventually.of_forall fun _ => by norm_num)
    (Eventually.of_forall fun _ _ => by simp)
    hlimit

end Coelestis.CriticalPhenomena
