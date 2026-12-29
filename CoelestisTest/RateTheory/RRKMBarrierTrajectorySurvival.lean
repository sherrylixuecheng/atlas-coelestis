import CoelestisStatements.RateTheory.RRKMBarrierTrajectorySurvival

/-! Known answers for the actual inertial crossing trajectory and canonical normalization. -/

set_option autoImplicit false

noncomputable section

open Set

namespace Coelestis.RateTheory

/-- A unit mass and unit barrier frequency carry initial (q,p)=(-3/5,1)
to the surface at time log 2 with positive exit momentum 4/5. -/
example :
    rrkmBarrierTrajectory 1 1 (-(3 / 5)) 1 (Real.log 2) = (0, 4 / 5) ∧
    (-(3 / 5), 1) ∈ rrkmBarrierCrossed 1 1 (Real.log 2) := by
  have hExp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hNeg : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hExp]; norm_num
  have hC : Real.cosh (Real.log 2) = 5 / 4 := by norm_num [Real.cosh_eq, hExp, hNeg]
  have hS : Real.sinh (Real.log 2) = 3 / 4 := by norm_num [Real.sinh_eq, hExp, hNeg]
  have hTrajectory : rrkmBarrierTrajectory 1 1 (-(3 / 5)) 1 (Real.log 2) = (0, 4 / 5) := by
    norm_num [rrkmBarrierTrajectory, hC, hS]
  refine ⟨hTrajectory, Real.log 2, ⟨Real.log_nonneg (by norm_num), le_rfl⟩, ?_⟩
  rw [hTrajectory]

/-- The unit slab starts with positive canonical surface flux and retains at least half its
population for every nonnegative time. -/
example : 0 < rrkmBarrierCanonicalFlux 1 1 1 1 ∧
    ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ 1 - rrkmBarrierReactedFraction 1 1 1 1 t := by
  exact ⟨(rrkm_barrier_right_initial_flux 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2,
    (rrkm_barrier_survival_not_exponential 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2.1⟩

end Coelestis.RateTheory
