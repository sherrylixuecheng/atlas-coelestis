import Coelestis.QuantumDynamics.MagnusPiConvergence

/-! QD-11 · Tests for Magnus convergence below π.

Witness: the scalar generator `A ≡ id` on `ℂ` over `[0, 1]` has integrated norm `1`, so the
π criterion admits the coupling `z = 3`, which lies outside the earlier `log 2` disk (QD-31).
Known answers: the integrated norm of this generator is exactly `1`, and the reflection identity
reproduces `∫₀⁻¹ 1 = -1` for the first ordered coefficient. -/

open Coelestis.QuantumDynamics
open scoped NNReal

/-- The scalar unit generator on the one-dimensional Hilbert space. -/
private noncomputable def unitGenerator : ℝ → ℂ →L[ℂ] ℂ := fun _ => ContinuousLinearMap.id ℂ ℂ

private theorem unitGenerator_integratedNorm : magnusIntegratedNorm unitGenerator 1 = 1 := by
  simp [magnusIntegratedNorm, unitGenerator, ContinuousLinearMap.norm_id]

/-- Known answer: the first ordered coefficient at time `-1` equals `-1`, via the reflected
generator. -/
example : dysonOrderedTerm (fun _ : ℝ => (1 : ℝ)) 1 (-1) = -1 := by
  rw [dysonOrderedTerm_neg]
  simp [dysonOrderedTerm]

/-- The π hypothesis holds at `z = 3` although `3 · 1 > log 2`. -/
example : ‖(3 : ℂ)‖ * magnusIntegratedNorm unitGenerator 1 < Real.pi ∧
    Real.log 2 < ‖(3 : ℂ)‖ * magnusIntegratedNorm unitGenerator 1 := by
  rw [unitGenerator_integratedNorm]
  have hlog : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  norm_num
  exact ⟨Real.pi_gt_three, by linarith⟩

/-- Witness: the Magnus series of the unit generator converges absolutely at `z = 3`. -/
example : Summable fun n => ‖magnusCouplingSeries unitGenerator 1 n (fun _ => (3 : ℂ))‖ := by
  refine summable_norm_magnusCouplingSeries_pi unitGenerator continuous_const 1 zero_le_one 3 ?_
  rw [unitGenerator_integratedNorm]
  norm_num
  exact Real.pi_gt_three

/-- Witness: the radius of the Magnus series of the unit generator is at least `3`. -/
example : ((3 : ℝ≥0) : ENNReal) ≤ (magnusCouplingSeries unitGenerator 1).radius := by
  refine magnusCouplingSeries_radius_ge_pi unitGenerator continuous_const 1 zero_le_one 3 ?_
  rw [unitGenerator_integratedNorm]
  norm_num
  exact Real.pi_gt_three

/-- Witness for the exponential form: at `z = 3`, outside the `log 2` disk, the exponential of the
summed Magnus series is the propagator of the unit generator. -/
example : NormedSpace.exp (∑' n, magnusCouplingSeries unitGenerator 1 n (fun _ => (3 : ℂ))) =
    dysonEvolution (fun u => (3 : ℂ) • unitGenerator u) 1 := by
  refine exp_tsum_magnusCouplingSeries_pi unitGenerator continuous_const 1 zero_le_one 3 ?_
  rw [unitGenerator_integratedNorm]
  norm_num
  exact Real.pi_gt_three

/-- Known answer: `exp (log (1 + 0)) = 1` in `ℂ`, instantiating the near-identity lemma. -/
example : NormedSpace.exp (NormedSpace.log (1 + (0 : ℂ))) = 1 := by
  exact (exp_log_one_add (0 : ℂ) (by simp)).trans (add_zero 1)
