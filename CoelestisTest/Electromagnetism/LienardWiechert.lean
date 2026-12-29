import Coelestis.Electromagnetism.LienardWiechert

/-! EL-14 non-vacuity and a radial moving-charge check of the Jacobian correction. -/

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism
open scoped InnerProductSpace NNReal

set_option autoImplicit false

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

private noncomputable def trajectory (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  u • direction

private theorem norm_direction : ‖direction‖ = 1 := by
  simp [direction]

private theorem trajectory_lipschitz : LipschitzWith 1 trajectory := by
  apply LipschitzWith.of_dist_le_mul
  intro u w
  simp [trajectory, dist_eq_norm, ← sub_smul, norm_smul, norm_direction]

private theorem trajectory_derivative : HasDerivAt trajectory direction 1 := by
  unfold trajectory
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ direction).hasFDerivAt (x := (1 : ℝ))).hasDerivAt
  rwa [ContinuousLinearMap.toSpanSingleton_apply_one] at h

private theorem observer_off_worldline : (3 : ℝ) • direction ≠ trajectory 2 := by
  intro h
  have hnorm := congrArg norm h
  norm_num [trajectory, norm_smul, norm_direction] at hnorm

private theorem retarded_event : lwArrivalTime trajectory ((3 : ℝ) • direction) 2 1 = 2 := by
  unfold lwArrivalTime trajectory
  rw [← sub_smul, norm_smul, norm_direction]
  norm_num

-- For t = 2 and x = 3 e, the unique emission time is 1 and R = 2.
example : ∃ s, lwArrivalTime trajectory ((3 : ℝ) • direction) 2 s = 2 ∧ s < 2 ∧
    ∀ u, lwArrivalTime trajectory ((3 : ℝ) • direction) 2 u = 2 → u = s :=
  lw_retarded_time_exists_unique _ _ 2 (by norm_num) (by norm_num)
    trajectory_lipschitz observer_off_worldline

-- With v = e, c = 2, ε₀ = 1 and q = 4π, the Jacobian halves R in the denominator.
example :
    lwRetardedScalar trajectory ((3 : ℝ) • direction) 2 1 (4 * Real.pi) 1 = 1 ∧
    lwRetardedVector trajectory ((3 : ℝ) • direction) 2 1 (4 * Real.pi) 1 =
      (1 / 4 : ℝ) • direction := by
  obtain ⟨hscalar, hvector⟩ := lienard_wiechert_potentials trajectory ((3 : ℝ) • direction)
    (ε₀ := 1) (4 * Real.pi) (by norm_num) (by norm_num) (by norm_num)
    trajectory_lipschitz trajectory_derivative.differentiableAt observer_off_worldline retarded_event
  have hdisp : (3 : ℝ) • direction - trajectory 1 = (2 : ℝ) • direction := by
    simp only [trajectory, ← sub_smul]
    norm_num
  have hinner : ⟪direction, direction⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
  rw [hdisp, trajectory_derivative.deriv, real_inner_smul_left, hinner,
    norm_smul, norm_direction] at hscalar
  norm_num [Real.pi_ne_zero] at hscalar
  exact ⟨hscalar, by rw [hvector, hscalar, trajectory_derivative.deriv]; norm_num⟩

end CoelestisTest.Electromagnetism

-- ==== appended: R-LEDGER-C (Claude Opus 5.5 medium, 2026-12-25) ====

/-! Distributional pullback (EL-14 restore): non-vacuity for a uniformly moving charge seen
from an observer off its line, and the known answer `Φ = q/(4π ε₀ ‖x‖)` for a static charge. -/

namespace CoelestisTest.Electromagnetism.LWPairingTest

open Coelestis.Electromagnetism MeasureTheory
open scoped InnerProductSpace NNReal

private noncomputable def e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

private noncomputable def line (u : ℝ) : EuclideanSpace ℝ (Fin 3) := u • e0

private theorem line_lipschitz : LipschitzWith 1 line := by
  apply LipschitzWith.of_dist_le_mul
  intro u w
  simp [line, e0, dist_eq_norm, ← sub_smul, norm_smul]

private theorem line_differentiable : Differentiable ℝ line := by
  unfold line; fun_prop

private theorem off_line (s : ℝ) : e1 ≠ line s := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [e1, line, e0] at h1

-- Non-vacuity: a charge moving at half the light speed (c = 2), observed off its line.
example (ψ : ℝ → ℝ) :
    lwScalarPairing line e1 2 1 1 ψ = ∫ t, ψ t * lwScalarField line e1 2 1 1 t ∧
      lwVectorPairing line e1 2 1 1 ψ = ∫ t, ψ t • lwVectorField line e1 2 1 1 t :=
  ⟨lw_scalar_pairing_eq line e1 1 (by norm_num) (by norm_num) (by norm_num) line_lipschitz
      line_differentiable off_line ψ,
    lw_vector_pairing_eq line e1 1 (by norm_num) (by norm_num) (by norm_num) line_lipschitz
      line_differentiable off_line ψ⟩

-- Known answer: a static charge at the origin gives the Coulomb potential q/(4π ε₀ ‖x‖)
-- at the unit distance, at every observation time.
example (c ε₀ q t : ℝ) :
    lwScalarField (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) e1 c ε₀ q t =
      q / (4 * Real.pi * ε₀) := by
  simp [lwScalarField, e1]

end CoelestisTest.Electromagnetism.LWPairingTest

-- ==== appended: R-EL14 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! Retarded time as a function of the event, and the space-time pairing: non-vacuity on the
uniformly moving charge, the known answer `∂t_r/∂t = 1/κ = 2` for the radial example (charge at
`u e`, `c = 2`, observer `3 e`, `t = 2`, emission at `s = 1`, `κ = 1 − 2/(2·2) = 1/2`), and the
known answer `t_r = t − ‖x‖/c` for a static charge at the origin. -/

namespace CoelestisTest.Electromagnetism.LWRetardedTimeTest

open Coelestis.Electromagnetism MeasureTheory
open scoped InnerProductSpace NNReal

private noncomputable def e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def traj (u : ℝ) : EuclideanSpace ℝ (Fin 3) := u • e

private theorem norm_e : ‖e‖ = 1 := by simp [e]

private theorem traj_lipschitz : LipschitzWith 1 traj := by
  apply LipschitzWith.of_dist_le_mul
  intro u w
  simp [traj, dist_eq_norm, ← sub_smul, norm_smul, norm_e]

private theorem traj_hasDerivAt (u : ℝ) : HasDerivAt traj e u := by
  unfold traj
  simpa using (hasDerivAt_id u).smul_const e

private theorem traj_retarded : lwRetardedTime traj ((3 : ℝ) • e) 2 2 = 1 := by
  have harr : lwArrivalTime traj ((3 : ℝ) • e) 2 1 = 2 := by
    unfold lwArrivalTime traj
    rw [← sub_smul, norm_smul, norm_e]
    norm_num
  have h := lwRetardedTime_lwArrivalTime traj ((3 : ℝ) • e) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : ((1 : ℝ≥0) : ℝ) < 2) traj_lipschitz 1
  rwa [harr] at h

-- Known answer: the observation-time derivative of the retarded time is 1/κ = 2.
example : HasDerivAt (lwRetardedTime traj ((3 : ℝ) • e) 2) 2 2 := by
  have hx : (3 : ℝ) • e ≠ traj (lwRetardedTime traj ((3 : ℝ) • e) 2 2) := by
    rw [traj_retarded]
    intro h
    have hn := congrArg norm h
    norm_num [traj, norm_smul, norm_e] at hn
  have h := hasDerivAt_lwRetardedTime traj ((3 : ℝ) • e) (by norm_num) (by norm_num : ((1 : ℝ≥0) : ℝ) < 2)
    traj_lipschitz (traj_hasDerivAt _).differentiableAt hx
  rw [traj_retarded, (traj_hasDerivAt 1).deriv] at h
  have hdisp : (3 : ℝ) • e - traj 1 = (2 : ℝ) • e := by
    simp only [traj, ← sub_smul]; norm_num
  rw [hdisp, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, norm_e] at h
  convert h using 1
  norm_num

-- Non-vacuity of the space-time derivative on the same configuration.
example : ∃ L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ, HasFDerivAt
    (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwRetardedTime traj p.1 2 p.2) L ((3 : ℝ) • e, 2) := by
  have hx : (3 : ℝ) • e ≠ traj (lwRetardedTime traj ((3 : ℝ) • e) 2 2) := by
    rw [traj_retarded]
    intro h
    have hn := congrArg norm h
    norm_num [traj, norm_smul, norm_e] at hn
  exact ⟨_, hasFDerivAt_lwRetardedTime traj _ (by norm_num)
    (by norm_num : ((1 : ℝ≥0) : ℝ) < 2) traj_lipschitz (traj_hasDerivAt _).differentiableAt hx⟩

-- Known answer: for a static charge at the origin, t_r = t − ‖x‖/c.
example (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lwRetardedTime (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x 2 t = t - ‖x‖ / 2 := by
  have h := lwRetardedTime_lwArrivalTime (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x
    (by norm_num : (0 : ℝ) < 2) (by norm_num : ((0 : ℝ≥0) : ℝ) < 2) (LipschitzWith.const _)
    (t - ‖x‖ / 2)
  simpa [lwArrivalTime] using h

-- Non-vacuity of the space-time pairing: a charge moving at half the light speed.
example (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ∫ x, lwScalarPairing traj x 2 1 1 (φ x) =
      ∫ x, ∫ t, φ x t * lwScalarField traj x 2 1 1 t :=
  lw_scalar_spacetime_pairing_eq traj 1 (by norm_num) (by norm_num)
    (by norm_num : ((1 : ℝ≥0) : ℝ) < 2) traj_lipschitz
    (fun u => (traj_hasDerivAt u).differentiableAt) φ

end CoelestisTest.Electromagnetism.LWRetardedTimeTest
