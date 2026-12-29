import Coelestis.NuclearPhysics.ElasticElectronCartesianPhaseSpace

/-!
# NP-21 · Cartesian final-state phase-space checks

A constant unit angular weight and a positive box width meet all the premises of the
Cartesian disintegration at `M = E = 2`. At the direction orthogonal to the beam, the
angular variable is `1/2`, the outgoing lepton energy is `1`, and
the limiting phase-space density is `1/(64 π²)`.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

local notation "V3" => EuclideanSpace ℝ (Fin 3)

example : labCartesianPhaseSpaceBox 2 2 (1 / 4) (fun _ => 1) =
    ∫⁻ ω, ENNReal.ofReal (labPhaseSpaceBox 2 2 (labHalfAngleSq ω) (1 / 4)) ∂sphereMeasure := by
  simpa only [mul_one] using
    lab_cartesian_phase_space_box_eq_radial 2 2 (1 / 4) (by norm_num) (by norm_num)
      (fun _ => 1) measurable_const

/-- At the right-angle outgoing momentum of length one, the target has energy three. -/
example : labCartesianTargetEnergy 2
    (EuclideanSpace.single 2 2 - EuclideanSpace.single 0 1 : V3) = 3 := by
  unfold labCartesianTargetEnergy
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (show (0 : ℝ) < 3 by norm_num),
    norm_sub_sq_real, EuclideanSpace.inner_single_left]
  norm_num [PiLp.norm_single, PiLp.single_apply]

example : Tendsto (labPhaseSpaceBox 2 2 (labHalfAngleSq (EuclideanSpace.single 0 1 : V3)))
    (𝓝[>] 0) (𝓝 (1 / (64 * Real.pi ^ 2))) := by
  have hs : labHalfAngleSq (EuclideanSpace.single 0 1 : V3) = 1 / 2 := by
    norm_num [labHalfAngleSq, PiLp.single_apply]
  rw [hs]
  convert lab_two_body_phase_space 2 2 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num <;> ring

/-- The direction-independent bound also applies at backward scattering and at the largest
allowed width `ε = M/2`. -/
example : labPhaseSpaceBox 2 2 1 1 ≤
    (2 + 2 * 2) / (16 * Real.pi ^ 2 * 2) * ((2 * 2 + 3 * 2) / 2) :=
  lab_phase_space_box_uniform_bound 2 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The whole sphere is an admissible angular acceptance of finite weight. -/
example : Tendsto (fun ε => labCartesianPhaseSpaceBox 2 2 ε (fun _ => 1)) (𝓝[>] 0)
    (𝓝 (∫⁻ ω, ENNReal.ofReal ((2 / (1 + 2 * 2 * labHalfAngleSq ω / 2)) ^ 2 /
      (16 * Real.pi ^ 2 * 2 * 2)) ∂sphereMeasure)) := by
  have hInt : (∫⁻ _ : V3, 1 ∂sphereMeasure) ≠ ∞ := by
    rw [lintegral_const, one_mul, sphereMeasure_univ]
    exact ENNReal.ofReal_ne_top
  simpa only [mul_one] using
    lab_cartesian_phase_space_box_tendsto 2 2 (by norm_num) (by norm_num)
      (fun _ => 1) measurable_const hInt
