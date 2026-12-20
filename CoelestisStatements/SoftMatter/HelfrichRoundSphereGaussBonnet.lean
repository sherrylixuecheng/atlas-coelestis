import GravityInLean.RoundSpacetime
import Mathlib

/-!
# PS-20 · Intrinsic Gaussian curvature integral of a smooth round sphere

In the regular angular chart with radius r>0 the metric is
r² dθ² + r² sin²θ dφ². The curvature is one half of the
intrinsic scalar curvature of this two-dimensional metric. Compute
the angular connection and Ricci tensor using the coordinate
definitions in GravityInLean. Integrating against the round area
density gives 4π. General surfaces and convergence of discrete
curvature measures are outside this calculation.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open GravityInLean MeasureTheory Filter

/-- The diagonal round metric in angular coordinates. -/
noncomputable def helfrichRoundMetricDiag (r : ℝ) (i : Fin 2) (x : Coords 2) : ℝ :=
  if i = 0 then r ^ 2 else r ^ 2 * sin2 (x 0)

/-- The angular connection of the round sphere. -/
noncomputable def helfrichRoundConnection (a b c : Fin 2) (x : Coords 2) : ℝ :=
  if a = 0 ∧ b = 1 ∧ c = 1 then scF (x 0)
  else if a = 1 ∧ ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0)) then cotF (x 0)
  else 0

/-- The angular connection calculated from the metric. -/
theorem helfrich_round_christoffel (r : ℝ) (hr : r ≠ 0) (a b c : Fin 2) (x : Coords 2) :
    christoffel (diag (helfrichRoundMetricDiag r))
      (diag fun i y => (helfrichRoundMetricDiag r i y)⁻¹) a b c x =
        helfrichRoundConnection a b c x := by
  rw [christoffel_diag]
  have hSin : DifferentiableAt ℝ sin2 (x 0) :=
    ((Real.hasDerivAt_sin (x 0)).pow 2).differentiableAt
  have h0 : slope 0 (fun y : Coords 2 => r ^ 2 * sin2 (y 0)) x =
      r ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)) := by
    rw [slope_along 0 (fun t => r ^ 2 * sin2 t) x, deriv_const_mul _ hSin, deriv_sin2]
  have h1 : slope 1 (fun y : Coords 2 => r ^ 2 * sin2 (y 0)) x = 0 :=
    slope_across (by decide : (0 : Fin 2) ≠ 1) (fun θ => r ^ 2 * sin2 θ) x
  have hm0 : helfrichRoundMetricDiag r 0 = fun _ => r ^ 2 := by
    funext y
    simp [helfrichRoundMetricDiag]
  have hm1 : helfrichRoundMetricDiag r 1 = fun y => r ^ 2 * sin2 (y 0) := by
    funext y
    simp [helfrichRoundMetricDiag]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [slope_diag, hm0, hm1, helfrichRoundConnection,
      slope_const, h0, h1] <;>
    (try simp only [scF, cotF, sin2]) <;>
    by_cases hs : Real.sin (x 0) = 0 <;>
    first | (simp [hs]; done) | (field_simp [hr, hs] <;> ring)

/-- Diagonal Ricci entries in the regular round angular chart. -/
theorem helfrich_round_ricci (x : Coords 2) (hθ : Real.sin (x 0) ≠ 0) :
    ricci helfrichRoundConnection 0 0 x = 1 ∧
      ricci helfrichRoundConnection 1 1 x = Real.sin (x 0) ^ 2 := by
  have hsc := (hasDerivAt_scF (x 0)).deriv
  have hcot := (hasDerivAt_cotF hθ).deriv
  have hTrig := Real.sin_sq_add_cos_sq (x 0)
  have hConn (a b c : Fin 2) : helfrichRoundConnection a b c =
      if a = 0 ∧ b = 1 ∧ c = 1 then (fun y => scF (y 0))
      else if a = 1 ∧ ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0)) then (fun y => cotF (y 0))
      else fun _ => 0 := by
    funext y
    unfold helfrichRoundConnection
    split_ifs <;> rfl
  constructor <;>
    norm_num [ricci, Fin.sum_univ_two, hConn, slope_along,
      slope_across (by decide : (0 : Fin 2) ≠ 1), slope_const, hsc, hcot] <;>
    (try simp only [scF, cotF])
  · field_simp [hθ] <;> nlinarith only [hTrig]
  · field_simp [hθ] <;>
      first | ring | nlinarith only [hTrig, congrArg (fun z => z * Real.sin (x 0) ^ 2) hTrig]

/-- Gaussian curvature as half the intrinsic scalar-curvature trace. -/
noncomputable def helfrichRoundGaussian (r : ℝ) (x : Coords 2) : ℝ :=
  (∑ i, (helfrichRoundMetricDiag r i x)⁻¹ * ricci
    (christoffel (diag (helfrichRoundMetricDiag r))
      (diag fun j y => (helfrichRoundMetricDiag r j y)⁻¹)) i i x) / 2

/-- The curvature value at any regular chart point. -/
theorem helfrich_round_gaussian (r : ℝ) (hr : r ≠ 0) (x : Coords 2) (hθ : Real.sin (x 0) ≠ 0) :
    helfrichRoundGaussian r x = (r ^ 2)⁻¹ := by
  have hΓ : christoffel (diag (helfrichRoundMetricDiag r))
      (diag fun i y => (helfrichRoundMetricDiag r i y)⁻¹) = helfrichRoundConnection := by
    funext a b c y
    exact helfrich_round_christoffel r hr a b c y
  obtain ⟨h0, h1⟩ := helfrich_round_ricci x hθ
  simp only [helfrichRoundGaussian, hΓ, Fin.sum_univ_two, h0, h1]
  norm_num [helfrichRoundMetricDiag, sin2]
  field_simp [hr, hθ] <;> ring

/-- The round-sphere Gaussian term integrates to 4π in its angular area coordinates. -/
theorem helfrich_round_curvature_integral (r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi := by
  calc
    _ = ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi * ((r ^ 2)⁻¹ * (r ^ 2 * Real.sin θ)) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [Set.uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
      have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      rw [helfrich_round_gaussian r hr _ (by simpa using hs)]
    _ = _ := by
      simp_rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hr)]
      rw [intervalIntegral.integral_const_mul, integral_sin]
      norm_num [Real.cos_pi] <;> ring

end Coelestis.SoftMatter
