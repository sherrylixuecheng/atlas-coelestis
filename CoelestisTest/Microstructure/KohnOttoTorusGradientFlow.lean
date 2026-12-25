import Coelestis.Microstructure.KohnOttoTorusGradientFlow
import CoelestisTest.Microstructure.KohnOttoTorusCoarsening

/-!
# Tests for MK-15 · Kohn–Otto coarsening from the `Ḣ⁻¹` gradient-flow structure

Known answers: the `Ḣ⁻¹` norm of `-3 f` is three times that of `f`; the triangle inequality for
`f + f` is consistent with homogeneity.
Non-vacuity: the stationary path `u(t) = f` (any continuous field) with velocity `v = 0`, length
derivative `0` and energy derivative `0` satisfies every hypothesis of
`torusHMinusOneNorm_deriv_le` and `gradientFlow_dissipation`. The hypotheses of
`chTorus_coarsening_gradientFlow` beyond those of `chTorus_coarsening` (whose witness is in
`CoelestisTest.Microstructure.KohnOttoTorusCoarsening`) are the velocity limit and the
dissipation identity; for a stationary profile they hold with `v = 0`, `e = 0`, as checked here.
End to end: the public witness `u0` of that file (ε = 10⁻⁴, `E ≤ 1/48`), held fixed in time with
`v = 0`, satisfies every hypothesis of `chTorus_coarsening_gradientFlow` over the shortest
admissible window.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusGradientFlow

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Known answer: homogeneity with `c = -3`. -/
example (f : UnitAddTorus (Fin 2) → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm (fun y => -3 * f y) = 3 * torusHMinusOneNorm f := by
  rw [torusHMinusOneNorm_smul f hf (-3)]; norm_num

/-- Known answer: the triangle inequality for `f + f` agrees with `‖2 f‖ = 2 ‖f‖`. -/
example (f : UnitAddTorus (Fin 2) → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm (fun y => f y + f y) = 2 * torusHMinusOneNorm f ∧
      torusHMinusOneNorm (fun y => f y + f y) ≤ torusHMinusOneNorm f + torusHMinusOneNorm f := by
  refine ⟨?_, torusHMinusOneNorm_add_le f f hf hf⟩
  have e : (fun y => f y + f y) = fun y => 2 * f y := by funext y; ring
  rw [e, torusHMinusOneNorm_smul f hf 2]; norm_num

/-- The zero field has zero `Ḣ⁻¹` norm. -/
private theorem zero_norm : torusHMinusOneNorm (d := Fin 2) (fun _ => 0) = 0 := by
  simp [torusHMinusOneNorm, mFourierCoeff]

/-- Velocity limit for a stationary path: the difference quotient is identically zero. -/
private theorem stationary_vel (f : UnitAddTorus (Fin 2) → ℝ) (t : ℝ) :
    Tendsto (fun h => torusHMinusOneNorm
      (fun y => ((fun (_ : ℝ) => f) (t + h) y - (fun (_ : ℝ) => f) t y) / h -
        (fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t y)) (𝓝[≠] 0) (𝓝 0) := by
  have e : ∀ h : ℝ, (fun y => ((fun (_ : ℝ) => f) (t + h) y - (fun (_ : ℝ) => f) t y) / h -
      (fun (_ : ℝ) (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) t y) = fun _ => 0 := by
    intro h; funext y; simp
  simp_rw [e, zero_norm]
  exact tendsto_const_nhds

/-- Non-vacuity of `torusHMinusOneNorm_deriv_le`: a stationary continuous path with zero velocity
(here `f = 0`, so all hypotheses are checked) gives `|0| ≤ 0`. -/
example (t : ℝ) : |(0 : ℝ)| ≤ torusHMinusOneNorm (fun (_ : UnitAddTorus (Fin 2)) => (0 : ℝ)) :=
  torusHMinusOneNorm_deriv_le (fun _ _ => 0) (fun _ _ => 0) t 0 (fun _ => continuous_const)
    continuous_const (stationary_vel (fun _ => 0) t) (by simpa only [zero_norm] using hasDerivAt_const t (0 : ℝ))

/-- Non-vacuity of `gradientFlow_dissipation` for a stationary path of an arbitrary continuous
field: the dissipation identity holds with `e = 0` and the length derivative is `0`. -/
example (f : UnitAddTorus (Fin 2) → ℝ) (hf : Continuous f) (t : ℝ) : (0 : ℝ) ^ 2 ≤ -0 :=
  gradientFlow_dissipation (fun _ => f) (fun _ _ => 0) t 0 0 (fun _ => hf) continuous_const
    (stationary_vel f t) (hasDerivAt_const t _) (by simp [zero_norm])

open CoelestisTest.Microstructure.KohnOttoTorusCoarsening in
/-- Non-vacuity of `chTorus_coarsening_gradientFlow` end to end, with the public witness `u0`. -/
example :
    let κ : ℝ := ε0 / (84 * (Fintype.card (Fin 1) : ℝ) ^ 2)
    let T : ℝ := 128 * torusHMinusOneNorm u0 ^ 3 / (3 * κ)
    3 * κ ^ 4 * T / 128 ≤ (∫ _t in (0 : ℝ)..T, chTorusEnergy ε0 u0 γ0 ^ 2) ^ 3 := by
  intro κ T
  have hκ : 0 < κ := by simp only [κ, ε0]; norm_num
  have hT : 0 ≤ T := by
    have : 0 ≤ torusHMinusOneNorm u0 := by unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
    simp only [T]; positivity
  have hzero : torusHMinusOneNorm (d := Fin 1) (fun _ => 0) = 0 := by
    simp [torusHMinusOneNorm, mFourierCoeff]
  have hVel : ∀ t : ℝ, Tendsto (fun h => torusHMinusOneNorm
      (fun y => ((fun (_ : ℝ) => u0) (t + h) y - (fun (_ : ℝ) => u0) t y) / h -
        (fun (_ : ℝ) (_ : UnitAddTorus (Fin 1)) => (0 : ℝ)) t y)) (𝓝[≠] 0) (𝓝 0) := by
    intro t
    have e : ∀ h : ℝ, (fun y => ((fun (_ : ℝ) => u0) (t + h) y - (fun (_ : ℝ) => u0) t y) / h -
        (fun (_ : ℝ) (_ : UnitAddTorus (Fin 1)) => (0 : ℝ)) t y) = fun _ => 0 := by
      intro h; funext y; simp
    simp_rw [e, hzero]
    exact tendsto_const_nhds
  exact chTorus_coarsening_gradientFlow (by norm_num [ε0]) hT (fun _ => u0) (fun _ _ => 0)
    (fun _ => γ0) (fun _ => 0) (fun _ => 0) (fun _ => u0_continuous) (fun _ _ => continuous_const)
    (fun _ _ => γ0_continuous) (fun _ _ => u0_grad) (fun _ _ => u0_mean) (fun t _ => hVel t)
    continuous_const (fun t _ => hasDerivAt_const t _) (fun t _ => hasDerivAt_const t _)
    (fun _ _ => by simp [hzero]) u0_energy
    (by
      show 128 * torusHMinusOneNorm u0 ^ 3 ≤ 3 * κ * T
      rw [show 3 * κ * T = 128 * torusHMinusOneNorm u0 ^ 3 by simp only [T]; field_simp])

end CoelestisTest.Microstructure.KohnOttoTorusGradientFlow
