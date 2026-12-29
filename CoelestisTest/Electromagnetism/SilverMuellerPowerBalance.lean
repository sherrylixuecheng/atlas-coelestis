import Coelestis.Electromagnetism.SilverMuellerPowerBalance
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EL-45 · Tests for reciprocity under the Silver–Müller condition with a vacuum exterior

* The zero fields and sources in vacuum (`ε = μ = 1`) satisfy every premise of the reciprocity
  theorem at unit frequency and unit Silver–Müller coefficients.
* A nonzero witness of the shell energy theorem: a smooth bump times a constant vector as the
  electric field, with no magnetic field, vanishes outside radius `2`, so the exterior Maxwell
  equations and the Silver–Müller condition hold there with `δ = 0`.
* Known answer: with no magnetic field the Silver–Müller residual is `a E`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Zero fields in vacuum satisfy every hypothesis of the reciprocity theorem. -/
example :
    ∫ _x : R3, (((0 : Fin 3 → ℂ) ⬝ᵥ 0) - ((0 : Fin 3 → ℂ) ⬝ᵥ 0)) = 0 := by
  refine lorentz_reciprocity_silver_mueller_vacuum_exterior 1 1 1 1 1 0 one_pos one_pos
    (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    ?_ ?_ ?_ contDiff_const contDiff_const contDiff_const contDiff_const
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => 0) tendsto_const_nhds ?_
  · simp
  · simp
  · intro x _; simp
  · exact HasCompactSupport.zero
  · exact HasCompactSupport.zero
  · intro x; simp [phasorCurl, phasorPartial]
  · intro x; simp [phasorCurl, phasorPartial]
  · intro x; simp [phasorCurl, phasorPartial]
  · intro x; simp [phasorCurl, phasorPartial]
  · exact Eventually.of_forall fun R x _ => by simp [silverMuellerResidual]

/-- The unit bump on `ℝ³`, equal to `1` on the unit ball and `0` outside radius `2`. -/
noncomputable def pbTestBump : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A nonzero electric field: the bump times the first unit vector. -/
noncomputable def pbTestField (x : R3) : Fin 3 → ℂ := fun j => if j = 0 then (pbTestBump x : ℂ) else 0

lemma pbTestField_eq_zero {x : R3} (hx : 2 ≤ ‖x‖) : pbTestField x = 0 := by
  have : pbTestBump x = 0 := pbTestBump.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  funext j; simp [pbTestField, this]

lemma pbTestField_contDiff : ContDiff ℝ 1 pbTestField := by
  refine contDiff_pi.2 fun j => ?_
  by_cases hj : j = 0
  · simp only [pbTestField, hj, ↓reduceIte]
    exact Complex.ofRealCLM.contDiff.comp pbTestBump.contDiff
  · simp only [pbTestField, hj, ↓reduceIte]
    exact contDiff_const

lemma pbTestField_ne_zero : pbTestField 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 : pbTestBump (0 : R3) = 1 :=
    pbTestBump.one_of_mem_closedBall (Metric.mem_closedBall_self pbTestBump.rIn_pos.le)
  simp [pbTestField, h1] at h0

/-- Near the field-free exterior all derivatives vanish, so every curl is zero there. -/
lemma pbTestField_curl_eq_zero {x : R3} (hx : 3 ≤ ‖x‖) : phasorCurl pbTestField x = 0 := by
  have hev : pbTestField =ᶠ[𝓝 x] fun _ => 0 := by
    have hx2 : (2 : ℝ) < ‖x‖ := by linarith
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {b : R3 | (2 : ℝ) < ‖b‖} from hx2)] with y hy using pbTestField_eq_zero hy.le
  have hj : ∀ j : Fin 3, (fun y => pbTestField y j) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := fun j =>
    hev.mono fun y hy => by simp [hy]
  funext k
  fin_cases k <;> simp [phasorCurl, phasorPartial, (hj _).fderiv_eq]

/-- Nonzero witness of the shell energy theorem: all hypotheses hold for `R₀ = 3`. -/
example : ∃ C : ℝ, ∀ᶠ R in atTop,
    R⁻¹ * ∫ x in radialShell R, ‖pbTestField x‖ ^ 2 ≤ C :=
  silverMueller_shell_energy_of_vacuum_exterior 1 1 1 1 1 3 one_pos one_pos
    pbTestField (fun _ => 0) pbTestField_contDiff contDiff_const
    (fun x hx => by simp [pbTestField_curl_eq_zero hx])
    (fun x hx => by
      rw [pbTestField_eq_zero (by linarith : (2 : ℝ) ≤ ‖x‖)]
      simp [phasorCurl, phasorPartial])
    (fun _ => 0) tendsto_const_nhds
    ((eventually_ge_atTop (2 : ℝ)).mono fun R hR x hx => by
      have : pbTestField x = 0 := pbTestField_eq_zero (le_trans hR hx.1)
      simp [silverMuellerResidual, this])

/-- Known answer: without a magnetic field the residual is `a E`. -/
example (a b : ℂ) (x : R3) :
    silverMuellerResidual a b pbTestField (fun _ => 0) x = a • pbTestField x := by
  simp [silverMuellerResidual]

end Coelestis.Electromagnetism
