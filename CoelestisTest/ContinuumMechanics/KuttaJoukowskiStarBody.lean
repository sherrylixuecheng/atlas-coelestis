import Coelestis.ContinuumMechanics.KuttaJoukowskiStarBody
import Mathlib.Tactic

/-!
# FL-12 contour and pressure checks

The inverse field has integral `2πi` on the noncircular polar profile
`r(t) = 2 + cos(2πt)`. With unit density, stream speed two and circulation three,
the unit cylinder has pressure force `−6i`.
-/

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Coelestis.ContinuumMechanics.Test

private noncomputable def profile (t : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * t)

private theorem exterior_closure_norm_lower {r : ℝ → ℝ}
    (hLower : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ r t) :
    closure (starBodyExterior r) ⊆ {z : ℂ | 1 ≤ ‖z‖} := by
  have hs : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  apply closure_minimal _ hs
  rintro z ⟨t, ht, d, hd, rfl⟩
  have hd1 := (hLower t ht).trans hd.le
  have hd0 : 0 ≤ d := by linarith
  simpa only [mem_setOf_eq, norm_circleMap_zero, abs_of_nonneg hd0] using hd1

example :
    (∫ t in (0 : ℝ)..1, (starBodyCurve profile t)⁻¹ * deriv (starBodyCurve profile) t) =
      2 * Real.pi * Complex.I := by
  have hLower (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ profile t := by
    unfold profile
    linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  have hAvoid {z : ℂ} (hz : z ∈ closure (starBodyExterior profile)) : z ≠ 0 := by
    have hn : 1 ≤ ‖z‖ := exterior_closure_norm_lower hLower hz
    rintro rfl
    norm_num at hn
  have hDiff : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (starBodyExterior profile) :=
    differentiableOn_inv.mono (fun _ hz => hAvoid (subset_closure hz))
  have hCont : ContinuousOn (fun z : ℂ => z⁻¹) (closure (starBodyExterior profile)) :=
    continuousOn_inv₀.mono (fun _ hz => hAvoid hz)
  have hSmooth : ContDiff ℝ 2 profile := by
    unfold profile
    fun_prop
  have hPeriodic : Function.Periodic profile 1 := by
    intro t
    simp only [profile, mul_add, mul_one, Real.cos_add_two_pi]
  have hEncloses (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : profile t < 4 := by
    unfold profile
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  rw [star_body_contour_eq_circle profile 4 (fun z => z⁻¹) hSmooth hPeriodic hEncloses hDiff hCont]
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num : (4 : ℝ) ≠ 0)

example :
    pressureForceOnContour (fun z => (1 / 2 : ℝ) * (2 ^ 2 - ‖cylinderW 2 1 3 z‖ ^ 2))
      (starBodyCurve fun _ => 1) (deriv (starBodyCurve fun _ => 1)) 0 1 =
        -6 * Complex.I := by
  let r : ℝ → ℝ := fun _ => 1
  let γ := starBodyCurve r
  let W := cylinderW 2 1 3
  have hExt := exterior_closure_norm_lower (r := r) (fun _ _ => le_rfl)
  have hCyl := cylinder_differentiableOn (U := 2) (Γ := 3) (by norm_num : (0 : ℝ) < 1)
  have hDiff : DifferentiableOn ℂ W (starBodyExterior r) :=
    hCyl.mono (fun _ hz => hExt (subset_closure hz))
  have hCont : ContinuousOn W (closure (starBodyExterior r)) := hCyl.continuousOn.mono hExt
  have hNorm (t : ℝ) : ‖γ t‖ = 1 := by simp [γ, starBodyCurve, r]
  have hDeriv (t : ℝ) : deriv γ t = (2 * Real.pi) • (γ t * Complex.I) := by
    have hArg : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t :=
      hasDerivAt_const_mul _
    have hd := (hasDerivAt_circleMap 0 1 (2 * Real.pi * t)).scomp t hArg
    change HasDerivAt γ ((2 * Real.pi) • (γ t * Complex.I)) t at hd
    exact hd.deriv
  have hStream (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : (W (γ t) * deriv γ t).im = 0 := by
    have hRadial := cylinder_noPenetration (U := 2) (Γ := 3)
      (by norm_num : (0 : ℝ) < 1) (hNorm t)
    change W (γ t) * γ t = -conj (W (γ t) * γ t) at hRadial
    have hRe : (W (γ t) * γ t).re = 0 := by
      have h := congrArg Complex.re hRadial
      simp only [Complex.neg_re, Complex.conj_re] at h
      linarith
    rw [hDeriv, Complex.real_smul]
    have hFactor : W (γ t) * ((↑(2 * Real.pi) : ℂ) * (γ t * Complex.I)) =
        ((↑(2 * Real.pi) : ℂ) * (W (γ t) * γ t)) * Complex.I := by ring
    rw [hFactor]
    simp [Complex.mul_im, Complex.mul_re, hRe]
  have hForce := star_body_kutta_joukowski_pressure_force r 2 1 2 3 0 W
    (fun z => 0 + 1 / 2 * (2 ^ 2 - ‖W z‖ ^ 2))
    (fun _ _ => zero_lt_one) contDiff_const (fun _ => rfl)
    (fun _ _ => by change (1 : ℝ) < 2; norm_num)
    hDiff hCont (cylinder_tail 2 1 3) hStream (fun _ _ => rfl)
  norm_num [r, W] at hForce ⊢
  convert hForce using 1
  ring

end Coelestis.ContinuumMechanics.Test
