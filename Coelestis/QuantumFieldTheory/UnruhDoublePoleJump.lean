import Mathlib
import Coelestis.QuantumFieldTheory.ScalarPropagatorJump

/-!
# QF-24 · Distributional jump of the rapidity double pole

In rapidity units the universal coincidence singularity is z⁻². The
upper-minus-lower regulated jump converges to 2πi times the derivative of
the Dirac delta, acting as −2πi times the derivative of a compactly
supported test function at zero. Separate edge values, the regular part
of the accelerated kernel and wedge KMS require further arguments.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Distributional upper-minus-lower jump of the inverse-square rapidity pole. -/
theorem unruh_double_pole_jump (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hCompact : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      ((((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) ^ 2 -
        (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) ^ 2) * (φ x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * deriv φ 0) : ℂ) * Complex.I)) := by
  have hCont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  let g := ofCompactSupport (deriv φ) hCont hCompact.deriv
  have hG (x : ℝ) : g x = deriv φ x := rfl
  have hLimit := scalarPropagatorJump_tendsto g 0
  rw [hG] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [sub_zero, hG]
  let u : ℝ → ℂ := fun x => (φ x : ℂ)
  let u' : ℝ → ℂ := fun x => Complex.ofReal (deriv φ x)
  let v : ℝ → ℂ := fun x => scalarPropagatorJump x ε
  let w : ℝ → ℂ := fun x =>
    (((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) ^ 2 -
      (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) ^ 2
  have hu (x : ℝ) : HasDerivAt u (u' x) x :=
    ((hφ.differentiable (by decide) x).hasDerivAt).ofReal_comp
  have hv (x : ℝ) : HasDerivAt v (-w x) x := by
    let c : ℂ := (ε : ℂ) * Complex.I
    have hp : (x : ℂ) + c ≠ 0 := by
      intro h
      have hIm := congrArg Complex.im h
      exact hε.ne' (by simpa [c] using hIm)
    have hm : (x : ℂ) - c ≠ 0 := by
      intro h
      have hIm := congrArg Complex.im h
      exact hε.ne' (neg_eq_zero.mp (by simpa [c] using hIm))
    have hd := (((hasDerivAt_id (x : ℂ)).add_const c).inv hp).sub
      (((hasDerivAt_id (x : ℂ)).sub_const c).inv hm)
    convert hd.comp_ofReal using 1
    · rfl
    · simp [w, c, inv_pow, sub_eq_add_neg, div_eq_mul_inv] <;> ring
  have hV : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hW : Continuous w := by
    dsimp [w]
    have hn (x : ℝ) (h : (x : ℂ) + (ε : ℂ) * Complex.I = 0) : False :=
      hε.ne' (by simpa using congrArg Complex.im h)
    have hp (x : ℝ) (h : (x : ℂ) - (ε : ℂ) * Complex.I = 0) : False :=
      hε.ne' (neg_eq_zero.mp (by simpa using congrArg Complex.im h))
    have hc : Continuous (fun x : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
    have hd : Continuous (fun x : ℝ => (x : ℂ) - (ε : ℂ) * Complex.I) := by fun_prop
    exact ((hc.inv₀ hn).pow 2).sub ((hd.inv₀ hp).pow 2)
  have hU : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hU' : Continuous u' := Complex.continuous_ofReal.comp hCont
  have hSupport : HasCompactSupport u := hCompact.comp_left Complex.ofReal_zero
  have hSupport' : HasCompactSupport u' := hCompact.deriv.comp_left Complex.ofReal_zero
  have h1 : Integrable (u * (-w)) := (hU.mul hW.neg).integrable_of_hasCompactSupport
    hSupport.mul_right
  have h2 : Integrable (u' * v) := (hU'.mul hV).integrable_of_hasCompactSupport
    hSupport'.mul_right
  have h3 : Integrable (u * v) := (hU.mul hV).integrable_of_hasCompactSupport
    hSupport.mul_right
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hv x) h1 h2 h3
  simp only [Pi.neg_apply, mul_neg, integral_neg, neg_inj] at hIBP
  simpa only [u, u', w, v, mul_comm] using hIBP.symm

end Coelestis.QuantumFieldTheory
