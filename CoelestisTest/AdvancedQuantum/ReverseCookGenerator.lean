import Coelestis.AdvancedQuantum.ReverseCookGenerator

section

open Coelestis.AdvancedQuantum


open Filter MeasureTheory Set

/-- Free evolution compared with itself has a constant reverse orbit. -/
example (y : ℂ) : Cauchy (Filter.map (fun _ : ℝ => y) atTop) := by
  apply reverseCook_cauchy (fun _ => LinearIsometryEquiv.refl ℂ ℂ) y
    (fun _ => 0) 0 2
  · norm_num
  · exact aestronglyMeasurable_const
  · intro t _
    exact hasDerivAt_const t y
  · simp

end

/-! Known-answer checks for `ReverseCookGenerator`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example (y : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (reverseCookComparison (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
      (fun _ => LinearIsometryEquiv.refl ℂ ℂ) s).symm y) 0 t := by
  simpa using reverseCook_generator_derivative (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) 0 0 y t
    (by simpa using hasDerivAt_const t ((LinearIsometryEquiv.refl ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap))
    (by simpa using hasDerivAt_const t y)

/-! ### QA-66: rotating isometric families

On `E = ℂ`, `rot θ` multiplies by `exp(iθ)`. The free family `T s = rot s` has skew-adjoint
generator `H₀ = i` (the factor `-i` is absorbed). With interaction `V = i`, `U s = rot (-2s)`
solves `U' = -(H₀ + V) U`; with `V = 0`, `U s = rot (-s)` and the comparison dynamics is the
identity, so completeness holds on all of `ℂ`. -/

open Filter Set

private noncomputable def rot (θ : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ :=
  ⟨LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _),
    fun x => by simp [Complex.norm_exp_ofReal_mul_I]⟩

private lemma rot_apply (θ : ℝ) (y : ℂ) : rot θ y = Complex.exp (θ * Complex.I) * y := rfl

private lemma exp_rot_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((c * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact (h1.ofReal_comp.mul_const Complex.I).cexp

private lemma rot_orbit_hasDerivAt (c t : ℝ) (y : ℂ) :
    HasDerivAt (fun s : ℝ => rot (c * s) y)
      (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) * y) t :=
  (exp_rot_hasDerivAt c t).mul_const y

private lemma rot_family_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun s : ℝ => (rot (c * s)).toContinuousLinearEquiv.toContinuousLinearMap)
      ((rot (c * t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((c : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ)) t := by
  have h := (exp_rot_hasDerivAt c t).smul_const (ContinuousLinearMap.id ℂ ℂ)
  convert h using 1
  · funext s
    ext
    simp [rot_apply]
  · ext
    simp [rot_apply]
    ring

/-- Non-vacuity of `reverseCook_generator_derivative` with `H₀ = i` and non-zero `V = i`. -/
example (y : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (reverseCookComparison (fun s => rot (1 * s))
        (fun s => rot (-2 * s)) s).symm y)
      (-(rot (1 * t) (((((1 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ)
        (rot (-2 * t) y)))) t :=
  reverseCook_generator_derivative (fun s => rot (1 * s)) (fun s => rot (-2 * s))
    ((((1 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ)
    ((((1 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ) y t
    (rot_family_hasDerivAt 1 t)
    (by
      convert rot_orbit_hasDerivAt (-2) t y using 1
      simp [rot_apply]
      ring)

/-- Completeness for the rotating free family with `V = 0`: the forward wave operator is the
identity and its range is all of `ℂ`. -/
example : Set.range ((LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry) = (Set.univ : Set ℂ) := by
  refine reverseCook_complete_of_interaction_decay (fun s => rot (1 * s))
    (fun s => rot (-1 * s)) ((((1 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ) 0
    (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry (fun t => rot_family_hasDerivAt 1 t)
    (fun y t => ?_) (fun y => ?_) (D := univ) (S := univ) (by simp) (by simp)
    (fun y _ => ⟨0, 2, by norm_num, fun t _ => by simp⟩)
  · convert rot_orbit_hasDerivAt (-1) t y using 1
    simp [rot_apply]
    ring
  · have hId : (fun t => reverseCookComparison (fun s => rot (1 * s))
        (fun s => rot (-1 * s)) t y) = fun _ => y := by
      funext t
      change (rot (-1 * t)).symm ((rot (1 * t)).symm y) = y
      rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.symm_apply_eq, rot_apply,
        rot_apply, ← mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
      simp
    rw [hId]
    exact tendsto_const_nhds

end Coelestis.AdvancedQuantum
