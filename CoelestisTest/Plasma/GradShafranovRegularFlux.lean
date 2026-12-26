import Coelestis.Plasma.GradShafranovRegularFlux

/-! PL-11 · Tests for flux functions on regular connected levels. Witness: the circular
nested flux surfaces ψ(R, Z) = (R − 2)² + Z² on the annulus 0 < ψ < 1 around the axis
point (2, 0), with constant toroidal field function F = 1, pressure p = ψ and toroidal current
J_φ = R, satisfy every hypothesis of the headline. Known answer: at (5/2, 0), inside the
annulus, ψ_Z = 0 and ψ_R = 1, so the transverse hypothesis ψ_Z ≠ 0 of PL-39 fails there. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Set

/-- Circular poloidal flux about the point (R, Z) = (2, 0). -/
def gsCircleFlux (x : ℝ × ℝ) : ℝ := (x.1 - 2) * (x.1 - 2) + x.2 * x.2

theorem gsCircleFlux_hasFDerivAt (x : ℝ × ℝ) :
    HasFDerivAt gsCircleFlux
      (((x.1 - 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (x.1 - 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1 - 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const (2 : ℝ)
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  exact (h1.mul h1).add (h2.mul h2)

theorem gsCircleFlux_fderiv (x v : ℝ × ℝ) :
    fderiv ℝ gsCircleFlux x v = 2 * (x.1 - 2) * v.1 + 2 * x.2 * v.2 := by
  rw [(gsCircleFlux_hasFDerivAt x).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Known answer: at (5/2, 0) the flux lies in (0, 1), its Z-derivative vanishes and its
R-derivative is 1. -/
example : gsCircleFlux (5 / 2, 0) ∈ Ioo (0 : ℝ) 1 ∧
    fderiv ℝ gsCircleFlux (5 / 2, 0) (0, 1) = 0 ∧
    fderiv ℝ gsCircleFlux (5 / 2, 0) (1, 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gsCircleFlux, mem_Ioo]
    norm_num
  · rw [gsCircleFlux_fderiv]
    norm_num
  · rw [gsCircleFlux_fderiv]
    norm_num

/-- Non-vacuity: every hypothesis of the headline holds on the annulus of closed circular flux
surfaces, which contains points with ψ_Z = 0. -/
example : ∃ G P : ℝ → ℝ, ∀ x ∈ gsCircleFlux ⁻¹' Ioo 0 1,
    (fun _ : ℝ × ℝ => (1 : ℝ)) x = G (gsCircleFlux x) ∧ gsCircleFlux x = P (gsCircleFlux x) := by
  have hcont : Continuous gsCircleFlux := by
    unfold gsCircleFlux
    fun_prop
  have hsmooth : ContDiff ℝ 1 gsCircleFlux := by
    unfold gsCircleFlux
    fun_prop
  have hR : ∀ x ∈ gsCircleFlux ⁻¹' Ioo 0 1, 0 < x.1 := by
    intro x hx
    simp only [mem_preimage, mem_Ioo, gsCircleFlux] at hx
    nlinarith [mul_self_nonneg x.2, mul_self_nonneg (x.1 - 2)]
  refine gradShafranov_flux_functions_of_regular_static_balance (gsCircleFlux ⁻¹' Ioo 0 1)
    (isOpen_Ioo.preimage hcont) gsCircleFlux (fun _ => 1) gsCircleFlux (fun x => x.1) 1
    one_pos hR (fun x _ => hsmooth.contDiffAt) (fun x _ => differentiableAt_const _)
    (fun x _ => (gsCircleFlux_hasFDerivAt x).differentiableAt) ?_ ?_ ?_
  · intro x hx h
    have a : (0 : ℝ) = 2 * (x.1 - 2) * 1 + 2 * x.2 * 0 := by
      rw [← gsCircleFlux_fderiv x (1, 0), h, ContinuousLinearMap.zero_apply]
    have b : (0 : ℝ) = 2 * (x.1 - 2) * 0 + 2 * x.2 * 1 := by
      rw [← gsCircleFlux_fderiv x (0, 1), h, ContinuousLinearMap.zero_apply]
    have hx1 : x.1 = 2 := by linarith
    have hx2 : x.2 = 0 := by linarith
    simp only [mem_preimage, mem_Ioo, gsCircleFlux, hx1, hx2] at hx
    norm_num at hx
  · intro c
    by_cases hc : 0 < c ∧ c < 1
    · let γ : ℝ → ℝ × ℝ := fun θ => (2 + √c * Real.cos θ, √c * Real.sin θ)
      have hγ : Continuous γ := by fun_prop
      have hset : {x ∈ gsCircleFlux ⁻¹' Ioo 0 1 | gsCircleFlux x = c} = range γ := by
        ext x
        constructor
        · rintro ⟨-, hxc⟩
          let w : ℂ := ⟨x.1 - 2, x.2⟩
          have hw : ‖w‖ = √c := by
            rw [Complex.norm_def, Complex.normSq_mk, ← hxc]
            rfl
          refine ⟨Complex.arg w, Prod.ext ?_ ?_⟩
          · have h := Complex.norm_mul_cos_arg w
            rw [hw] at h
            change 2 + √c * Real.cos (Complex.arg w) = x.1
            rw [h]
            simp [w]
          · have h := Complex.norm_mul_sin_arg w
            rw [hw] at h
            change √c * Real.sin (Complex.arg w) = x.2
            rw [h]
        · rintro ⟨θ, rfl⟩
          have hval : gsCircleFlux (γ θ) = c := by
            have h1 := Real.sin_sq_add_cos_sq θ
            have h2 := Real.mul_self_sqrt hc.1.le
            simp only [gsCircleFlux, γ]
            linear_combination (√c * √c) * h1 + h2
          refine ⟨?_, hval⟩
          simp only [mem_preimage, hval, mem_Ioo]
          exact hc
      rw [hset]
      exact isPreconnected_range hγ
    · have hempty : {x ∈ gsCircleFlux ⁻¹' Ioo 0 1 | gsCircleFlux x = c} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hc ?_
        obtain ⟨hxD, hxc⟩ := hx
        rw [← hxc]
        exact hxD
      rw [hempty]
      exact isPreconnected_empty
  · intro x hx
    have hr := (hR x hx).ne'
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, neg_zero, zero_div,
      zero_mul, sub_zero, zero_sub]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · simp

end CoelestisTest.Plasma
