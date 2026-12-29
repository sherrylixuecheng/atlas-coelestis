import Coelestis.Microstructure.MullinsSekerkaSectoralResidual

/-!
# MK-12 · Sectoral Gibbs–Thomson variation on the whole reference sphere

In the one-sided quasistatic setting of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, the sectoral profile
is the restriction of the real part of the complex polynomial
`(X + iY)^(m+1)`. This representation defines the profile at the poles.
Its Cartesian Hessian trace vanishes, including in the outward normal
charts at both poles. The height and its curvature variation there
are zero, so the same exterior field has zero polar Gibbs–Thomson
first variation.

Combining this with the nonpolar radial charts gives zero first
variation at every point of the reference sphere. The reference
radius is frozen and the result is first order in the shape parameter.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- The ambient planar harmonic polynomial defining the sectoral mode. -/
noncomputable def mullinsSekerkaSectoralCartesian (m : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + (y : ℂ) * Complex.I) ^ (m + 1)).re

/-- Extend the nonpolar residual by using the ambient polynomial in a
polar tangent chart. The sign of the pole fixes the outward orientation. -/
noncomputable def mullinsSekerkaSectoralSphereResidual (m : ℕ) (Δ Γ R a b e : ℝ) : ℝ :=
  if 0 < 1 - a ^ 2 then
    mullinsSekerkaSectoralGibbsThomsonResidual m Δ Γ R a b e
  else
    mullinsSekerkaSectoralExteriorField m Δ Γ R e R a b -
      Γ * mullinsSekerkaRadialChartCurvature
        (fun x y => R + e * mullinsSekerkaSectoralCartesian m x (a * y))

/-- The Cartesian polynomial and the angular profile agree at each
spherical point, including the poles. -/
theorem mullinsSekerka_sectoral_cartesian_eq_angular (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ 1 - a ^ 2) :
    mullinsSekerkaSectoralCartesian m (Real.sqrt (1 - a ^ 2) * Real.cos b)
      (Real.sqrt (1 - a ^ 2) * Real.sin b) = mullinsSekerkaSectoral m a b := by
  let ρ := Real.sqrt (1 - a ^ 2)
  have hComplex :
      ((↑(ρ * Real.cos b) : ℂ) + (↑(ρ * Real.sin b) : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp ((b : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hExponent : ((m + 1 : ℕ) : ℂ) * ((b : ℂ) * Complex.I) =
      (↑(((m : ℝ) + 1) * b) : ℂ) * Complex.I := by
    push_cast
    ring
  have hPow : ρ ^ (m + 1) = (1 - a ^ 2) ^ (((m : ℝ) + 1) / 2) := by
    unfold ρ
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    push_cast
    congr 1
    ring
  change (((↑(ρ * Real.cos b) : ℂ) + (↑(ρ * Real.sin b) : ℂ) * Complex.I) ^ (m + 1)).re =
    mullinsSekerkaSectoral m a b
  rw [hComplex, mul_pow, ← Complex.exp_natCast_mul, hExponent, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, hPow]
  rfl

/-- The ambient polynomial is harmonic in its Cartesian coordinates. -/
theorem mullinsSekerka_sectoral_cartesian_harmonic (m : ℕ) (x y : ℝ) :
    iteratedDeriv 2 (fun t => mullinsSekerkaSectoralCartesian m t y) x +
      iteratedDeriv 2 (mullinsSekerkaSectoralCartesian m x) y = 0 := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let fx (t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  let fy (t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have hx (t : ℝ) : HasDerivAt fx 1 t := Complex.ofRealCLM.hasDerivAt.add_const _
  have hy (t : ℝ) : HasDerivAt fy Complex.I t := by
    simpa only [fy, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I |>.const_add (x : ℂ)
  have hSecond (f : ℝ → ℂ) (t : ℝ) (v : ℂ) (hf : ∀ s, HasDerivAt f v s) :
      iteratedDeriv 2 (fun s => (f s ^ (m + 1)).re) t =
        (((m + 1 : ℕ) : ℂ) * ((m : ℕ) : ℂ) * f t ^ (m - 1) * (v * v)).re := by
    have hd (s : ℝ) :
        deriv (fun r => (f r ^ (m + 1)).re) s =
          ((((m + 1 : ℕ) : ℂ) * f s ^ m) * v).re := by
      have hs := (hf s).pow (m + 1)
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hs
      have heq : ⇑Complex.reCLM ∘ (f ^ (m + 1)) = fun r => (f r ^ (m + 1)).re := by
        funext r
        simp only [Function.comp_apply, Complex.reCLM_apply, Pi.pow_apply]
      rw [heq] at hr
      simpa only [Complex.reCLM_apply, Nat.add_sub_cancel_right] using hr.deriv
    have hPow := ((hf t).pow m).const_mul (((m + 1 : ℕ) : ℂ)) |>.mul_const v
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hPow
    have heq : (⇑Complex.reCLM ∘ fun s => (((m + 1 : ℕ) : ℂ) * (f ^ m) s) * v) =
        fun s => ((((m + 1 : ℕ) : ℂ) * f s ^ m) * v).re := by
      funext s
      simp only [Function.comp_apply, Complex.reCLM_apply, Pi.pow_apply]
    rw [heq] at hRe
    have hRe' : deriv (fun s => ((((m + 1 : ℕ) : ℂ) * f s ^ m) * v).re) t =
        ((((m + 1 : ℕ) : ℂ) * ((m : ℂ) * f t ^ (m - 1) * v)) * v).re := by
      simpa only [Function.comp_apply, Complex.reCLM_apply, Pi.pow_apply] using hRe.deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext hd]
    rw [hRe']
    congr 1
    ring
  change iteratedDeriv 2 (fun t => (fx t ^ (m + 1)).re) x +
    iteratedDeriv 2 (fun t => (fy t ^ (m + 1)).re) y = 0
  rw [hSecond fx x 1 hx, hSecond fy y Complex.I hy,
    show fx x = z from rfl, show fy y = z from rfl, ← Complex.add_re]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hI]
  simp

/-- The one-sided exterior sectoral field satisfies first-order
Gibbs–Thomson at every point of the reference sphere. -/
theorem mullinsSekerka_sectoral_sphere_gibbs_thomson_first_variation
    (m : ℕ) (Δ Γ R a b : ℝ) (hm : 0 < m) (hR : 0 < R) (ha : 0 ≤ 1 - a ^ 2) :
    HasDerivAt (mullinsSekerkaSectoralSphereResidual m Δ Γ R a b) 0 0 := by
  change HasDerivAt (fun e => mullinsSekerkaSectoralSphereResidual m Δ Γ R a b e) 0 0
  by_cases hNonpolar : 0 < 1 - a ^ 2
  · simpa only [mullinsSekerkaSectoralSphereResidual, ite_eq_left hNonpolar] using
      mullinsSekerka_sectoral_gibbs_thomson_first_variation m Δ Γ R a b hm hR hNonpolar
  · have haSq : a ^ 2 = 1 := by linarith
    let H := fun x y => mullinsSekerkaSectoralCartesian m x (a * y)
    have hY0 : mullinsSekerkaSectoral m a b = 0 := by
      rw [← mullinsSekerka_sectoral_cartesian_eq_angular m a b ha, haSq]
      simp [mullinsSekerkaSectoralCartesian]
    have hH0 : H 0 0 = 0 := by simp [H, mullinsSekerkaSectoralCartesian]
    have hSmooth : ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) := by
      change ContDiffAt ℝ 2 (Complex.reCLM ∘ fun w : ℝ × ℝ =>
        (Complex.ofRealCLM w.1 + Complex.ofRealCLM (a * w.2) * Complex.I) ^ (m + 1)) (0, 0)
      exact Complex.reCLM.contDiff.contDiffAt.comp (0, 0) (by fun_prop)
    have hHarm := mullinsSekerka_sectoral_cartesian_harmonic m 0 0
    have hLine : iteratedDeriv 2 (H 0) 0 =
        iteratedDeriv 2 (mullinsSekerkaSectoralCartesian m 0) 0 := by
      let f := mullinsSekerkaSectoralCartesian m 0
      have hf : ContDiffAt ℝ 2 f 0 := by
        change ContDiffAt ℝ 2 (Complex.reCLM ∘ fun y : ℝ =>
          (Complex.ofRealCLM 0 + Complex.ofRealCLM y * Complex.I) ^ (m + 1)) 0
        exact Complex.reCLM.contDiff.contDiffAt.comp 0 (by fun_prop)
      have hInner : ContDiffAt ℝ 2 (fun t : ℝ => a * t) 0 := by fun_prop
      have hfComp : ContDiffAt ℝ 2 f ((fun t : ℝ => a * t) 0) := by simpa using hf
      have hda : deriv (fun t : ℝ => a * t) 0 = a := by simp
      have hdda : iteratedDeriv 2 (fun t : ℝ => a * t) 0 = 0 := by
        change iteratedDeriv 2 (fun t : ℝ => a * id t) 0 = 0
        rw [iteratedDeriv_const_mul_field]
        simp [iteratedDeriv_id]
      change iteratedDeriv 2 (f ∘ fun t : ℝ => a * t) 0 = iteratedDeriv 2 f 0
      rw [iteratedDeriv_comp_two hfComp hInner, hda, hdda, haSq]
      simp
    have hShape : iteratedDeriv 2 (fun t => H t 0) 0 + iteratedDeriv 2 (H 0) 0 = 0 := by
      rw [hLine]
      simpa [H] using hHarm
    let κ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * H x y)
    have hCurv : HasDerivAt κ 0 0 := by
      apply (mullinsSekerka_radial_chart_curvature_deriv R H hR hSmooth).congr_deriv
      have hNumerator : -(2 * H 0 0 + iteratedDeriv 2 (fun t => H t 0) 0 +
          iteratedDeriv 2 (H 0) 0) = 0 := by
        rw [hH0]
        linear_combination -hShape
      rw [hNumerator]
      simp
    have hField (e : ℝ) : mullinsSekerkaSectoralExteriorField m Δ Γ R e R a b =
        mullinsSekerkaRadialField Δ Γ R R := by
      unfold mullinsSekerkaSectoralExteriorField
      simp [hY0]
    have hResidual := (hasDerivAt_const (0 : ℝ) (mullinsSekerkaRadialField Δ Γ R R)).fun_sub
      (hCurv.const_mul Γ)
    simpa only [mullinsSekerkaSectoralSphereResidual, ite_eq_right hNonpolar, hField, κ, H,
      mul_zero, sub_zero] using hResidual

end Coelestis.Microstructure
