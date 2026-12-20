import CoelestisStatements.Plasma.LorentzianKineticVolterra

/-!
# PL-08 · Damped charge density for an equilibrium-shaped perturbation

The explicit Lorentzian memory law is solved on the positive time axis.
An integrating factor removes the exponential kernel, and integration by
parts expresses the remaining memory through a repeated primitive. The
rescaled equation is an oscillator, whose zero-data difference from the
cosine solution vanishes by two first-order integrating factors. The
kinetic specialization uses initial velocity data proportional to the
normalized Lorentzian. General initial perturbations and well-posedness
are separate problems.
-/

set_option autoImplicit false

open MeasureTheory Set Coelestis.Elasticity

namespace Coelestis.Plasma

/-- The complex Lorentzian Volterra equation with exponentially streaming
initial data has the exact damped cosine response for nonnegative times. -/
theorem lorentzian_volterra_density (ρ : ℝ → ℂ) (a ω : ℝ) (C : ℂ)
    (hCont : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ t : ℝ, 0 ≤ t →
      ρ t = (Real.exp (-a * t) : ℂ) * C +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-a * (t - s)) : ℂ) * ρ s)
    (t : ℝ) (ht : 0 ≤ t) :
    ρ t = (Real.exp (-a * t) : ℂ) * C * (Real.cos (ω * t) : ℂ) := by
  let F : ℝ → ℂ := fun s => (Real.exp (a * s) : ℂ) * ρ s
  let J : ℝ → ℂ := fun s => ∫ r in (0 : ℝ)..s, F r
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul hCont
  have hJ (s : ℝ) : HasDerivAt J (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hJcont : Continuous J := continuous_iff_continuousAt.mpr
    (fun s => (hJ s).continuousAt)
  have hJzero : J 0 = 0 := by simp [J]
  have hMemory (u : ℝ) :
      (∫ s in (0 : ℝ)..u, ((u - s : ℝ) : ℂ) * F s) =
        ∫ s in (0 : ℝ)..u, J s := by
    have hAffine (s : ℝ) :
        HasDerivAt (fun r : ℝ => ((u - r : ℝ) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_id' s).const_sub u).ofReal_comp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun s _ => (hAffine s).continuousAt.continuousWithinAt)
      hJcont.continuousOn (fun s _ => hAffine s) (fun s _ => hJ s)
      (continuous_const.intervalIntegrable (a := (0 : ℝ)) (b := u))
      (hF.intervalIntegrable 0 u)
    rw [intervalIntegral.integral_const_mul] at h
    simpa [hJzero] using h
  have hRescaled (u : ℝ) (hu : 0 ≤ u) :
      F u = C - (ω : ℂ) ^ 2 * (∫ s in (0 : ℝ)..u, J s) := by
    have h := congrArg (fun z : ℂ => (Real.exp (a * u) : ℂ) * z) (hLaw u hu)
    change F u = _ at h
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a * u + -a * u = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul,
      ← intervalIntegral.integral_const_mul] at h
    have hScale (s : ℝ) :
        (Real.exp (a * u) : ℂ) * ((-(ω : ℂ) ^ 2) * ((u - s : ℝ) : ℂ) *
          (Real.exp (-a * (u - s)) : ℂ) * ρ s) =
        (-(ω : ℂ) ^ 2) * (((u - s : ℝ) : ℂ) * F s) := by
      have hExp : (Real.exp (a * u) : ℂ) * (Real.exp (-a * (u - s)) : ℂ) =
          (Real.exp (a * s) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, show a * u + -a * (u - s) = a * s by ring]
      unfold F
      rw [← hExp]
      ring
    simp_rw [hScale, intervalIntegral.integral_const_mul, hMemory] at h
    simpa only [neg_mul, sub_eq_add_neg] using h
  have hFzero : F 0 = C := by simpa using hRescaled 0 le_rfl
  let D : ℝ → ℂ := fun s => F s - C * (Real.cos (ω * s) : ℂ)
  let P : ℝ → ℂ := fun s => -(ω : ℂ) ^ 2 * J s +
    C * ((Real.sin (ω * s) : ℂ) * ω)
  have hArg (s : ℝ) : HasDerivAt (fun r => ω * r) ω s := by
    simpa using (hasDerivAt_id' s).const_mul ω
  have hP (s : ℝ) : HasDerivAt P (-(ω : ℂ) ^ 2 * D s) s := by
    convert ((hJ s).const_mul (-(ω : ℂ) ^ 2)).add
      ((((hArg s).sin.ofReal_comp).mul_const (ω : ℂ)).const_mul C) using 1
    simp only [Complex.ofReal_mul, D]
    ring
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt D (P s) (Ici s) s := by
    have hPrim : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, J r) (J s) s :=
      intervalIntegral.integral_hasDerivAt_right (hJcont.intervalIntegrable _ _)
        hJcont.aestronglyMeasurable.stronglyMeasurableAtFilter hJcont.continuousAt
    have hLocal : HasDerivWithinAt F (-(ω : ℂ) ^ 2 * J s) (Ici s) s := by
      have hRaw := ((hPrim.const_mul ((ω : ℂ) ^ 2)).const_sub C).hasDerivWithinAt (s := Ici s)
      convert hRaw.congr_of_mem (fun u hu => hRescaled u (hs.trans hu))
        (show s ∈ Ici s from Set.mem_Ici.mpr le_rfl) using 1
      ring
    convert hLocal.sub (((hArg s).cos.ofReal_comp).const_mul C).hasDerivWithinAt using 1
    simp only [P, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hDzero : D 0 = 0 := by simp [D, hFzero]
  have hPzero : P 0 = 0 := by simp [P, hJzero]
  have hDcont : Continuous D := hF.sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  have hZero (b : ℂ) (hb : b ^ 2 = -(ω : ℂ) ^ 2) : P t + b * D t = 0 := by
    let Z : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ)) * (P s + b * D s)
    have hZ (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt Z 0 (Ici s) s := by
      have hExp : HasDerivAt (fun r : ℝ => Complex.exp (-b * (r : ℂ)))
          (Complex.exp (-b * (s : ℂ)) * (-b)) s := by
        simpa using ((((hasDerivAt_id' s).ofReal_comp).const_mul (-b)).cexp)
      refine (hExp.hasDerivWithinAt.mul ((hP s).hasDerivWithinAt.add
        ((hD s hs).const_mul b))).congr_deriv ?_
      dsimp
      rw [← hb]
      ring
    have hZcont : Continuous Z :=
      (by fun_prop : Continuous (fun s : ℝ => Complex.exp (-b * (s : ℂ)))).mul
        ((continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt).add
          (continuous_const.mul hDcont))
    have hz := constant_of_has_deriv_right_zero (a := 0) (b := t) hZcont.continuousOn
      (fun s hs => hZ s hs.1) t ⟨ht, le_rfl⟩
    have hz0 : Z 0 = 0 := by simp [Z, hDzero, hPzero]
    rw [hz0] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  let b : ℂ := Complex.I * ω
  have hb : b ^ 2 = -(ω : ℂ) ^ 2 := by
    rw [show b ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 by unfold b; ring, Complex.I_sq]
    ring
  have hp := hZero b hb
  have hm := hZero (-b) (by simpa using hb)
  have hbd : b * D t = 0 := by linear_combination (hp - hm) / 2
  have hbn : b ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have heq : F t = C * (Real.cos (ω * t) : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hbd).resolve_left hbn)
  have h := congrArg (fun z : ℂ => (Real.exp (-a * t) : ℂ) * z) heq
  simpa only [F, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -a * t + a * t = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul] using h

/-- The kinetic equation with initial perturbation proportional to the
Lorentzian gives the exact positive-time density and its exponential envelope. -/
theorem lorentzian_kinetic_density_damping (f : ℝ → ℝ → ℂ) (w k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hk : k ≠ 0) (hω : ω ≠ 0)
    (hInitial : ∀ v : ℝ, f 0 v = pnLorentzianSlope w v * C)
    (hρ : Continuous (fun s : ℝ => ∫ v : ℝ, f s v))
    (hODE : ∀ v s : ℝ, 0 ≤ s →
      HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s)
    (hFree : ∀ t : ℝ, 0 ≤ t → Integrable (fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f 0 v))
    (hMixed : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * k * ((t - p.1 : ℝ) : ℂ)) * (p.2 : ℂ)) *
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ v : ℝ, f p.1 v) *
          lorentzianEquilibriumDerivative w p.2))
      ((volume.restrict (uIoc 0 t)).prod volume))
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ, f t v) =
      (Real.exp (-(w * |k|) * t) : ℂ) * C * (Real.cos (ω * t) : ℂ) ∧
    ‖∫ v : ℝ, f t v‖ ≤ Real.exp (-(w * |k|) * t) * ‖C‖ := by
  have hLaw (u : ℝ) (hu : 0 ≤ u) := lorentzian_kinetic_volterra f w k ω u hw hk hu hρ
    (fun v s hs => hODE v s (by rw [uIcc_of_le hu] at hs; exact hs.1))
    (hFree u hu) (hMixed u hu)
  have hStream (u : ℝ) (hu : 0 ≤ u) :
      lorentzianFreeDensity (f 0) k u = (Real.exp (-(w * |k|) * u) : ℂ) * C := by
    unfold lorentzianFreeDensity
    simp_rw [hInitial, ← mul_assoc]
    rw [MeasureTheory.integral_mul_const, lorentzian_streaming_transform w k u hw hu]
  have hEq := lorentzian_volterra_density (fun s : ℝ => ∫ v : ℝ, f s v)
    (w * |k|) ω C hρ hω (fun u hu => by rw [← hStream u hu]; exact hLaw u hu) t ht
  refine ⟨hEq, ?_⟩
  rw [hEq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

end Coelestis.Plasma
