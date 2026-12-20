import Coelestis.Plasma.LorentzianForcedResponse

/-!
# PL-08 · Solvability of the Lorentzian density equation

For a continuous forcing, the retarded Volterra equation with kernel
`-ω² u exp(-a u)` has a continuous solution and determines it uniquely
on nonnegative times. This includes zero coupling. The kinetic model at
positive width and nonzero wave number has `a = w |k|`.
After multiplication by `exp(a t)`, two first-order integrating factors
construct the zero-initial-data solution of the forced oscillator for the
double primitive of the scaled density. The existing sine resolvent gives
uniqueness. Existence of the underlying kinetic distribution is separate.

Catalogue parent PL-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.Plasma

private noncomputable def forcedMode (c : ℂ) (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (c * (t : ℂ)) *
    ∫ s in (0 : ℝ)..t, Complex.exp (-c * (s : ℂ)) * G s

private theorem forcedMode_hasDerivAt (c : ℂ) (G : ℝ → ℂ) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (forcedMode c G) (c * forcedMode c G t + G t) t := by
  let H : ℝ → ℂ := fun s => Complex.exp (-c * (s : ℂ)) * G s
  have hH : Continuous H := (by fun_prop : Continuous (fun s : ℝ =>
    Complex.exp (-c * (s : ℂ)))).mul hG
  have hI := intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
    hH.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hExp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
      (Complex.exp (c * (t : ℂ)) * c) t := by
    have h : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul c)
    exact h.cexp
  apply (hExp.mul hI).congr_deriv
  have hCancel : Complex.exp (c * (t : ℂ)) * Complex.exp (-c * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show c * (t : ℂ) + -c * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  dsimp only [H, forcedMode]
  rw [← mul_assoc (Complex.exp (c * (t : ℂ))) _ (G t), hCancel, one_mul]
  ring

theorem lorentzian_volterra_solvability (g : ℝ → ℂ) (a ω : ℝ) (hg : Continuous g) :
    ∃ ρ : ℝ → ℂ, Continuous ρ ∧
      (∀ t : ℝ, 0 ≤ t → ρ t = g t +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ)^2) * ((t-s : ℝ) : ℂ) *
          (Real.exp (-a*(t-s)) : ℂ) * ρ s) ∧
      (∀ σ : ℝ → ℂ, Continuous σ →
        (∀ t : ℝ, 0 ≤ t → σ t = g t +
          ∫ s in (0 : ℝ)..t, (-(ω : ℂ)^2) * ((t-s : ℝ) : ℂ) *
            (Real.exp (-a*(t-s)) : ℂ) * σ s) → EqOn σ ρ (Ici 0)) := by
  let e : ℂ := ω
  let c := Complex.I * e
  let G : ℝ → ℂ := fun s => (Real.exp (a*s) : ℂ) * g s
  have hG : Continuous G := (by fun_prop : Continuous (fun s : ℝ =>
    (Real.exp (a*s) : ℂ))).mul hg
  let P := forcedMode c G
  have hP (s : ℝ) : HasDerivAt P (c * P s + G s) s := forcedMode_hasDerivAt c G hG s
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  let Q := forcedMode (-c) P
  let J : ℝ → ℂ := fun s => P s - c * Q s
  have hQ (s : ℝ) : HasDerivAt Q (J s) s := by
    simpa only [J, neg_mul, add_comm, sub_eq_add_neg] using forcedMode_hasDerivAt (-c) P hPc s
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun s => (hQ s).continuousAt
  let F : ℝ → ℂ := fun s => G s - e^2 * Q s
  have hc : c ^ 2 = -e ^ 2 := by
    rw [show c = Complex.I * e from rfl, mul_pow, Complex.I_sq, neg_one_mul]
  have hJ (s : ℝ) : HasDerivAt J (F s) s := by
    apply ((hP s).sub ((hQ s).const_mul c)).congr_deriv
    change c * P s + G s - c * (P s - c * Q s) = G s - e^2 * Q s
    calc
      _ = G s + c^2 * Q s := by ring
      _ = _ := by rw [hc, neg_mul, sub_eq_add_neg]
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt
  have hFc : Continuous F := hG.sub (continuous_const.mul hQc)
  have hQ₀ : Q 0 = 0 := by simp [Q, forcedMode]
  have hJ₀ : J 0 = 0 := by simp [J, P, hQ₀, forcedMode]
  let ρ : ℝ → ℂ := fun s => (Real.exp (-a*s) : ℂ) * F s
  have hρ : Continuous ρ := (by fun_prop : Continuous (fun s : ℝ =>
    (Real.exp (-a*s) : ℂ))).mul hFc
  have hEq (t : ℝ) (_ht : 0 ≤ t) : ρ t = g t +
      ∫ s in (0 : ℝ)..t, (-e^2) * ((t-s : ℝ) : ℂ) *
        (Real.exp (-a*(t-s)) : ℂ) * ρ s := by
    have hlin (s : ℝ) : HasDerivAt (fun r : ℝ => ((t-r : ℝ) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_id' s).const_sub t).ofReal_comp
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun s _ => (hlin s).continuousAt.continuousWithinAt) hJc.continuousOn
      (fun s _ => hlin s) (fun s _ => hJ s)
      (continuous_const.intervalIntegrable (a := (0 : ℝ)) (b := t))
      (hFc.intervalIntegrable 0 t)
    have hm : (∫ s in (0 : ℝ)..t, ((t-s : ℝ) : ℂ) * F s) = Q t := by
      have hQint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hQ s) (hJc.intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul, hQint] at hparts
      simpa [hJ₀, hQ₀] using hparts
    have hMemory :
        (∫ s in (0 : ℝ)..t, (-e^2) * ((t-s : ℝ) : ℂ) *
          (Real.exp (-a*(t-s)) : ℂ) * ρ s) = (Real.exp (-a*t) : ℂ) * (-e^2) * Q t := by
      rw [← hm, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      have hWeight : (Real.exp (-a*(t-s)) : ℂ) * (Real.exp (-a*s) : ℂ) =
          (Real.exp (-a*t) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, show -a*(t-s) + -a*s = -a*t by ring]
      dsimp only [ρ]
      calc
        _ = (-e^2) * ((t-s : ℝ) : ℂ) *
            ((Real.exp (-a*(t-s)) : ℂ) * (Real.exp (-a*s) : ℂ)) * F s := by ring
        _ = _ := by rw [hWeight]; ring
    have hWeight : (Real.exp (-a*t) : ℂ) * (Real.exp (a*t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -a*t + a*t = 0 by ring]
      simp
    rw [hMemory]
    dsimp only [ρ, F, G]
    rw [mul_sub, ← mul_assoc _ _ (g t), hWeight, one_mul]
    ring
  refine ⟨ρ, hρ, hEq, ?_⟩
  intro σ hσ hσEq t ht
  exact (lorentzian_forced_response σ g a ω hσ hg hσEq t ht).trans
    (lorentzian_forced_response ρ g a ω hρ hg hEq t ht).symm

end Coelestis.Plasma
