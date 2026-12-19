import Mathlib

/-!
# SP-13 · Exponential-covariance dephasing from accumulated random phase

For a centered stationary modulation, use Fubini to compute the variance of
the integrated frequency from its covariance over the observation rectangle.
If the integrated phase is Gaussian, its characteristic function gives the
exact dephasing envelope. Gaussianity of the path integral is explicit here;
the result does not identify linear optical response with a dipole spectrum.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace Coelestis.Spectroscopy

/-- Accumulated frequency modulation in a sample path over a positive-time window. -/
noncomputable def kuboRandomPhase {Ξ : Type*} (X : Ξ → ℝ → ℝ) (t : ℝ) (ξ : Ξ) : ℝ :=
  ∫ u in Icc 0 t, X ξ u

/-- The exponential covariance integrated over the full observation rectangle. -/
theorem kubo_covariance_rectangle (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    (∫ u in Icc 0 t, ∫ v in Icc 0 t, Δ ^ 2 * Real.exp (-|v - u| / τ)) =
      2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1)) := by
  have hInner (u : ℝ) (hu : u ∈ Icc 0 t) :
      (∫ v in Icc 0 t, Δ ^ 2 * Real.exp (-|v - u| / τ)) =
        Δ ^ 2 * τ * (2 - Real.exp (-u / τ) - Real.exp (-(t - u) / τ)) := by
    let f (v : ℝ) := Δ ^ 2 * Real.exp (-|v - u| / τ)
    let F (v : ℝ) := Δ ^ 2 * τ * Real.exp ((v - u) / τ)
    let G (v : ℝ) := -(Δ ^ 2 * τ) * Real.exp (-(v - u) / τ)
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hF (v : ℝ) : HasDerivAt F (Δ ^ 2 * Real.exp ((v - u) / τ)) v := by
      apply (((((hasDerivAt_id v).sub_const u).div_const τ).exp).const_mul _).congr_deriv
      simp only [id_eq]
      field_simp [hτ.ne']
    have hG (v : ℝ) : HasDerivAt G (Δ ^ 2 * Real.exp (-(v - u) / τ)) v := by
      apply ((((((hasDerivAt_id v).sub_const u).neg).div_const τ).exp).const_mul _).congr_deriv
      simp only [Pi.neg_apply, id_eq]
      field_simp [hτ.ne']
      <;> ring
    change (∫ v in Icc 0 t, f v) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u t)]
    have e₁ : (∫ v in 0..u, f v) = F u - F 0 := by
      calc
        _ = ∫ v in 0..u, Δ ^ 2 * Real.exp ((v - u) / τ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hu.1]
          intro v hv
          simp only [f, abs_of_nonpos (sub_nonpos.mpr hv.2), neg_neg]
        _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
          (by dsimp [F]; fun_prop) (fun v _ => hF v)
          ((by fun_prop : Continuous (fun v : ℝ => Δ ^ 2 * Real.exp ((v - u) / τ))).intervalIntegrable 0 u)
    have e₂ : (∫ v in u..t, f v) = G t - G u := by
      calc
        _ = ∫ v in u..t, Δ ^ 2 * Real.exp (-(v - u) / τ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hu.2]
          intro v hv
          simp only [f, abs_of_nonneg (sub_nonneg.mpr hv.1)]
        _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
          (by dsimp [G]; fun_prop) (fun v _ => hG v)
          ((by fun_prop : Continuous (fun v : ℝ => Δ ^ 2 * Real.exp (-(v - u) / τ))).intervalIntegrable u t)
    rw [e₁, e₂]
    simp only [F, G, sub_self, zero_sub, neg_zero, zero_div, Real.exp_zero, mul_one]
    ring
  let H (u : ℝ) := Δ ^ 2 * τ *
    (2 * u + τ * Real.exp (-u / τ) - τ * Real.exp (-(t - u) / τ))
  have hH (u : ℝ) : HasDerivAt H
      (Δ ^ 2 * τ * (2 - Real.exp (-u / τ) - Real.exp (-(t - u) / τ))) u := by
    apply (((((hasDerivAt_id u).const_mul 2).add
      ((((hasDerivAt_id u).neg.div_const τ).exp).const_mul τ)).sub
      (((((hasDerivAt_id u).const_sub t).neg.div_const τ).exp).const_mul τ)).const_mul _).congr_deriv
    simp only [Pi.neg_apply, id_eq]
    field_simp [hτ.ne']
    <;> ring
  calc
    _ = ∫ u in Icc 0 t, Δ ^ 2 * τ * (2 - Real.exp (-u / τ) - Real.exp (-(t - u) / τ)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      exact hInner
    _ = H t - H 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (by dsimp [H]; fun_prop) (fun u _ => hH u)
        ((by fun_prop : Continuous (fun u : ℝ =>
          Δ ^ 2 * τ * (2 - Real.exp (-u / τ) - Real.exp (-(t - u) / τ)))).intervalIntegrable 0 t)
    _ = _ := by
      simp only [H, sub_self, sub_zero, neg_zero, zero_div, Real.exp_zero, mul_zero, mul_one]
      field_simp [hτ.ne']
      <;> ring

/-- The expected random phase factor has the Kubo envelope. The Gaussian
hypothesis specifies the law family of the accumulated phase. Its mean and
variance are calculated from the frequency process. -/
theorem kubo_random_phase_dephasing {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] (X : Ξ → ℝ → ℝ)
    (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hGauss : HasGaussianLaw (kuboRandomPhase X t) P)
    (hFirst : Integrable (fun p : Ξ × ℝ => X p.1 p.2)
      (P.prod (volume.restrict (Icc 0 t))))
    (hPair : Integrable (fun p : Ξ × (ℝ × ℝ) => X p.1 p.2.1 * X p.1 p.2.2)
      (P.prod ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)))))
    (hCenter : ∀ u, (∫ ξ, X ξ u ∂P) = 0)
    (hCov : ∀ u v, (∫ ξ, X ξ u * X ξ v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    (∫ ξ, Complex.exp (Complex.I * (kuboRandomPhase X t ξ : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1))) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let Y := kuboRandomPhase X t
  have hMean : (∫ ξ, Y ξ ∂P) = 0 := by
    change (∫ ξ, ∫ u, X ξ u ∂μ ∂P) = 0
    rw [integral_integral_swap (f := X) hFirst]
    simp only [hCenter, integral_zero]
  have hSquare (ξ : Ξ) : Y ξ ^ 2 = ∫ p, X ξ p.1 * X ξ p.2 ∂(μ.prod μ) := by
    rw [integral_prod_mul, pow_two] <;> rfl
  have hVar : Var[Y; P] = 2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1)) := by
    rw [variance_eq_integral hGauss.aemeasurable, hMean]
    simp only [sub_zero]
    change (∫ ξ, Y ξ ^ 2 ∂P) = _
    simp_rw [hSquare]
    rw [integral_integral_swap (f := fun ξ (p : ℝ × ℝ) => X ξ p.1 * X ξ p.2) hPair]
    simp only [hCov]
    have hInt : Integrable (fun p : ℝ × ℝ => Δ ^ 2 * Real.exp (-|p.2 - p.1| / τ))
        (μ.prod μ) := by
      refine hPair.integral_prod_right.congr ?_
      filter_upwards with p
      exact hCov p.1 p.2
    rw [integral_prod _ hInt]
    exact kubo_covariance_rectangle Δ hτ ht
  have hLaw : HasLaw Y (gaussianReal (∫ ξ, Y ξ ∂P) (Var[Y; P]).toNNReal) P :=
    ⟨hGauss.aemeasurable, hGauss.map_eq_gaussianReal⟩
  change complexMGF Y P Complex.I = _
  rw [complexMGF_gaussianReal hLaw, hMean, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.I_sq,
    Real.coe_toNNReal', max_eq_left (variance_nonneg Y P)]
  rw [hVar]
  push_cast
  ring

end Coelestis.Spectroscopy
