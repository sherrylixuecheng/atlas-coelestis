import Coelestis.Spectroscopy.KuboRandomPhase
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# SP-13 · Gaussian phase from limits of finite process samples

Finite weighted observations of a Gaussian process have Gaussian laws.
For almost-sure convergence dominated by one square-integrable envelope,
the means, second moments and characteristic functions converge. The
limit characteristic function therefore identifies a Gaussian law,
including zero variance. When quadrature converges to the accumulated
phase, this removes the Gaussian phase assumption from the exponential
Kubo dephasing calculation. Optical response is outside this result.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory RealInnerProductSpace

/-- A dominated almost-sure limit of real Gaussian variables is Gaussian. -/
theorem gaussian_law_of_dominated_ae_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (W M : Ω → ℝ)
    (hY : ∀ n, HasGaussianLaw (Y n) P) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖Y n ω‖ ≤ ‖M ω‖)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (W ω))) :
    HasGaussianLaw W P := by
  have hYm (n : ℕ) := (hY n).aemeasurable.aestronglyMeasurable
  have hWm : AEStronglyMeasurable W P := aestronglyMeasurable_of_tendsto_ae atTop hYm hlim
  have hWbound : ∀ᵐ ω ∂P, ‖W ω‖ ≤ ‖M ω‖ := by
    filter_upwards [hlim, hbound] with ω hω hm
    exact le_of_tendsto hω.norm (Eventually.of_forall hm)
  have hWlp : MemLp W 2 P := hM.of_le hWm hWbound
  have hMean : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ ω, W ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω => ‖M ω‖) hYm
      ((hM.integrable (by norm_num)).norm) (fun n => hbound.mono fun ω h => h n) hlim
  have hSquare : Tendsto (fun n => ∫ ω, (Y n ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (W ω) ^ 2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => (M ω) ^ 2)
      (fun n => (hYm n).pow 2) hM.integrable_sq
    · intro n
      filter_upwards [hbound] with ω hω
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hω n) 2
      simpa only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs] using hb
    · exact hlim.mono fun _ h => h.pow 2
  have hVar : Tendsto (fun n => Var[Y n; P]) atTop (𝓝 Var[W; P]) := by
    rw [variance_eq_sub hWlp]
    have he (n : ℕ) : Var[Y n; P] =
        (∫ ω, (Y n ω) ^ 2 ∂P) - (∫ ω, Y n ω ∂P) ^ 2 :=
      variance_eq_sub (hY n).memLp_two
    simp_rw [he]
    exact hSquare.sub (hMean.pow 2)
  apply (hasGaussianLaw_iff_charFun_map_eq hWm.aemeasurable).2
  intro t
  have hChar (U : Ω → ℝ) (hU : AEMeasurable U P) :
      charFun (P.map U) t = ∫ ω, Complex.exp ((t : ℂ) * (U ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hU (by fun_prop)]
  have hDirect : Tendsto (fun n => charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map W) t)) := by
    rw [hChar W hWm.aemeasurable]
    have he (n : ℕ) := hChar (Y n) (hYm n).aemeasurable
    simp_rw [he]
    let phase (u : ℝ) := Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)
    have hPhase : Continuous phase := by unfold phase; fun_prop
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => hPhase.comp_aestronglyMeasurable (hYm n)) (integrable_const 1)
    · intro n
      refine Eventually.of_forall fun ω => ?_
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    · exact hlim.mono fun ω hω => (hPhase.continuousAt.tendsto).comp hω
  have hParam : Tendsto (fun n => charFun (P.map (Y n)) t) atTop
      (𝓝 (Complex.exp (((∫ ω, t * W ω ∂P) : ℝ) * Complex.I -
        ProbabilityTheory.variance (fun ω => t * W ω) P / 2))) := by
    have he (n : ℕ) := (hY n).charFun_map_eq t
    simp_rw [he, Real.inner_apply, integral_const_mul, variance_const_mul]
    have hM₁ := hMean.const_mul t
    have hV₁ := hVar.const_mul (t ^ 2)
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((hM₁.ofReal.mul_const Complex.I).sub (hV₁.ofReal.div_const 2))
  simpa only [Real.inner_apply] using tendsto_nhds_unique hDirect hParam

/-- Any dominated quadrature of a Gaussian process gives a Gaussian integrated phase. -/
theorem kubo_random_phase_gaussian_of_quadrature
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P) (t : ℝ)
    (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω u‖ ≤ ‖M ω‖)
    (hquad : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω u)
      atTop (𝓝 (kuboRandomPhase X t ω))) :
    HasGaussianLaw (kuboRandomPhase X t) P := by
  refine gaussian_law_of_dominated_ae_limit P (fun n ω => ∑ u ∈ nodes n, weights n u * X ω u)
    (kuboRandomPhase X t) M (fun n => ?_) hM hbound hquad
  simpa only [smul_eq_mul] using ((hX.smul (weights n)).hasGaussianLaw_fun_sum (I := nodes n))

/-- Kubo's exponential-covariance phase factor for a Gaussian frequency
process with a dominated quadrature of its integrated phase. -/
theorem kubo_gaussian_process_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω u‖ ≤ ‖M ω‖)
    (hquad : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω u)
      atTop (𝓝 (kuboRandomPhase X t ω)))
    (hFirst : Integrable (fun p : Ω × ℝ => X p.1 p.2)
      (P.prod (volume.restrict (Icc 0 t))))
    (hPair : Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 p.2.1 * X p.1 p.2.2)
      (P.prod ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    (∫ ω, Complex.exp (Complex.I * (kuboRandomPhase X t ω : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1))) : ℂ) :=
  kubo_random_phase_dephasing P X Δ hτ ht
    (kubo_random_phase_gaussian_of_quadrature P X hX t nodes weights M hM hbound hquad)
    hFirst hPair hCenter hCov

end Coelestis.Spectroscopy
