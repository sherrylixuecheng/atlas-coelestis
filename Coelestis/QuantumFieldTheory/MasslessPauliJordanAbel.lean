import Coelestis.QuantumFieldTheory.ScalarPropagatorJump
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-01 · Massless Pauli–Jordan kernel from Abel-regulated momenta

In three spatial dimensions, use the real kernel with time factor
sin(|k|t)/|k| in the Fourier convention d³k/(2π)³. After choosing the polar
axis along the spatial separation and integrating its azimuth, the remaining
momentum coordinates are magnitude k > 0 and polar cosine u in [−1,1].
The factor exp(−εk) regularizes the momentum integral for ε > 0.

The polar integral and the damped cosine transform yield two opposite
Cauchy kernels centered at the light-cone times ±r. The weak limit at fixed
spatial radius r > 0 is (δᵣ−δ₋ᵣ)/(4πr). The radius-integrated theorem uses
separable radial and temporal tests with the three-dimensional factor
4πr² and gives their pairing with the same limit. Construction of the
unbounded quantum field and its operator commutator is separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- The real massless scalar kernel in reduced spherical momentum coordinates. -/
noncomputable def masslessPauliJordanAbel (ε r t : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ∫ k in Ioi (0 : ℝ),
    Real.exp (-ε * k) * k * Real.sin (k * t) *
      (∫ u in (-1 : ℝ)..1, Real.cos (k * r * u))

private theorem pj_laplace_cos (ε s : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun k => Real.exp (-ε * k) * Real.cos (s * k)) (Ioi (0 : ℝ)) ∧
      (∫ k in Ioi (0 : ℝ), Real.exp (-ε * k) * Real.cos (s * k)) = ε / (s ^ 2 + ε ^ 2) := by
  let a : ℂ := -(ε : ℂ) + (s : ℂ) * Complex.I
  have ha : a.re < 0 := by simpa [a, Complex.mul_re] using neg_neg_of_pos hε
  have hre (k : ℝ) : (Complex.exp (a * k)).re =
      Real.exp (-ε * k) * Real.cos (s * k) := by
    simp [a, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hE := integrableOn_exp_mul_complex_Ioi ha 0
  have hInt := Complex.reCLM.integrable_comp hE
  refine ⟨hInt.congr (Eventually.of_forall hre), ?_⟩
  calc
    _ = (∫ k in Ioi (0 : ℝ), Complex.exp (a * k)).re := by
      exact (integral_congr_ae (Eventually.of_forall fun k => (hre k).symm)).trans
        (integral_re hE)
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi ha]
      simp [a, div_eq_mul_inv, Complex.neg_re, Complex.inv_re, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im]
      exact Or.inl (by ring)

/-- The regulated kernel is a difference of two Cauchy profiles. -/
theorem massless_pauli_jordan_abel_eq (ε r t : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    masslessPauliJordanAbel ε r t =
      (ε / ((t - r) ^ 2 + ε ^ 2) - ε / ((t + r) ^ 2 + ε ^ 2)) /
        (4 * Real.pi ^ 2 * r) := by
  have hAngle (k : ℝ) (hk : 0 < k) :
      (∫ u in (-1 : ℝ)..1, Real.cos (k * r * u)) =
        2 * Real.sin (k * r) / (k * r) := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (mul_ne_zero hk.ne' hr.ne'),
      integral_cos]
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  have hInt (s : ℝ) := (pj_laplace_cos ε s hε).1
  have hcos (s : ℝ) := (pj_laplace_cos ε s hε).2
  have hIntegrand (k : ℝ) (hk : k ∈ Ioi (0 : ℝ)) :
      Real.exp (-ε * k) * k * Real.sin (k * t) *
        (∫ u in (-1 : ℝ)..1, Real.cos (k * r * u)) =
      (1 / r) * (Real.exp (-ε * k) * Real.cos ((t - r) * k) -
        Real.exp (-ε * k) * Real.cos ((t + r) * k)) := by
    have hk' : 0 < k := hk
    rw [hAngle k hk']
    have h₁ : (t - r) * k = k * t - k * r := by ring
    have h₂ : (t + r) * k = k * t + k * r := by ring
    rw [h₁, h₂, ← mul_sub, ← Real.two_mul_sin_mul_sin]
    field_simp [hk'.ne', hr.ne']
  rw [masslessPauliJordanAbel, setIntegral_congr_fun measurableSet_Ioi hIntegrand,
    integral_const_mul, integral_sub (hInt (t - r)) (hInt (t + r)), hcos (t - r), hcos (t + r)]
  ring

private noncomputable def pjPole (ε a t : ℝ) : ℝ := ε / ((t - a) ^ 2 + ε ^ 2)

private noncomputable def pjPolePair (ε a : ℝ) (g : ℝ →ᵇ ℝ) : ℝ :=
  ∫ t : ℝ, pjPole ε a t * g t

private theorem pj_pole_rescaled (ε a t : ℝ) (hε : 0 < ε) :
    pjPole ε a t = ε⁻¹ * (1 + (ε⁻¹ * (t - a)) ^ 2)⁻¹ := by
  unfold pjPole
  field_simp [hε.ne']
  ring

private theorem pj_pole_integrable (ε a : ℝ) (hε : 0 < ε) : Integrable (pjPole ε a) :=
  (((integrable_inv_one_add_mul_sq (inv_ne_zero hε.ne')).comp_sub_right a).const_mul
     ε⁻¹).congr (Eventually.of_forall fun t => (pj_pole_rescaled ε a t hε).symm)

private theorem pj_pole_mass (ε a : ℝ) (hε : 0 < ε) :
    (∫ t : ℝ, pjPole ε a t) = Real.pi := by
  simp_rw [pj_pole_rescaled ε a _ hε]
  have hTranslate :
      (∫ t : ℝ, (1 + (ε⁻¹ * (t - a)) ^ 2)⁻¹) =
        ∫ t : ℝ, (1 + (ε⁻¹ * t) ^ 2)⁻¹ :=
    integral_sub_right_eq_self (fun t : ℝ => (1 + (ε⁻¹ * t) ^ 2)⁻¹) a
  rw [integral_const_mul, hTranslate, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr hε)]
  field_simp [hε.ne']

private theorem pj_pole_integrable_mul (ε a : ℝ) (hε : 0 < ε) (g : ℝ →ᵇ ℝ) :
    Integrable (fun t => pjPole ε a t * g t) := by
  have hcont : Continuous (pjPole ε a) := by
    unfold pjPole
    exact continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun t => (add_pos_of_nonneg_of_pos (sq_nonneg (t - a)) (sq_pos_of_pos hε)).ne')
  refine ((pj_pole_integrable ε a hε).norm.const_mul ‖g‖).mono'
    (hcont.mul g.continuous).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [norm_mul, mul_comm ‖g‖]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g t)
      (norm_nonneg _)

private theorem pj_pole_pair_bound (ε a : ℝ) (hε : 0 < ε) (g : ℝ →ᵇ ℝ) :
    ‖pjPolePair ε a g‖ ≤ Real.pi * ‖g‖ := by
  have hMass := pj_pole_mass ε a hε
  rw [← hMass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((pj_pole_integrable ε a hε).mul_const _)
  exact Eventually.of_forall fun t => by
    rw [norm_mul, Real.norm_of_nonneg (by unfold pjPole; positivity)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g t)
      (by unfold pjPole; positivity)

private theorem pj_pole_pair_tendsto (a : ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => pjPolePair ε a g) (𝓝[>] 0) (𝓝 (Real.pi * g a)) := by
  have h := (Complex.continuous_im.tendsto _).comp (scalarPropagatorJump_tendsto g a)
  have hEq (ε : ℝ) :
      (∫ t : ℝ, scalarPropagatorJump (t - a) ε * (g t : ℂ)).im =
        -2 * pjPolePair ε a g := by
    have hZ : (∫ t : ℝ, scalarPropagatorJump (t - a) ε * (g t : ℂ)) =
        ((-2 * pjPolePair ε a g : ℝ) : ℂ) * Complex.I := by
      have hCast : (↑(∫ t : ℝ, -2 * (pjPole ε a t * g t)) : ℂ) =
          ∫ t : ℝ, (↑(-2 * (pjPole ε a t * g t)) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (μ := volume)).symm
      rw [pjPolePair, ← integral_const_mul, hCast, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, zero_mul, mul_zero, Complex.sub_re, scalarPropagatorJump,
          Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_im, sub_zero, zero_add, zero_sub, neg_mul_neg, sub_self]
        ring
      · simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
          Complex.I_re, mul_zero, mul_one, zero_add, add_zero, scalarPropagatorJump_im, pjPole]
        ring
    rw [hZ]
    simp [Complex.mul_im]
  simp only [Function.comp_def, hEq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at h
  convert h.const_mul (-1 / 2 : ℝ) using 2 <;> ring

private theorem pj_time_pair_eq (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) (g : ℝ →ᵇ ℝ) :
    (∫ t : ℝ, masslessPauliJordanAbel ε r t * g t) =
      (pjPolePair ε r g - pjPolePair ε (-r) g) / (4 * Real.pi ^ 2 * r) := by
  unfold pjPolePair
  rw [← integral_sub (pj_pole_integrable_mul ε r hε g) (pj_pole_integrable_mul ε (-r) hε g),
    div_eq_inv_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [massless_pauli_jordan_abel_eq ε r t hε hr]
  simp only [pjPole, sub_neg_eq_add]
  ring

/-- At each positive radius, the time pairing converges to signed evaluation
on the two light-cone times. -/
theorem massless_pauli_jordan_time_limit (r : ℝ) (hr : 0 < r) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ t : ℝ, masslessPauliJordanAbel ε r t * g t) (𝓝[>] 0)
      (𝓝 ((g r - g (-r)) / (4 * Real.pi * r))) := by
  have h := ((pj_pole_pair_tendsto r g).sub (pj_pole_pair_tendsto (-r) g)).div_const
    (4 * Real.pi ^ 2 * r)
  have hscale : (Real.pi * g r - Real.pi * g (-r)) / (4 * Real.pi ^ 2 * r) =
      (g r - g (-r)) / (4 * Real.pi * r) := by
    field_simp [Real.pi_ne_zero, hr.ne']
  rw [hscale] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pj_time_pair_eq ε r hε hr g).symm

/-- After radial integration with the spatial volume factor, the weak limit
on separated radial and temporal tests is the light-cone pairing. -/
theorem massless_pauli_jordan_radial_limit (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hInt : IntegrableOn (fun r : ℝ => r * φ r) (Ioi 0)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ r in Ioi (0 : ℝ),
      (4 * Real.pi * r ^ 2 * φ r) * (∫ t : ℝ, masslessPauliJordanAbel ε r t * g t))
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r * φ r * (g r - g (-r)))) := by
  let F (ε r : ℝ) :=
    (r * φ r) * ((pjPolePair ε r g - pjPolePair ε (-r) g) / Real.pi)
  have hMeasPair (ε : ℝ) : Measurable (fun a => pjPolePair ε a g) := by
    have hP : StronglyMeasurable (fun p : ℝ × ℝ => pjPole ε p.1 p.2 * g p.2) := by
      have h : Measurable (fun p : ℝ × ℝ => pjPole ε p.1 p.2) := by
        unfold pjPole
        fun_prop
      exact (h.mul (g.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact hP.integral_prod_right.measurable
  have hMeas (ε : ℝ) : Measurable (F ε) :=
    (measurable_id.mul hφ).mul
      (((hMeasPair ε).sub ((hMeasPair ε).comp measurable_neg)).div_const _)
  have hNorm (ε r : ℝ) (hε : 0 < ε) : ‖F ε r‖ ≤ ‖r * φ r‖ * (2 * ‖g‖) := by
    simp only [F, norm_mul, norm_div, Real.norm_of_nonneg Real.pi_pos.le]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply (div_le_iff₀ Real.pi_pos).2
    exact (norm_sub_le _ _).trans (by
      linarith [pj_pole_pair_bound ε r hε g, pj_pole_pair_bound ε (-r) hε g])
  have hPoint (r : ℝ) :
      Tendsto (fun ε => F ε r) (𝓝[>] 0) (𝓝 (r * φ r * (g r - g (-r)))) := by
    have h := (((pj_pole_pair_tendsto r g).sub (pj_pole_pair_tendsto (-r) g)).div_const
      Real.pi).const_mul (r * φ r)
    have hEq : (Real.pi * g r - Real.pi * g (-r)) / Real.pi = g r - g (-r) := by
      field_simp [Real.pi_ne_zero]
    simpa only [F, hEq] using h
  have hDCT : Tendsto (fun ε => ∫ r in Ioi (0 : ℝ), F ε r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi (0 : ℝ), r * φ r * (g r - g (-r)))) :=
    tendsto_integral_filter_of_dominated_convergence (fun r => ‖r * φ r‖ * (2 * ‖g‖))
      (Eventually.of_forall fun ε => (hMeas ε).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Eventually.of_forall fun r => hNorm ε r hε)
      (hInt.norm.mul_const _) (Eventually.of_forall hPoint)
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  dsimp only
  rw [pj_time_pair_eq ε r hε hr' g]
  unfold F
  field_simp [Real.pi_ne_zero, hr'.ne']

end Coelestis.QuantumFieldTheory
