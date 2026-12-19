import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# NE-07 · Ornstein–Uhlenbeck process (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/OrnsteinUhlenbeck.lean`, under the
same names. Catalogue id NE-07.

**Proof sketch.** All three moment equations are linear first-order ODEs on `t ≥ 0`. For
`g' = a g` the product `g(t) e^{−at}` has zero right derivative, so it is constant on every
`[0, t]` (Mathlib `constant_of_has_deriv_right_zero`), giving `g(t) = g(0) e^{at}`. The mean is
this with `a = −γ`; the variance is this for `g = Σ − D/γ` with `a = −2γ`; the stationary
autocorrelation is this for `t ≥ 0` with `C(0) = D/γ`, extended to `t < 0` by evenness. The limits
follow from `e^{−kt} → 0` for `k > 0`. A constant variance forces `(Σ(0) − D/γ)(1 − e^{−2γ}) = 0`,
and `e^{−2γ} ≠ 1`. The stationary density is Mathlib's `gaussianPDFReal 0 (D/γ)`; mass, mean and
variance come from `integral_gaussianPDFReal_eq_one`, `integral_gaussianReal_eq_integral_smul` and
`variance_fun_id_gaussianReal`, as in NE-02. Its derivative is `p' = −(γ/D) x p`, which gives the
zero flux, and differentiating `γ x p + D p'` once more gives the stationary Fokker–Planck
equation.
-/

namespace Coelestis.Nonequilibrium

open Real Filter Topology Set MeasureTheory ProbabilityTheory

private lemma linear_ode_Ici {a : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (a * g t) (Ici 0) t) :
    ∀ t, 0 ≤ t → g t = g 0 * Real.exp (a * t) := by
  intro t ht
  set h : ℝ → ℝ := fun s => g s * Real.exp (-(a * s)) with hh
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt h 0 (Ici 0) s := by
    intro s hs
    have he : HasDerivWithinAt (fun s => Real.exp (-(a * s))) (Real.exp (-(a * s)) * (-(a * 1)))
        (Ici 0) s :=
      (((hasDerivAt_id s).const_mul a).neg.exp).hasDerivWithinAt
    convert (hg s hs).mul he using 1
    ring
  have hcont : ContinuousOn h (Icc 0 t) := fun s hs =>
    ((hderiv s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hc := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp only [hh, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  have := congrArg (· * Real.exp (a * t)) hc
  simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  exact this

/-- **Mean relaxation.** A solution of the mean equation `dm/dt = −γ m` on `t ≥ 0` is
`m(t) = m(0) e^{−γt}`. -/
theorem ou_mean_eq {γ : ℝ} {m : ℝ → ℝ}
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    ∀ t, 0 ≤ t → m t = m 0 * Real.exp (-γ * t) :=
  linear_ode_Ici hMean

private lemma tendsto_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => Real.exp (-k * t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -k * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  exact Real.tendsto_exp_atBot.comp h

/-- The mean decays to zero for `γ > 0`. -/
theorem ou_mean_tendsto {γ : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    Tendsto m atTop (𝓝 0) := by
  have h := (tendsto_exp_neg_mul hγ).const_mul (m 0)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (ou_mean_eq hMean t ht).symm

/-- **Variance relaxation.** A solution of `dΣ/dt = −2γ Σ + 2D` on `t ≥ 0` is
`Σ(t) = D/γ + (Σ(0) − D/γ) e^{−2γt}`. -/
theorem ou_variance_eq {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    ∀ t, 0 ≤ t → S t = D / γ + (S 0 - D / γ) * Real.exp (-2 * γ * t) := by
  have hg : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => S s - D / γ)
      (-2 * γ * (S t - D / γ)) (Ici 0) t := by
    intro t ht
    convert (hVar t ht).sub_const (D / γ) using 1
    field_simp
    ring
  intro t ht
  have := linear_ode_Ici hg t ht
  linarith

/-- **Unique stationary variance.** A solution of the variance equation is constant in time
exactly when it starts at `D/γ`. -/
theorem ou_variance_stationary_iff {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    (∀ t, 0 ≤ t → S t = S 0) ↔ S 0 = D / γ := by
  constructor
  · intro hconst
    have h1 := ou_variance_eq hγ hVar 1 zero_le_one
    rw [hconst 1 zero_le_one] at h1
    have hne : Real.exp (-2 * γ * 1) ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]; nlinarith
    have : (S 0 - D / γ) * (1 - Real.exp (-2 * γ * 1)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd (by linarith : Real.exp (-2 * γ * 1) = 1) hne
  · intro h0 t ht
    rw [ou_variance_eq hγ hVar t ht, h0]
    ring

/-- **Approach to the stationary variance.** Every solution tends to `D/γ`. -/
theorem ou_variance_tendsto {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    Tendsto S atTop (𝓝 (D / γ)) := by
  have h := ((tendsto_exp_neg_mul (by linarith : 0 < 2 * γ)).const_mul (S 0 - D / γ)).const_add
    (D / γ)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [ou_variance_eq hγ hVar t ht]
  ring_nf

/-- **Stationary autocorrelation.** An even function `C` with `C(0) = D/γ` that obeys the
regression equation `dC/dt = −γ C` on `t ≥ 0` is `C(t) = (D/γ) e^{−γ|t|}`. -/
theorem ou_stationary_autocorrelation {γ D : ℝ} {C : ℝ → ℝ} (hγ : 0 < γ)
    (hEven : ∀ t, C (-t) = C t) (hC0 : C 0 = D / γ)
    (hReg : ∀ t, 0 ≤ t → HasDerivWithinAt C (-γ * C t) (Ici 0) t) :
    ∀ t, C t = D / γ * Real.exp (-γ * |t|) := by
  intro t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, linear_ode_Ici hReg t ht, hC0]
  · rw [← hEven t, abs_of_nonpos ht, linear_ode_Ici hReg (-t) (by linarith), hC0]

/-- The stationary Ornstein–Uhlenbeck density `p(x) = exp(−γx²/(2D)) / √(2πD/γ)`: the centred
Gaussian with variance `D/γ`. -/
noncomputable def ouStationaryDensity (γ D x : ℝ) : ℝ :=
  Real.exp (-γ * x ^ 2 / (2 * D)) / Real.sqrt (2 * π * D / γ)

/-- The stationary density is strictly positive. -/
theorem ouStationaryDensity_pos {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    0 < ouStationaryDensity γ D x := by
  unfold ouStationaryDensity
  have : 0 < 2 * π * D / γ := by positivity
  positivity

private lemma ouStationaryDensity_eq_gaussianPDFReal {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ouStationaryDensity γ D = gaussianPDFReal 0 (Real.toNNReal (D / γ)) := by
  funext x
  have h : ((Real.toNNReal (D / γ) : NNReal) : ℝ) = D / γ := Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, h, ouStationaryDensity, div_eq_inv_mul, sub_zero]
  congr 2
  · ring_nf
  · field_simp

private lemma var_ne_zero {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) : Real.toNNReal (D / γ) ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

private lemma ouStationaryDensity_hasDerivAt {γ D : ℝ} (hD : 0 < D) (x : ℝ) :
    HasDerivAt (ouStationaryDensity γ D) (-(γ / D) * x * ouStationaryDensity γ D x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -γ * y ^ 2 / (2 * D)) (-γ * (2 * x) / (2 * D)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (-γ)).div_const (2 * D)
    simpa using this
  have h2 := (h1.exp).div_const (Real.sqrt (2 * π * D / γ))
  refine h2.congr_deriv ?_
  simp only [ouStationaryDensity]
  field_simp

/-- **Zero probability flux.** `γ x p(x) + D p'(x) = 0` at every `x`. -/
theorem ouStationaryDensity_zero_flux {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    γ * x * ouStationaryDensity γ D x + D * deriv (ouStationaryDensity γ D) x = 0 := by
  rw [(ouStationaryDensity_hasDerivAt hD x).deriv]
  field_simp
  ring

/-- **Stationary Fokker–Planck equation.** The density is `C²` and
`∂ₓ(γ x p) + D ∂ₓ² p = 0` at every `x`. -/
theorem ouStationaryDensity_fokkerPlanck {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    ContDiff ℝ 2 (ouStationaryDensity γ D) ∧
      deriv (fun y => γ * y * ouStationaryDensity γ D y) x +
        D * deriv (deriv (ouStationaryDensity γ D)) x = 0 := by
  refine ⟨by unfold ouStationaryDensity; fun_prop, ?_⟩
  have hd : deriv (ouStationaryDensity γ D) = fun y => -(γ / D) * y * ouStationaryDensity γ D y :=
    funext fun y => (ouStationaryDensity_hasDerivAt hD y).deriv
  have hp : HasDerivAt (fun y => y * ouStationaryDensity γ D y)
      (1 * ouStationaryDensity γ D x + x * (-(γ / D) * x * ouStationaryDensity γ D x)) x :=
    (hasDerivAt_id x).mul (ouStationaryDensity_hasDerivAt hD x)
  have e1 : (fun y => γ * y * ouStationaryDensity γ D y) =
      fun y => γ * (y * ouStationaryDensity γ D y) := funext fun y => by ring
  have e2 : (fun y => -(γ / D) * y * ouStationaryDensity γ D y) =
      fun y => -(γ / D) * (y * ouStationaryDensity γ D y) := funext fun y => by ring
  rw [hd, e1, e2, (hp.const_mul γ).deriv, (hp.const_mul (-(γ / D))).deriv]
  field_simp
  ring

/-- The stationary density has total mass one. -/
theorem ouStationaryDensity_integral {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, ouStationaryDensity γ D x = 1 := by
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  exact integral_gaussianPDFReal_eq_one 0 (var_ne_zero hγ hD)

/-- The stationary law has mean zero. -/
theorem ouStationaryDensity_mean {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x * ouStationaryDensity γ D x = 0 := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x)
    (var_ne_zero hγ hD)
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  simp

/-- The stationary law has variance `D/γ`, the limit of every solution of the variance
equation. -/
theorem ouStationaryDensity_variance {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x ^ 2 * ouStationaryDensity γ D x = D / γ := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x ^ 2)
    (var_ne_zero hγ hD)
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 (Real.toNNReal (D / γ)))
    (X := fun x : ℝ => x) measurable_id.aemeasurable (by simp)
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at hv
  exact hv.symm

end Coelestis.Nonequilibrium
