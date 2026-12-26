import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Coelestis.Analytical.Calibration

/-!
# AN-04 · Which integrability does small-noise propagation of uncertainty need?

**Theory.** First-order propagation reads
`Var f(m + ε (X - m)) / ε² → Σᵢ Σⱼ ∂ᵢf ∂ⱼf cov(Xᵢ, Xⱼ)`. AN-08.27 proves it for bounded inputs.

**Results.**
* `tendsto_variance_smallNoise_of_linear_growth`: bounded inputs can be replaced by
  square-integrable ones if `|f x - f m| ≤ K ‖x - m‖` for all `x` (`f` differentiable at `m`).
* `quarticResponse_variance_zero`, `quarticResponse_no_propagation`: for a standard Gaussian
  input and `f x = x + exp (x⁴)`, `f (ε X)` is not square integrable for any `ε ≠ 0`. Mathlib's
  real-valued variance is then `0`, and the limit `Var X = 1` fails, although `f` is smooth and
  `f' 0 = 1`.

**Proof sketch.** Dominated convergence for the difference quotients with the dominating function
`K Σ |Xᵢ - mᵢ|`. For the counterexample, beyond `1/ε² + 1/|ε|` the Gaussian density times the
square of the response is at least `(√(2π))⁻¹/4`, which is not integrable on a half-line.

**Not covered.** Growth of higher order with matching moments (proved in the accompanying note).
Catalogue id: AN-04 (counterexample), extends AN-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Analytical

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- Smooth response with derivative one at zero and faster than Gaussian growth. -/
noncomputable def quarticResponse (x : ℝ) : ℝ := x + Real.exp (x ^ 4)

/-- Small-noise propagation for square-integrable inputs and a response of at most linear
growth about the expansion point. -/
theorem tendsto_variance_smallNoise_of_linear_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : ∀ i, MemLp (X i) 2 P)
    {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ} (hMeas : Measurable f)
    (hf : HasFDerivAt f f' m) (hGrowth : ∀ x, |f x - f m| ≤ K * ‖x - m‖) :
    Tendsto (fun ε : ℝ => Var[fun ω => f (fun i => m i + ε * (X i ω - m i)); P] / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (∑ i, ∑ j, f' (Pi.single i 1) * f' (Pi.single j 1) * cov[X i, X j; P])) := by
  set Y : Ω → ι → ℝ := fun ω i => X i ω - m i with hYdef
  have hYL : ∀ i, MemLp (fun ω => Y ω i) 2 P := fun i => (hX i).sub (memLp_const (m i))
  have hYm : AEMeasurable Y P := AEMeasurable.of_eval fun i =>
    (hYL i).aestronglyMeasurable.aemeasurable
  set D : Ω → ℝ := fun ω => K * ∑ i, |Y ω i| with hDdef
  have hNorm : ∀ ω, ‖Y ω‖ ≤ ∑ i, |Y ω i| := by
    intro ω
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |Y ω j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hDL : MemLp D 2 P :=
    (memLp_finsetSum Finset.univ (fun i _ => (hYL i).norm)).const_mul K
  -- difference quotients
  set Z : ℝ → Ω → ℝ := fun ε ω => ε⁻¹ * (f (m + ε • Y ω) - f m) with hZdef
  have hFm : ∀ ε : ℝ, AEMeasurable (fun ω => f (m + ε • Y ω)) P := fun ε =>
    hMeas.comp_aemeasurable ((hYm.const_smul ε).const_add m)
  have hZm : ∀ ε, AEStronglyMeasurable (Z ε) P := fun ε =>
    (((hFm ε).sub_const (f m)).const_mul ε⁻¹).aestronglyMeasurable
  have hFeq : ∀ ε : ℝ, (fun ω => f (fun i => m i + ε * (X i ω - m i))) =
      fun ω => f (m + ε • Y ω) := by
    intro ε
    funext ω
    congr 1
  have hVarZ : ∀ ε : ℝ, ε ≠ 0 →
      Var[fun ω => f (fun i => m i + ε * (X i ω - m i)); P] / ε ^ 2 = Var[Z ε; P] := by
    intro ε hε
    rw [hFeq, hZdef]
    simp only
    rw [variance_const_mul, variance_sub_const (hFm ε).aestronglyMeasurable]
    field_simp
  have hZb : ∀ (ε : ℝ), ε ≠ 0 → ∀ ω, ‖Z ε ω‖ ≤ D ω := by
    intro ε hε ω
    have hεpos : 0 < |ε| := abs_pos.mpr hε
    have h1 := hGrowth (m + ε • Y ω)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
    calc ‖Z ε ω‖ = |ε|⁻¹ * |f (m + ε • Y ω) - f m| := by
          simp only [hZdef, norm_mul, norm_inv, Real.norm_eq_abs]
      _ ≤ |ε|⁻¹ * (K * (|ε| * ‖Y ω‖)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hεpos.le)
      _ = K * ‖Y ω‖ := by field_simp
      _ ≤ D ω := mul_le_mul_of_nonneg_left (hNorm ω) hK
  have hZL : ∀ ε : ℝ, ε ≠ 0 → MemLp (Z ε) 2 P := fun ε hε =>
    hDL.mono' (hZm ε) (Eventually.of_forall (hZb ε hε))
  have hlim : ∀ ω, Tendsto (fun ε => Z ε ω) (𝓝[≠] 0) (𝓝 (f' (Y ω))) := by
    intro ω
    have hline : HasDerivAt (fun ε : ℝ => m + ε • Y ω) (Y ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Y ω)).const_add m
    have hcomp := hf.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
    refine hslope.congr fun ε => ?_
    simp [slope, hZdef, Function.comp]
  -- the linearised response
  have hLin : ∀ ω, f' (Y ω) =
      -(∑ i, f' (Pi.single i 1) * m i) + ∑ i, f' (Pi.single i 1) * X i ω := by
    intro ω
    have h1 : f' (Y ω) = ∑ i, f' (Pi.single i 1) * Y ω i := by
      conv_lhs => rw [← Finset.univ_sum_single (Y ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (Pi.single i (Y ω i) : ι → ℝ) = Y ω i • Pi.single i 1 := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [hs, map_smul, smul_eq_mul, mul_comm]
    rw [h1, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hYdef]
    ring
  have hLfun : (fun ω => f' (Y ω)) =
      fun ω => -(∑ i, f' (Pi.single i 1) * m i) + ∑ i, f' (Pi.single i 1) * X i ω :=
    funext hLin
  have hLm : MemLp (fun ω => f' (Y ω)) 2 P := by
    rw [hLfun]
    exact (memLp_const (-(∑ i, f' (Pi.single i 1) * m i))).add
      (memLp_finsetSum Finset.univ fun i _ => (hX i).const_mul (f' (Pi.single i 1)))
  have hTarget : Var[fun ω => f' (Y ω); P] =
      ∑ i, ∑ j, f' (Pi.single i 1) * f' (Pi.single j 1) * cov[X i, X j; P] := by
    rw [hLfun]
    exact variance_affine_response hX _ _
  have hmean : Tendsto (fun ε => ∫ ω, Z ε ω ∂P) (𝓝[≠] 0) (𝓝 (∫ ω, f' (Y ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence D (Eventually.of_forall hZm) ?_
      (hDL.integrable one_le_two) (Eventually.of_forall hlim)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (hZb ε hε)
  have hsq : Tendsto (fun ε => ∫ ω, (Z ε ω) ^ 2 ∂P) (𝓝[≠] 0)
      (𝓝 (∫ ω, (f' (Y ω)) ^ 2 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => D ω ^ 2)
      (Eventually.of_forall fun ε => (hZm ε).pow 2) ?_ hDL.integrable_sq
      (Eventually.of_forall fun ω => (hlim ω).pow 2)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun ω => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hZb ε hε ω) 2
  have hvar : Tendsto (fun ε => Var[Z ε; P]) (𝓝[≠] 0) (𝓝 (Var[fun ω => f' (Y ω); P])) := by
    rw [variance_eq_sub hLm]
    refine (hsq.sub (hmean.pow 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [variance_eq_sub (hZL ε hε)]
    rfl
  rw [← hTarget]
  refine hvar.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hVarZ ε hε).symm

/-- The quartic-exponential response of a scaled standard Gaussian is not square integrable. -/
theorem quarticResponse_not_memLp {ε : ℝ} (hε : ε ≠ 0) :
    ¬ MemLp (fun x : ℝ => quarticResponse (ε * x)) 2 (gaussianReal 0 1) := by
  intro h
  have hSq := h.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun x => gaussianPDF_lt_top)] at hSq
  have hε2 : 0 < ε ^ 2 := by positivity
  have hεa : 0 < |ε| := abs_pos.mpr hε
  set N : ℝ := 1 / ε ^ 2 + 1 / |ε| with hN
  set c : ℝ := (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * (1 / 4) with hc
  have hSqrt : 0 < √(2 * Real.pi * (1 : ℝ≥0)) := by
    apply Real.sqrt_pos.mpr
    have := Real.pi_pos
    simp only [NNReal.coe_one, mul_one]
    linarith
  have hcPos : 0 < c := by positivity
  have hLower : ∀ x ∈ Set.Ioi N,
      c ≤ (gaussianPDF 0 1 x).toReal • quarticResponse (ε * x) ^ 2 := by
    intro x hx
    have hxN : N < x := hx
    have h1 : 1 / ε ^ 2 < x := by
      have : 0 < 1 / |ε| := by positivity
      linarith
    have h2 : 1 / |ε| < x := by
      have : 0 < 1 / ε ^ 2 := by positivity
      linarith
    have hx0 : 0 < x := lt_trans (by positivity) h1
    have h1' : 1 < ε ^ 2 * x := by
      rw [div_lt_iff₀ hε2] at h1
      linarith
    have h2' : 1 < |ε| * x := by
      rw [div_lt_iff₀ hεa] at h2
      linarith
    have hT : 1 ≤ |ε * x| := by
      rw [abs_mul, abs_of_pos hx0]
      exact h2'.le
    have hE1 := Real.add_one_le_exp ((ε * x) ^ 4)
    have hT2 : 1 ≤ (ε * x) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hT4 : (ε * x) ^ 2 ≤ (ε * x) ^ 4 := by nlinarith [sq_nonneg ((ε * x) ^ 2 - 1)]
    have hG : Real.exp ((ε * x) ^ 4) / 2 ≤ quarticResponse (ε * x) := by
      unfold quarticResponse
      nlinarith [sq_nonneg (ε * x + 1)]
    have hEpos := Real.exp_pos ((ε * x) ^ 4)
    have hG2 : (Real.exp ((ε * x) ^ 4) / 2) ^ 2 ≤ quarticResponse (ε * x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hG 2
    have hKey : 1 ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) *
        Real.exp ((ε * x) ^ 4) ^ 2 := by
      rw [sq (Real.exp ((ε * x) ^ 4)), ← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have h3 : 1 ≤ (ε ^ 2 * x) ^ 2 := by nlinarith
      have h4 : (ε * x) ^ 4 = (ε ^ 2 * x) ^ 2 * x ^ 2 := by ring
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg x)]
    rw [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hSqrt.le)
    have hGauss := Real.exp_pos (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
    have hMul := mul_le_mul_of_nonneg_left hG2 hGauss.le
    nlinarith
  have hConst : IntegrableOn (fun _ : ℝ => c) (Set.Ioi N) volume := by
    refine Integrable.mono' hSq.integrableOn aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hcPos]
    exact hLower x hx
  rw [integrableOn_const_iff] at hConst
  rcases hConst with h0 | h0
  · exact hcPos.ne' (by simpa using h0)
  · simp [Real.volume_Ioi] at h0

/-- Mathlib's variance of the response is zero for every nonzero noise level. -/
theorem quarticResponse_variance_zero {ε : ℝ} (hε : ε ≠ 0) :
    Var[fun x : ℝ => quarticResponse (ε * x); gaussianReal 0 1] = 0 := by
  refine variance_of_not_memLp ?_ (quarticResponse_not_memLp hε)
  have hCont : Continuous fun x : ℝ => quarticResponse (ε * x) := by
    unfold quarticResponse
    fun_prop
  exact hCont.aestronglyMeasurable

/-- The first-order propagation limit fails for this smooth response of a Gaussian input. -/
theorem quarticResponse_no_propagation :
    HasDerivAt quarticResponse 1 0 ∧ Var[fun x : ℝ => x; gaussianReal 0 1] = 1 ∧
      ¬ Tendsto (fun ε : ℝ =>
          Var[fun x : ℝ => quarticResponse (ε * x); gaussianReal 0 1] / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (1 ^ 2 * Var[fun x : ℝ => x; gaussianReal 0 1])) := by
  have hVar : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by
    rw [variance_fun_id_gaussianReal]
    simp
  refine ⟨?_, hVar, ?_⟩
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 4) 0 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun y : ℝ => y + Real.exp (y ^ 4)) (1 + Real.exp (0 ^ 4) * 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).add h1.exp
    exact h2.congr_deriv (by ring)
  · intro h
    rw [hVar] at h
    have h0 : Tendsto (fun ε : ℝ =>
        Var[fun x : ℝ => quarticResponse (ε * x); gaussianReal 0 1] / ε ^ 2) (𝓝[≠] 0)
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [quarticResponse_variance_zero hε, zero_div]
    have hEq := tendsto_nhds_unique h h0
    norm_num at hEq

end Coelestis.Analytical
