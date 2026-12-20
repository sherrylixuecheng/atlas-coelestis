import CoelestisStatements.QuantumFieldTheory.ScalarBubbleCut

/-!
# QF-32 · Euclidean parameter and radial reduction of the subtracted bubble

Positive Euclidean denominators combine by a Feynman-parameter integral.
The shifted radial loop integral is then evaluated with its zero-momentum
subtraction already in the integrand. For spacelike momentum this yields
the logarithm of the same invariant denominator used by the regulated
cut. The Lorentzian Wick rotation and analytic continuation of the
four-dimensional loop are separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Combining two positive propagators is valid even for equal denominators.
The primitive uses x divided by the interpolating denominator. -/
theorem scalar_bubble_combine_propagators (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in 0..1, 1 / (x * a + (1 - x) * b) ^ 2) = 1 / (a * b) := by
  let d (x : ℝ) := x * a + (1 - x) * b
  let F (x : ℝ) := x / (b * d x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < d x := by
    rcases hx with ⟨hx₀, hx₁⟩
    rcases hx₀.eq_or_lt with h | h
    · simp [d, ← h, hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hx₁) hb.le)
  have hD (x : ℝ) : HasDerivAt d (a - b) x := by
    have he : d = fun y => (a - b) * y + b := by
      funext y
      dsimp [d]
      ring
    rw [he]
    simpa using (((hasDerivAt_id x).const_mul (a - b)).add_const b)
  have hF (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt F (1 / d x ^ 2) x := by
    have h := (hasDerivAt_id' x).fun_div ((hD x).const_mul b)
      (mul_ne_zero hb.ne' (hd x hx).ne')
    refine h.congr_deriv ?_
    dsimp [d]
    field_simp [hb.ne', (show x * a + (1 - x) * b ≠ 0 from (hd x hx).ne')]
    <;> ring
  have hdC : ContinuousOn d (Icc 0 1) := fun x _ =>
    (hD x).continuousAt.continuousWithinAt
  have hC : ContinuousOn (fun x => 1 / d x ^ 2) (Icc 0 1) := by
    apply ContinuousOn.div continuousOn_const (hdC.pow 2)
    exact fun x hx => pow_ne_zero 2 (hd x hx).ne'
  change (∫ x : ℝ in 0..1, 1 / d x ^ 2) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)) (hC.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  simp [F, d, mul_comm b a]

private noncomputable def scalarBubbleRadialPrimitive (a b u : ℝ) : ℝ :=
  Real.log ((u + a) / (u + b)) + a / (u + a) - b / (u + b)

private theorem scalar_bubble_radial_deriv (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u : ℝ) (hu : u ∈ Ici 0) :
    HasDerivAt (scalarBubbleRadialPrimitive a b)
      (u / (u + a) ^ 2 - u / (u + b) ^ 2) u := by
  have hpa : 0 < u + a := add_pos_of_nonneg_of_pos hu ha
  have hpb : 0 < u + b := add_pos_of_nonneg_of_pos hu hb
  have hda := (hasDerivAt_id u).add_const a
  have hdb := (hasDerivAt_id u).add_const b
  have hlog := (hda.div hdb hpb.ne').log (div_ne_zero hpa.ne' hpb.ne')
  have hA := (hasDerivAt_const u a).div hda hpa.ne'
  have hB := (hasDerivAt_const u b).div hdb hpb.ne'
  refine ((hlog.add hA).sub hB).congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  field_simp [hpa.ne', hpb.ne']
  <;> ring

private theorem scalar_bubble_radial_primitive_limit (a b : ℝ) :
    Tendsto (scalarBubbleRadialPrimitive a b) atTop (𝓝 0) := by
  have ha : Tendsto (fun u : ℝ => u + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hb : Tendsto (fun u : ℝ => u + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b tendsto_id
  have hr : Tendsto (fun u : ℝ => (u + a) / (u + b)) atTop (𝓝 1) := by
    have hlim := ((tendsto_const_nhds (x := a - b)).div_atTop hb).const_add 1
    have he : ∀ᶠ u : ℝ in atTop, 1 + (a - b) / (u + b) = (u + a) / (u + b) := by
      filter_upwards [eventually_gt_atTop (-b)] with u hu
      have hpos : 0 < u + b := by linarith
      field_simp [hpos.ne']
      <;> ring
    exact (by simpa using hlim : Tendsto (fun u : ℝ => 1 + (a - b) / (u + b))
      atTop (𝓝 1)).congr' he
  have hlog : Tendsto (fun u : ℝ => Real.log ((u + a) / (u + b))) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  change Tendsto (fun u => Real.log ((u + a) / (u + b)) + a / (u + a) - b / (u + b))
    atTop (𝓝 0)
  simpa only [add_zero, sub_zero] using
    (hlog.add ((tendsto_const_nhds (x := a)).div_atTop ha)).sub
      ((tendsto_const_nhds (x := b)).div_atTop hb)

/-- The subtracted Euclidean radial integral is absolutely integrable and
equals the log of the reference denominator divided by the shifted one. -/
theorem scalar_bubble_subtracted_radial (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u / (u + a) ^ 2 - u / (u + b) ^ 2) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), (u / (u + a) ^ 2 - u / (u + b) ^ 2)) = Real.log (b / a) := by
  have hA := scalar_bubble_radial_deriv a b ha hb
  have hL := scalar_bubble_radial_primitive_limit a b
  have h0 : 0 - scalarBubbleRadialPrimitive a b 0 = Real.log (b / a) := by
    simp only [scalarBubbleRadialPrimitive, zero_add, div_self ha.ne', div_self hb.ne',
      Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
    ring
  have hc {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (u : ℝ) (hu : u ∈ Ioi 0) :
      u / (u + d) ^ 2 ≤ u / (u + c) ^ 2 := by
    have huc : 0 < u + c := add_pos_of_nonneg_of_pos hu.le hc
    apply div_le_div_of_nonneg_left hu.le (pow_pos huc 2)
    exact pow_le_pow_left₀ huc.le (add_le_add_right hcd u) 2
  rcases le_total a b with h | h
  · have hpos (u : ℝ) (hu : u ∈ Ioi 0) :
        0 ≤ u / (u + a) ^ 2 - u / (u + b) ^ 2 := sub_nonneg.mpr (hc ha h u hu)
    exact ⟨integrableOn_Ioi_deriv_of_nonneg' hA hpos hL,
      (integral_Ioi_of_hasDerivAt_of_nonneg' hA hpos hL).trans h0⟩
  · have hneg (u : ℝ) (hu : u ∈ Ioi 0) :
        u / (u + a) ^ 2 - u / (u + b) ^ 2 ≤ 0 := sub_nonpos.mpr (hc hb h u hu)
    exact ⟨integrableOn_Ioi_deriv_of_nonpos' hA hneg hL,
      (integral_Ioi_of_hasDerivAt_of_nonpos' hA hneg hL).trans h0⟩

/-- At spacelike invariant momentum, parameter averaging the shifted radial
bubble with its zero-momentum subtraction gives the normalized log kernel. -/
theorem scalar_bubble_spacelike_log (m s : ℝ) (hm : 0 < m) (hs : s ≤ 0) :
    (∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
      (u / (u + scalarBubbleDenominator m s x) ^ 2 - u / (u + m ^ 2) ^ 2)) =
    ∫ x in Icc (0 : ℝ) 1, Real.log (m ^ 2 / scalarBubbleDenominator m s x) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hneg : s * x * (1 - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs hx.1) (sub_nonneg.mpr hx.2)
  have hd : 0 < scalarBubbleDenominator m s x := by
    unfold scalarBubbleDenominator
    linarith
  exact (scalar_bubble_subtracted_radial _ _ hd hm2).2

end Coelestis.QuantumFieldTheory
