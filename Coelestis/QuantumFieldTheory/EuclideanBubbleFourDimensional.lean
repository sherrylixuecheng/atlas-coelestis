import Coelestis.QuantumFieldTheory.ScalarBubbleParameterReduction
import Coelestis.QuantumFieldTheory.UnequalMassBubbleCut

/-!
# QF-32 · Four-dimensional Euclidean scalar bubble and its Feynman-parameter form

Version: the one-loop scalar two-point graph (bubble) with internal masses `m₁, m₂ > 0`, in
four-dimensional Euclidean momentum space, Pauli–Villars regulated by subtracting the same graph
with both masses replaced by `M > 0`.

Setting. Loop momentum `ℓ ∈ ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`), external Euclidean momentum `p`.
The integrand is

  `1/((ℓ² + m₁²)((ℓ+p)² + m₂²)) − 1/((ℓ² + M²)((ℓ+p)² + M²))`.

Results.
* `euclidean_bubble_pauli_villars` (QF-32.1): the integrand is Lebesgue integrable on `ℝ⁴` and

    `∫ d⁴ℓ (…) = π² ∫₀¹ log(D_M(x) / D(x)) dx`,

  with `D(x) = x m₁² + (1−x) m₂² − x(1−x)s` (`unequalBubbleDenominator`) at the invariant
  `s = −p²` and `D_M` the same with both masses `M`. This is the Feynman-parameter form of the
  bubble (Ellis–Zanderighi, arXiv:0712.1851, eq. (4.2) and definition (2.1), there in dimensional
  regularization: the `1/ε` pole cancels in the Pauli–Villars difference).
* `euclidean_bubble_cut` (QF-32.2): the Feynman-parameter function
  `B_PV(s, ε) = π² (∫ log(D_M − iε) − ∫ log(D − iε))` agrees at `ε = 0` with the four-dimensional
  integral on the spacelike axis `s = −p²`, and for `(m₁+m₂)² < s ≤ 4M²` its boundary-value jump
  `B_PV(s+iε) − B_PV(s−iε)` tends to `4π² i ρ(√s)` with the two-body phase-space density
  `ρ(W) = π √λ(W², m₁², m₂²)/(2W²)` of QF-95: the discontinuity is the cut (Cutkosky,
  doi:10.1063/1.1703676) of the two internal lines, and the regulator graph has no cut below
  `4M²`.

Proof sketch. Feynman's identity `1/(AB) = ∫₀¹ dx/(xA+(1−x)B)²` (QF-107) and
`xA + (1−x)B = (ℓ + (1−x)p)² + D(x)` give the shifted form; the shifted kernel is bounded by
`C/((ℓ+(1−x)p)² + δ)³`, which is jointly integrable, so Fubini applies; translation invariance
and the radial formula in `ℝ⁴` (`vol(B¹) = π²/2`) reduce each slice to the subtracted radial
integral of QF-107. The cut statement combines this with QF-95.

Not covered: the Wick rotation from the Lorentzian loop integral (contour rotation of `ℓ⁰`)
and the identification of the analytic continuation of the four-dimensional integral in `s`
with the regulated parameter form `B_PV(s ± iε)`; more propagators (the general one-loop
`N`-point cutting rule), anomalous thresholds, multi-loop graphs.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Pauli–Villars-regulated four-dimensional Euclidean scalar bubble integrand with internal
masses `m₁, m₂`, regulator mass `M`, external momentum `p` and loop momentum `ℓ`. -/
noncomputable def euclideanBubblePV (m₁ m₂ M : ℝ) (p ℓ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 / ((‖ℓ‖ ^ 2 + m₁ ^ 2) * (‖ℓ + p‖ ^ 2 + m₂ ^ 2)) -
    1 / ((‖ℓ‖ ^ 2 + M ^ 2) * (‖ℓ + p‖ ^ 2 + M ^ 2))

/-- Feynman-parameter form of the Pauli–Villars bubble on the complex boundary values:
`π² (∫₀¹ log(D_M − iε) − ∫₀¹ log(D − iε))`. -/
noncomputable def pvBubbleParam (m₁ m₂ M s ε : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (unequalBubbleParam M M s ε - unequalBubbleParam m₁ m₂ s ε)

/-- The shifted Feynman-parameter kernel at parameter `x`. -/
private noncomputable def pvShifted (m₁ m₂ M : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (x : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 / (‖ℓ + (1 - x) • p‖ ^ 2 + unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x) ^ 2 -
    1 / (‖ℓ + (1 - x) • p‖ ^ 2 + unequalBubbleDenominator M M (-‖p‖ ^ 2) x) ^ 2

private theorem pv_den_lower (m₁ m₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    min (m₁ ^ 2) (m₂ ^ 2) ≤ unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x := by
  obtain ⟨h0, h1⟩ := hx
  unfold unequalBubbleDenominator
  have hm1 := min_le_left (m₁ ^ 2) (m₂ ^ 2)
  have hm2 := min_le_right (m₁ ^ 2) (m₂ ^ 2)
  have hp : 0 ≤ x * (1 - x) * ‖p‖ ^ 2 := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hm1 h0,
    mul_le_mul_of_nonneg_left hm2 (by linarith : (0 : ℝ) ≤ 1 - x)]

private theorem pv_feynman_shift (m₁ m₂ : ℝ) (p ℓ : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    x * (‖ℓ‖ ^ 2 + m₁ ^ 2) + (1 - x) * (‖ℓ + p‖ ^ 2 + m₂ ^ 2) =
      ‖ℓ + (1 - x) • p‖ ^ 2 + unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
    mul_pow, sq_abs]
  unfold unequalBubbleDenominator
  ring

private theorem pv_kernel_bound (u a b δ K : ℝ) (hu : 0 ≤ u) (hδ : 0 < δ) (ha : δ ≤ a)
    (hb : δ ≤ b) (hK : |b - a| ≤ K) :
    |1 / (u + a) ^ 2 - 1 / (u + b) ^ 2| ≤ 2 * K / (u + δ) ^ 3 := by
  have hD0 : 0 < u + δ := by linarith
  have hA : u + δ ≤ u + a := by linarith
  have hB : u + δ ≤ u + b := by linarith
  have hA0 : 0 < u + a := by linarith
  have hB0 : 0 < u + b := by linarith
  have key : 1 / (u + a) ^ 2 - 1 / (u + b) ^ 2 =
      (b - a) * ((u + a) + (u + b)) / ((u + a) ^ 2 * (u + b) ^ 2) := by
    field_simp
    ring
  rw [key, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (u + a) + (u + b)),
    abs_of_pos (by positivity : 0 < (u + a) ^ 2 * (u + b) ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (u + δ) ^ 3 ≤ (u + a) * (u + b) ^ 2 := by
    have := mul_le_mul hA (pow_le_pow_left₀ hD0.le hB 2) (by positivity) hA0.le
    nlinarith
  have h2 : (u + δ) ^ 3 ≤ (u + a) ^ 2 * (u + b) := by
    have := mul_le_mul (pow_le_pow_left₀ hD0.le hA 2) hB (by positivity) (by positivity)
    nlinarith
  have h3 : ((u + a) + (u + b)) * (u + δ) ^ 3 ≤ 2 * ((u + a) ^ 2 * (u + b) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hA0.le, mul_le_mul_of_nonneg_left h2 hB0.le]
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hK
  calc |b - a| * ((u + a) + (u + b)) * (u + δ) ^ 3
      = |b - a| * (((u + a) + (u + b)) * (u + δ) ^ 3) := by ring
    _ ≤ K * (2 * ((u + a) ^ 2 * (u + b) ^ 2)) :=
        mul_le_mul hK h3 (by positivity) hK0
    _ = 2 * K * ((u + a) ^ 2 * (u + b) ^ 2) := by ring

private theorem pv_den_diff (m₁ m₂ M : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |unequalBubbleDenominator M M (-‖p‖ ^ 2) x - unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x|
      ≤ |M ^ 2 - m₁ ^ 2| + |M ^ 2 - m₂ ^ 2| := by
  obtain ⟨h0, h1⟩ := hx
  have hEq : unequalBubbleDenominator M M (-‖p‖ ^ 2) x -
      unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x =
      x * (M ^ 2 - m₁ ^ 2) + (1 - x) * (M ^ 2 - m₂ ^ 2) := by
    unfold unequalBubbleDenominator
    ring
  rw [hEq]
  calc |x * (M ^ 2 - m₁ ^ 2) + (1 - x) * (M ^ 2 - m₂ ^ 2)|
      ≤ |x * (M ^ 2 - m₁ ^ 2)| + |(1 - x) * (M ^ 2 - m₂ ^ 2)| := abs_add_le _ _
    _ = x * |M ^ 2 - m₁ ^ 2| + (1 - x) * |M ^ 2 - m₂ ^ 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - x)]
    _ ≤ |M ^ 2 - m₁ ^ 2| + |M ^ 2 - m₂ ^ 2| := by
        nlinarith [abs_nonneg (M ^ 2 - m₁ ^ 2), abs_nonneg (M ^ 2 - m₂ ^ 2)]

private theorem pv_decay_integrable (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 4) => 1 / (‖y‖ ^ 2 + δ) ^ 3) := by
  have hBase := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin 4)) (μ := volume) (r := 6)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  set c : ℝ := min 1 δ with hc
  have hc0 : 0 < c := lt_min one_pos hδ
  refine (hBase.const_mul (c ^ 3)⁻¹).mono'
    ((((measurable_norm.pow_const 2).add_const δ).pow_const 3).const_div 1).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hn : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hrp : ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(6 : ℝ) / 2) = ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by
    rw [show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [hrp, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : c * (1 + ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 + δ := by
    have h1 : c ≤ 1 := min_le_left _ _
    have h2 : c ≤ δ := min_le_right _ _
    nlinarith
  have hpow : (c * (1 + ‖y‖ ^ 2)) ^ 3 ≤ (‖y‖ ^ 2 + δ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hle 3
  rw [one_div, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) hpow

/-- Radial value of the subtracted kernel in four Euclidean dimensions. -/
private theorem pv_radial (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ ℓ : EuclideanSpace ℝ (Fin 4), (1 / (‖ℓ‖ ^ 2 + a) ^ 2 - 1 / (‖ℓ‖ ^ 2 + b) ^ 2) =
      Real.pi ^ 2 * Real.log (b / a) := by
  have hRad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 4)))
    (fun r : ℝ => 1 / (r ^ 2 + a) ^ 2 - 1 / (r ^ 2 + b) ^ 2)
  rw [hRad]
  have hBall : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) =
      Real.pi ^ 2 / 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    have hG : Real.Gamma ((Fintype.card (Fin 4) : ℝ) / 2 + 1) = 2 := by
      rw [show ((Fintype.card (Fin 4) : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 by simp; norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
      Real.sq_sqrt Real.pi_pos.le]
  rw [hBall, finrank_euclideanSpace_fin]
  have hSub := integral_comp_rpow_Ioi
    (fun u : ℝ => u / (u + a) ^ 2 - u / (u + b) ^ 2) (p := 2) (by norm_num)
  rw [(scalar_bubble_subtracted_radial a b ha hb).2] at hSub
  have hEq : (∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (1 / (y ^ 2 + a) ^ 2 - 1 / (y ^ 2 + b) ^ 2)) =
      (1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
        (fun u : ℝ => u / (u + a) ^ 2 - u / (u + b) ^ 2) (x ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := hy
    simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, abs_two]
    have h1 : 0 < y ^ 2 + a := by positivity
    have h2 : 0 < y ^ 2 + b := by positivity
    field_simp
  rw [hEq, hSub]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **Four-dimensional Euclidean bubble in Feynman-parameter form (QF-32.1).** For positive
internal masses `m₁, m₂` and Pauli–Villars mass `M`, the regulated Euclidean bubble integrand is
integrable on `ℝ⁴` and `∫ d⁴ℓ = π² ∫₀¹ log(D_M(x)/D(x)) dx` at `s = −p²`. -/
theorem euclidean_bubble_pauli_villars (m₁ m₂ M : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : 0 < M) (p : EuclideanSpace ℝ (Fin 4)) :
    Integrable (euclideanBubblePV m₁ m₂ M p) ∧
      ∫ ℓ, euclideanBubblePV m₁ m₂ M p ℓ =
        Real.pi ^ 2 * ∫ x in Icc (0 : ℝ) 1,
          Real.log (unequalBubbleDenominator M M (-‖p‖ ^ 2) x /
            unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x) := by
  set D : ℝ → ℝ := fun x => unequalBubbleDenominator m₁ m₂ (-‖p‖ ^ 2) x with hD
  set DM : ℝ → ℝ := fun x => unequalBubbleDenominator M M (-‖p‖ ^ 2) x with hDM
  set δ : ℝ := min (min (m₁ ^ 2) (m₂ ^ 2)) (M ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set K : ℝ := |M ^ 2 - m₁ ^ 2| + |M ^ 2 - m₂ ^ 2| with hKdef
  have hDlow : ∀ x ∈ Icc (0 : ℝ) 1, δ ≤ D x := fun x hx =>
    le_trans (min_le_left _ _) (pv_den_lower m₁ m₂ p x hx)
  have hDMlow : ∀ x ∈ Icc (0 : ℝ) 1, δ ≤ DM x := fun x hx =>
    le_trans (min_le_right _ _) (by simpa using pv_den_lower M M p x hx)
  -- pointwise Feynman parametrization
  have hFeyn : ∀ ℓ, euclideanBubblePV m₁ m₂ M p ℓ =
      ∫ x in Icc (0 : ℝ) 1, pvShifted m₁ m₂ M p x ℓ := by
    intro ℓ
    have hA : 0 < ‖ℓ‖ ^ 2 + m₁ ^ 2 := by positivity
    have hB : 0 < ‖ℓ + p‖ ^ 2 + m₂ ^ 2 := by positivity
    have hA' : 0 < ‖ℓ‖ ^ 2 + M ^ 2 := by positivity
    have hB' : 0 < ‖ℓ + p‖ ^ 2 + M ^ 2 := by positivity
    have c1 := scalar_bubble_combine_propagators _ _ hA hB
    have c2 := scalar_bubble_combine_propagators _ _ hA' hB'
    have i1 : IntervalIntegrable (fun x : ℝ => 1 / (x * (‖ℓ‖ ^ 2 + m₁ ^ 2) +
        (1 - x) * (‖ℓ + p‖ ^ 2 + m₂ ^ 2)) ^ 2) volume 0 1 :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [c1]; positivity)
    have i2 : IntervalIntegrable (fun x : ℝ => 1 / (x * (‖ℓ‖ ^ 2 + M ^ 2) +
        (1 - x) * (‖ℓ + p‖ ^ 2 + M ^ 2)) ^ 2) volume 0 1 :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [c2]; positivity)
    unfold euclideanBubblePV
    rw [← c1, ← c2, ← intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp only [pvShifted]
    rw [pv_feynman_shift, pv_feynman_shift]
  -- joint measurability and the dominating function
  have hMeas : Measurable (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => pvShifted m₁ m₂ M p z.2 z.1) := by
    unfold pvShifted unequalBubbleDenominator
    fun_prop
  have hBound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ℓ,
      ‖pvShifted m₁ m₂ M p x ℓ‖ ≤ 2 * K * (1 / (‖ℓ + (1 - x) • p‖ ^ 2 + δ) ^ 3) := by
    intro x hx ℓ
    rw [Real.norm_eq_abs, mul_one_div]
    exact pv_kernel_bound _ _ _ _ _ (by positivity) hδ (hDlow x hx) (hDMlow x hx)
      (pv_den_diff m₁ m₂ M p x hx)
  have hk := pv_decay_integrable δ hδ
  have hSlice : ∀ x ∈ Icc (0 : ℝ) 1, Integrable (fun ℓ => pvShifted m₁ m₂ M p x ℓ) := by
    intro x hx
    refine ((hk.comp_add_right ((1 - x) • p)).const_mul (2 * K)).mono'
      (hMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ℓ => hBound x hx ℓ)
  have hJoint : Integrable (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => pvShifted m₁ m₂ M p z.2 z.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hMeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hSlice x hx
    · refine Integrable.mono' (integrable_const ((2 * K) *
          ∫ y : EuclideanSpace ℝ (Fin 4), 1 / (‖y‖ ^ 2 + δ) ^ 3))
        ((hMeas.norm.stronglyMeasurable).integral_prod_left' (μ := volume)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc (∫ ℓ, ‖pvShifted m₁ m₂ M p x ℓ‖)
          ≤ ∫ ℓ, 2 * K * (1 / (‖ℓ + (1 - x) • p‖ ^ 2 + δ) ^ 3) :=
            integral_mono (hSlice x hx).norm
              ((hk.comp_add_right ((1 - x) • p)).const_mul (2 * K)) (hBound x hx)
        _ = (2 * K) * ∫ y, 1 / (‖y‖ ^ 2 + δ) ^ 3 := by
            rw [integral_const_mul,
              integral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin 4) =>
                1 / (‖y‖ ^ 2 + δ) ^ 3) ((1 - x) • p)]
  -- slice values
  have hSliceVal : ∀ x ∈ Icc (0 : ℝ) 1, (∫ ℓ, pvShifted m₁ m₂ M p x ℓ) =
      Real.pi ^ 2 * Real.log (DM x / D x) := by
    intro x hx
    have hDx : 0 < D x := lt_of_lt_of_le hδ (hDlow x hx)
    have hDMx : 0 < DM x := lt_of_lt_of_le hδ (hDMlow x hx)
    rw [← pv_radial (D x) (DM x) hDx hDMx]
    exact integral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin 4) =>
      1 / (‖y‖ ^ 2 + D x) ^ 2 - 1 / (‖y‖ ^ 2 + DM x) ^ 2) ((1 - x) • p)
  refine ⟨?_, ?_⟩
  · have h := hJoint.integral_prod_left
    refine h.congr (Eventually.of_forall fun ℓ => ?_)
    exact (hFeyn ℓ).symm
  · calc (∫ ℓ, euclideanBubblePV m₁ m₂ M p ℓ)
        = ∫ ℓ, ∫ x in Icc (0 : ℝ) 1, pvShifted m₁ m₂ M p x ℓ := integral_congr_ae
            (Eventually.of_forall hFeyn)
      _ = ∫ x in Icc (0 : ℝ) 1, ∫ ℓ, pvShifted m₁ m₂ M p x ℓ :=
            integral_integral_swap (f := fun ℓ x => pvShifted m₁ m₂ M p x ℓ) hJoint
      _ = ∫ x in Icc (0 : ℝ) 1, Real.pi ^ 2 * Real.log (DM x / D x) :=
            setIntegral_congr_fun measurableSet_Icc fun x hx => hSliceVal x hx
      _ = _ := by rw [integral_const_mul]

/-- **Cut of the Pauli–Villars bubble (QF-32.2).** On the spacelike axis the Feynman-parameter
function at `ε = 0` is the four-dimensional Euclidean integral, and between the normal threshold
`(m₁ + m₂)²` and the regulator threshold `4M²` its boundary-value jump tends to
`4π² i ρ(√s)`, with `ρ` the two-body phase-space density of QF-95. -/
theorem euclidean_bubble_cut (m₁ m₂ M : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 < M) :
    (∀ p : EuclideanSpace ℝ (Fin 4),
      pvBubbleParam m₁ m₂ M (-‖p‖ ^ 2) 0 = ((∫ ℓ, euclideanBubblePV m₁ m₂ M p ℓ : ℝ) : ℂ)) ∧
    ∀ s : ℝ, (m₁ + m₂) ^ 2 < s → s ≤ (M + M) ^ 2 →
      Tendsto (fun ε : ℝ => pvBubbleParam m₁ m₂ M s ε - pvBubbleParam m₁ m₂ M s (-ε))
        (𝓝[>] 0) (𝓝 ((4 * Real.pi ^ 2 : ℂ) * Complex.I *
          (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) := by
  refine ⟨fun p => ?_, fun s hs hsM => ?_⟩
  · rw [(euclidean_bubble_pauli_villars m₁ m₂ M hm₁ hm₂ hM p).2]
    unfold pvBubbleParam unequalBubbleParam
    have hpos : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ x ∈ Icc (0 : ℝ) 1,
        0 < unequalBubbleDenominator a b (-‖p‖ ^ 2) x := fun a b ha hb x hx =>
      lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (pv_den_lower a b p x hx)
    have hlog : ∀ (a b : ℝ), 0 < a → 0 < b →
        (∫ x in Icc (0 : ℝ) 1, Complex.log ((unequalBubbleDenominator a b (-‖p‖ ^ 2) x : ℂ) -
          ((0 : ℝ) : ℂ) * Complex.I)) =
        ((∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b (-‖p‖ ^ 2) x) : ℝ) : ℂ) := by
      intro a b ha hb
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      exact (Complex.ofReal_log (hpos a b ha hb x hx).le).symm
    have hint : ∀ (a b : ℝ), 0 < a → 0 < b →
        IntegrableOn (fun x => Real.log (unequalBubbleDenominator a b (-‖p‖ ^ 2) x))
          (Icc (0 : ℝ) 1) := by
      intro a b ha hb
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine ContinuousOn.log ?_ fun x hx => (hpos a b ha hb x hx).ne'
      unfold unequalBubbleDenominator
      fun_prop
    rw [hlog M M hM hM, hlog m₁ m₂ hm₁ hm₂, ← Complex.ofReal_sub,
      ← integral_sub (hint M M hM hM) (hint m₁ m₂ hm₁ hm₂)]
    push_cast
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [Real.log_div (hpos M M hM hM x hx).ne' (hpos m₁ m₂ hm₁ hm₂ x hx).ne']
  · have hReg := unequal_bubble_disc_below M M s hM hM hsM
    have hCut := unequal_bubble_cutkosky m₁ m₂ s hm₁ hm₂ hs
    have h := (hReg.sub hCut).const_mul ((Real.pi : ℂ) ^ 2)
    have hEq : ∀ ε : ℝ, (Real.pi : ℂ) ^ 2 * (unequalBubbleJump M M s ε -
        unequalBubbleJump m₁ m₂ s ε) =
        pvBubbleParam m₁ m₂ M s ε - pvBubbleParam m₁ m₂ M s (-ε) := by
      intro ε
      unfold pvBubbleParam unequalBubbleJump
      ring
    simp only [hEq] at h
    convert h using 2
    ring
end Coelestis.QuantumFieldTheory
