import Coelestis.ContinuumMechanics.RayleighBenardPlanarModes
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# FL-20 · Product-torus synthesis of the active solenoidal sector

The horizontal and doubled vertical coordinates of a planar periodic layer are
represented by a product of two unit circles. The active Boussinesq sector has
nonzero horizontal and vertical Fourier indices. From square-integrable
kinetic-normalized velocity and temperature data in this sector, the product
Fourier basis reconstructs actual strongly continuous velocity and temperature
fields. Incompressibility holds in the Fourier coefficients of the reconstructed
velocity. The normalized coefficient uses the full kinetic weight of the two
velocity components.
-/

set_option autoImplicit false

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology lp

namespace Coelestis.ContinuumMechanics

local notation "FourierLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := (1 : ℝ))))

private theorem normalized_real_mode_ivp (k Pr Ra W₀ T₀ : ℝ) (hk : 0 < k) (n : ℕ) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    let s := k / Real.sqrt q
    ∃ W T : ℝ → ℝ, W 0 = W₀ ∧ T 0 = T₀ ∧
      (∀ t, HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * s) * T t) t ∧
        HasDerivAt T (s * W t - q * T t) t) ∧
      ∀ t ≥ 0, W t ^ 2 + T t ^ 2 ≤
        (W₀ ^ 2 + T₀ ^ 2) * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t) := by
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  let s := k / Real.sqrt q
  have hq : 0 < q := by dsimp [q]; positivity
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs : 0 < s := div_pos hk hsq
  have hs_sq : s ^ 2 = k ^ 2 / q := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt hq.le]
  have hinv : q / k ^ 2 = 1 / s ^ 2 := by
    rw [hs_sq, one_div_div]
  obtain ⟨W, T, hW₀, hT₀, hODE⟩ := rayleigh_benard_sine_ivp k Pr Ra (s * W₀) T₀ n
  let X := fun t => W t / s
  have hX₀ : X 0 = W₀ := by dsimp [X]; rw [hW₀]; field_simp [hs.ne']
  have hRatio (t : ℝ) : s * X t = W t := by dsimp [X]; field_simp [hs.ne']
  refine ⟨X, T, hX₀, hT₀, ?_, ?_⟩
  · intro t
    constructor
    · have hd := ((hODE t).1.div_const s)
      refine hd.congr_deriv ?_
      change (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) / s =
        -(Pr * q) * X t + Pr * Ra * s * T t
      rw [show Pr * Ra * k ^ 2 / q = Pr * Ra * s ^ 2 by rw [hs_sq]; ring,
        ← hRatio t]
      field_simp [hs.ne'] <;> ring
    · change HasDerivAt T (s * X t - q * T t) t
      rw [hRatio]
      exact (hODE t).2
  · have hW : Continuous W :=
      continuous_iff_continuousAt.mpr (fun t => (hODE t).1.continuousAt)
    have hT : Continuous T :=
      continuous_iff_continuousAt.mpr (fun t => (hODE t).2.continuousAt)
    intro t ht
    have h := rayleigh_benard_kinetic_mode_bound k Pr Ra hk n W T hW hT
      (fun r _ => hODE r) t ht
    change q / k ^ 2 * W t ^ 2 + T t ^ 2 ≤
      (q / k ^ 2 * W 0 ^ 2 + T 0 ^ 2) * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t) at h
    have hE (r : ℝ) : q / k ^ 2 * W r ^ 2 = X r ^ 2 := by
      rw [hinv, ← hRatio r]
      field_simp [hs.ne'] <;> ring
    simpa only [hE, hX₀, hT₀] using h

private theorem hilbert_fourier_flow {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H)
    (F : ℝ≥0 → ι → ℂ) (hF : ∀ i, Continuous (fun t => F t i))
    (B : ι → ℝ) (hB : Summable B) (hBpos : ∀ i, 0 ≤ B i)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ t i, ‖F t i‖ ^ 2 ≤ B i * Real.exp (C * t)) :
    ∃ U : ℝ≥0 → H, Continuous U ∧ (∀ t i, b.repr (U t) i = F t i) ∧
      ∀ t, HasSum (fun i => F t i • b i) (U t) := by
  let coeff (t : ℝ≥0) : ℓ²(ι, ℂ) :=
    ⟨F t, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 (by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact (hB.mul_right _).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => hBound t i))⟩
  let U := fun t => b.repr.symm (coeff t)
  refine ⟨U, ?_, ?_, fun t => b.hasSum_repr_symm (coeff t)⟩
  · have hnorm (s t : ℝ≥0) :
        ‖U t - U s‖ ^ 2 = ∑' i, ‖F t i - F s i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (coeff t - coeff s)
      change ‖b.repr.symm (coeff t) - b.repr.symm (coeff s)‖ ^ 2 = _
      rw [← map_sub, b.repr.symm.norm_map]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
    rw [continuous_iff_continuousAt]
    intro s
    let E := Real.exp (C * ((s : ℝ) + 1))
    have hdom : ∀ᶠ t in 𝓝 s, ∀ i, ‖‖F t i - F s i‖ ^ 2‖ ≤ 4 * (B i * E) := by
      have hnear : ∀ᶠ t : ℝ≥0 in 𝓝 s, (t : ℝ) < (s : ℝ) + 1 :=
        continuous_subtypeVal.continuousAt.eventually_lt continuousAt_const
          (lt_add_of_pos_right (s : ℝ) zero_lt_one)
      filter_upwards [hnear] with t ht i
      have hFt := (hBound t i).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hC)) (hBpos i))
      have hs : (s : ℝ) ≤ (s : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hFs := (hBound s i).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC)) (hBpos i))
      have hnormSub := norm_sub_le (F t i) (F s i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnormSub 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq.trans (by nlinarith [sq_nonneg (‖F t i‖ - ‖F s i‖)])
    have hT : Tendsto (fun t : ℝ≥0 => ∑' i, ‖F t i - F s i‖ ^ 2) (𝓝 s) (𝓝 0) := by
      have hc (i : ι) : Continuous (fun t => ‖F t i - F s i‖ ^ 2) :=
        ((hF i).sub continuous_const).norm.pow 2
      simpa using tendsto_tsum_of_dominated_convergence ((hB.mul_right E).mul_left 4)
        (fun i => (hc i).continuousAt.tendsto) hdom
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp hT).2 _ (sq_pos_of_pos hε)] with t ht
    rwa [← hnorm s t, sq_lt_sq₀ (norm_nonneg _) hε.le, ← dist_eq_norm] at ht
  · intro t i
    simp [U, coeff]

/-- Physical horizontal wavenumber on a normalized product torus. -/
def rayleighLayerHorizontal (step : ℝ) (j : Fin 2 → ℤ) : ℝ := step * (j 0 : ℝ)

/-- Physical vertical wavenumber on the reflected unit layer. -/
noncomputable def rayleighLayerVertical (j : Fin 2 → ℤ) : ℝ := Real.pi * (j 1 : ℝ)

/-- The kinetic-normalization multipliers for horizontal and vertical velocity. -/
noncomputable def rayleighLayerVelocity (step : ℝ) (j : Fin 2 → ℤ) : ℝ × ℝ :=
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  let d := Real.sqrt (x ^ 2 + z ^ 2)
  (-(z * (x / |x|)) / d, |x| / d)

/-- Reconstruct the solenoidal planar velocity and temperature on the product torus.
The input `v₀` is the normalized longitudinal amplitude and `θ₀` is temperature.
Vanishing coefficients on the excluded axes express membership in the active sector. -/
theorem rayleigh_benard_product_torus_active_ivp (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (v₀ θ₀ : FourierLayer)
    (hSupport : ∀ j : Fin 2 → ℤ, j 0 = 0 ∨ j 1 = 0 →
      mFourierBasis.repr v₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) :
    ∃ (A B : (Fin 2 → ℤ) → ℝ → ℂ) (u w θ : ℝ≥0 → FourierLayer),
      (∀ j, A j 0 = mFourierBasis.repr v₀ j ∧ B j 0 = mFourierBasis.repr θ₀ j) ∧
      (∀ j, j 0 ≠ 0 → j 1 ≠ 0 → ∀ t,
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        let s := (rayleighLayerVelocity step j).2
        HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
          (((Pr * Ra * s : ℝ) : ℂ) * B j t)) t ∧
        HasDerivAt (B j) ((s : ℂ) * A j t - (q : ℂ) * B j t) t) ∧
      (∀ j t, 0 ≤ t →
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖B j t‖ ^ 2 ≤
          (‖mFourierBasis.repr v₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous w ∧ Continuous θ ∧ θ 0 = θ₀ ∧
      ∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (u t) j = ((rayleighLayerVelocity step j).1 : ℂ) * A j t ∧
        mFourierBasis.repr (w t) j = ((rayleighLayerVelocity step j).2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = B j t ∧
        (rayleighLayerHorizontal step j : ℂ) * mFourierBasis.repr (u t) j +
          (rayleighLayerVertical j : ℂ) * mFourierBasis.repr (w t) j = 0 := by
  let basis := mFourierBasis (d := Fin 2)
  let vCoeff := basis.repr v₀
  let θCoeff := basis.repr θ₀
  let C := |Pr * Ra + 1|
  let Bound := fun j => ‖vCoeff j‖ ^ 2 + ‖θCoeff j‖ ^ 2
  have hBound : Summable Bound := by
    have hv := (lp.memℓp vCoeff).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hθ := (lp.memℓp θCoeff).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [Bound, ENNReal.toReal_ofNat, Real.rpow_two] using hv.add hθ
  have hBoundPos (j : Fin 2 → ℤ) : 0 ≤ Bound j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hOneMode (j : Fin 2 → ℤ) :
      ∃ A B : ℝ → ℂ, A 0 = vCoeff j ∧ B 0 = θCoeff j ∧
        Continuous A ∧ Continuous B ∧
        (j 0 ≠ 0 → j 1 ≠ 0 → ∀ t,
          let x := rayleighLayerHorizontal step j
          let z := rayleighLayerVertical j
          let q := x ^ 2 + z ^ 2
          let s := (rayleighLayerVelocity step j).2
          HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * B t) t ∧
          HasDerivAt B ((s : ℂ) * A t - (q : ℂ) * B t) t) ∧
        ∀ t ≥ 0,
          let q := rayleighLayerHorizontal step j ^ 2 + rayleighLayerVertical j ^ 2
          ‖A t‖ ^ 2 + ‖B t‖ ^ 2 ≤ Bound j * Real.exp ((C - 2 * min Pr 1 * q) * t) := by
    by_cases ha : j 0 ≠ 0 ∧ j 1 ≠ 0
    · let x := rayleighLayerHorizontal step j
      let z := rayleighLayerVertical j
      let n := (j 1).natAbs
      let q := x ^ 2 + z ^ 2
      let s := (rayleighLayerVelocity step j).2
      have hx : 0 < |x| := abs_pos.mpr (mul_ne_zero hStep.ne' (Int.cast_ne_zero.mpr ha.1))
      have hz : (n : ℝ) = |(j 1 : ℝ)| := by
        change ((j 1).natAbs : ℝ) = |(j 1 : ℝ)|
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hq : |x| ^ 2 + ((n : ℝ) * Real.pi) ^ 2 = q := by
        rw [hz, sq_abs, mul_pow, sq_abs]
        dsimp only [q, z, rayleighLayerVertical]
        ring
      obtain ⟨Ar, Br, hAr, hBr, hDr, hr⟩ :=
        normalized_real_mode_ivp |x| Pr Ra (vCoeff j).re (θCoeff j).re hx n
      obtain ⟨Ai, Bi, hAi, hBi, hDi, hi⟩ :=
        normalized_real_mode_ivp |x| Pr Ra (vCoeff j).im (θCoeff j).im hx n
      dsimp only at hDr hDi hr hi
      rw [hq] at hDr hDi hr hi
      let A := fun t => (Ar t : ℂ) + (Ai t : ℂ) * Complex.I
      let B := fun t => (Br t : ℂ) + (Bi t : ℂ) * Complex.I
      have hD (t : ℝ) :
          HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * B t) t ∧
          HasDerivAt B ((s : ℂ) * A t - (q : ℂ) * B t) t := by
        have combine {R I : ℝ → ℝ} {r i : ℝ} (hR : HasDerivAt R r t) (hI : HasDerivAt I i t) :
            HasDerivAt (fun t => (R t : ℂ) + (I t : ℂ) * Complex.I)
              ((r : ℂ) + (i : ℂ) * Complex.I) t :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hR).add
            ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hI).mul_const Complex.I)
        have hd₁ := hDr t
        have hd₂ := hDi t
        change (HasDerivAt Ar (-(Pr * q) * Ar t + Pr * Ra * s * Br t) t ∧
          HasDerivAt Br (s * Ar t - q * Br t) t) at hd₁
        change (HasDerivAt Ai (-(Pr * q) * Ai t + Pr * Ra * s * Bi t) t ∧
          HasDerivAt Bi (s * Ai t - q * Bi t) t) at hd₂
        exact ⟨(combine hd₁.1 hd₂.1).congr_deriv (by dsimp [A, B]; push_cast; ring),
          (combine hd₁.2 hd₂.2).congr_deriv (by dsimp [A, B]; push_cast; ring)⟩
      have hA₀ : A 0 = vCoeff j := by simp [A, hAr, hAi, Complex.re_add_im]
      have hB₀ : B 0 = θCoeff j := by simp [B, hBr, hBi, Complex.re_add_im]
      refine ⟨A, B, hA₀, hB₀, continuous_iff_continuousAt.mpr (fun t => (hD t).1.continuousAt),
        continuous_iff_continuousAt.mpr (fun t => (hD t).2.continuousAt),
        fun _ _ t => hD t, ?_⟩
      intro t ht
      change ‖A t‖ ^ 2 + ‖B t‖ ^ 2 ≤ Bound j * Real.exp ((C - 2 * min Pr 1 * q) * t)
      simp only [A, B, Bound, Complex.sq_norm, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add,
        add_zero, mul_one, sub_zero]
      nlinarith only [hr t ht, hi t ht]
    · have hAxes : j 0 = 0 ∨ j 1 = 0 := by
        by_cases h : j 0 = 0
        · exact Or.inl h
        · exact Or.inr (by by_contra hn; exact ha ⟨h, hn⟩)
      obtain ⟨hA, hB⟩ := hSupport j hAxes
      change vCoeff j = 0 at hA
      change θCoeff j = 0 at hB
      refine ⟨fun _ => 0, fun _ => 0, hA.symm, hB.symm, continuous_const, continuous_const,
        fun hj₀ hj₁ => (ha ⟨hj₀, hj₁⟩).elim, ?_⟩
      simp [Bound, hA, hB]
  choose A B hA₀ hB₀ hACont hBCont hAB hE using hOneMode
  have hEgrowth (j : Fin 2 → ℤ) (t : ℝ) (ht : 0 ≤ t) :
      ‖A j t‖ ^ 2 + ‖B j t‖ ^ 2 ≤ Bound j * Real.exp (C * t) := by
    have hm : 0 ≤ min Pr 1 := le_min hPr.le zero_le_one
    have h₀ : 0 ≤ 2 * min Pr 1 *
        (rayleighLayerHorizontal step j ^ 2 + rayleighLayerVertical j ^ 2) := by positivity
    exact (hE j t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ h₀) ht)) (hBoundPos j))
  let vel := rayleighLayerVelocity step
  have hMul (j : Fin 2 → ℤ) : |(vel j).1| ≤ 1 ∧ |(vel j).2| ≤ 1 := by
    let x := rayleighLayerHorizontal step j
    let z := rayleighLayerVertical j
    let q := x ^ 2 + z ^ 2
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hx : |x| ≤ Real.sqrt q :=
      abs_le_of_sq_le_sq (by rw [Real.sq_sqrt hq]; exact le_add_of_nonneg_right (sq_nonneg _))
        (Real.sqrt_nonneg _)
    have hz : |z| ≤ Real.sqrt q :=
      abs_le_of_sq_le_sq (by rw [Real.sq_sqrt hq]; exact le_add_of_nonneg_left (sq_nonneg _))
        (Real.sqrt_nonneg _)
    have hsign : |(x / |x|)| ≤ 1 := by
      rw [abs_div, abs_abs]
      exact div_le_one_of_le₀ le_rfl (abs_nonneg _)
    change |-(z * (x / |x|)) / Real.sqrt q| ≤ 1 ∧ |(|x| / Real.sqrt q)| ≤ 1
    constructor
    · rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ ((mul_le_of_le_one_right (abs_nonneg _) hsign).trans hz)
        (Real.sqrt_nonneg _)
    · rw [abs_div, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ hx (Real.sqrt_nonneg _)
  have hRecon (d : (Fin 2 → ℤ) → ℝ) (hd : ∀ j, |d j| ≤ 1) :
      ∃ U : ℝ≥0 → FourierLayer, Continuous U ∧
        ∀ t j, basis.repr (U t) j = (d j : ℂ) * A j t := by
    have hdBound (t : ℝ≥0) (j : Fin 2 → ℤ) :
        ‖(d j : ℂ) * A j t‖ ^ 2 ≤ Bound j * Real.exp (C * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd j)) 2).trans
        ((le_add_of_nonneg_right (sq_nonneg (‖B j t‖))).trans (hEgrowth j t t.2))
    obtain ⟨U, hU, hUrepr, _⟩ :=
      hilbert_fourier_flow basis (fun t j => (d j : ℂ) * A j t)
        (fun j => continuous_const.mul ((hACont j).comp continuous_subtypeVal))
        Bound hBound hBoundPos C (abs_nonneg _) hdBound
    exact ⟨U, hU, hUrepr⟩
  obtain ⟨u, hu, hU⟩ := hRecon (fun j => (vel j).1) (fun j => (hMul j).1)
  obtain ⟨w, hw, hW⟩ := hRecon (fun j => (vel j).2) (fun j => (hMul j).2)
  obtain ⟨θ, hθ, hΘ, _⟩ := hilbert_fourier_flow basis (fun t j => B j t)
    (fun j => (hBCont j).comp continuous_subtypeVal) Bound hBound hBoundPos C (abs_nonneg _)
    (fun t j => (le_add_of_nonneg_left (sq_nonneg (‖A j t‖))).trans (hEgrowth j t t.2))
  have hθ₀ : θ 0 = θ₀ := by
    apply basis.repr.injective
    ext j
    rw [hΘ]
    exact hB₀ j
  refine ⟨A, B, u, w, θ, fun j => ⟨hA₀ j, hB₀ j⟩, hAB, hE, hu, hw, hθ, hθ₀, ?_⟩
  intro t j
  refine ⟨hU t j, hW t j, hΘ t j, ?_⟩
  change (rayleighLayerHorizontal step j : ℂ) * basis.repr (u t) j +
    (rayleighLayerVertical j : ℂ) * basis.repr (w t) j = 0
  rw [hU, hW]
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  have hDiv : x * (vel j).1 + z * (vel j).2 = 0 := by
    change x * (-(z * (x / |x|)) / Real.sqrt (x ^ 2 + z ^ 2)) +
      z * (|x| / Real.sqrt (x ^ 2 + z ^ 2)) = 0
    by_cases hx : x = 0
    · simp [hx]
    have hq : 0 < x ^ 2 + z ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    field_simp [(abs_pos.mpr hx).ne', (Real.sqrt_pos.mpr hq).ne']
    linear_combination z * sq_abs x
  have hDivC : (x : ℂ) * ((vel j).1 : ℂ) + (z : ℂ) * ((vel j).2 : ℂ) = 0 := by
    exact_mod_cast hDiv
  calc
    _ = ((x : ℂ) * ((vel j).1 : ℂ) + (z : ℂ) * ((vel j).2 : ℂ)) * A j t := by ring
    _ = _ := by rw [hDivC, zero_mul]

/-- The pressure multiplier obtained by solving the Poisson equation in the gauge with
zero pressure at frequency zero. -/
noncomputable def rayleighLayerPressureMultiplier (step Pr Ra : ℝ) (j : Fin 2 → ℤ) : ℂ :=
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  ((-(Pr * Ra * z / (x ^ 2 + z ^ 2)) : ℝ) : ℂ) * Complex.I

private noncomputable def rayleighFourierMultiplier {ι : Type*} (c : ι → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ j, ‖c j‖ ≤ M) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) := by
  let L : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) := {
    toFun := fun f => ⟨fun j => c j * f j, (lp.memℓp ((M : ℂ) • f)).mono' (fun j => by
      change ‖c j * f j‖ ≤ ‖(M : ℂ) * f j‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _))⟩
    map_add' := fun f g => by
      apply lp.ext
      funext j
      change c j * (f j + g j) = c j * f j + c j * g j
      exact mul_add _ _ _
    map_smul' := fun a f => by
      apply lp.ext
      funext j
      change c j * (a * f j) = a * (c j * f j)
      ring }
  refine L.mkContinuous M (fun f => ?_)
  have hNorm : ‖L f‖ ≤ ‖(M : ℂ) • f‖ := by
    refine lp.norm_mono (by norm_num) (fun j => ?_)
    change ‖c j * f j‖ ≤ ‖(M : ℂ) * f j‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] using hNorm

private theorem rayleighLayerPressureMultiplier_bound (step Pr Ra : ℝ) (j : Fin 2 → ℤ) :
    ‖rayleighLayerPressureMultiplier step Pr Ra j‖ ≤ |Pr * Ra| / Real.pi := by
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  let q := x ^ 2 + z ^ 2
  change ‖((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I‖ ≤ _
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  by_cases hj : j 1 = 0
  · have hz : z = 0 := by simp [z, rayleighLayerVertical, hj]
    rw [hz, mul_zero, zero_div, abs_zero]
    positivity
  have hzi : (1 : ℝ) ≤ |(j 1 : ℝ)| := by
    have hNat : 1 ≤ (j 1).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hj)
    have hInt : (1 : ℤ) ≤ ((j 1).natAbs : ℤ) := by exact_mod_cast hNat
    rw [Int.natCast_natAbs] at hInt
    exact_mod_cast hInt
  have hz : Real.pi ≤ |z| := by
    dsimp only [z, rayleighLayerVertical]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_right Real.pi_pos.le hzi
  have hq : 0 < q := by
    have hz₀ : z ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hj)
    exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hz₀)
  rw [abs_div, abs_mul, abs_of_pos hq, mul_div_assoc,
    show |Pr * Ra| / Real.pi = |Pr * Ra| * (1 / Real.pi) by rw [mul_one_div]]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply (div_le_div_iff₀ hq Real.pi_pos).mpr
  have hzz : |z| * Real.pi ≤ z ^ 2 := by
    calc
      _ ≤ |z| * |z| := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = _ := by rw [← sq, sq_abs]
  simpa using hzz.trans (le_add_of_nonneg_left (sq_nonneg x))

/-- Every continuous product-torus temperature trajectory has a continuous pressure
trajectory whose Fourier coefficients solve the pressure Poisson equation. -/
theorem rayleigh_benard_product_torus_pressure (step Pr Ra : ℝ)
    (θ : ℝ≥0 → FourierLayer) (hθ : Continuous θ) :
    ∃ p : ℝ≥0 → FourierLayer, Continuous p ∧
      ∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (p t) j =
          rayleighLayerPressureMultiplier step Pr Ra j * mFourierBasis.repr (θ t) j := by
  let basis := mFourierBasis (d := Fin 2)
  let L := rayleighFourierMultiplier (rayleighLayerPressureMultiplier step Pr Ra)
    (|Pr * Ra| / Real.pi) (by positivity) (rayleighLayerPressureMultiplier_bound step Pr Ra)
  let p := fun t => basis.repr.symm (L (basis.repr (θ t)))
  refine ⟨p, basis.repr.symm.continuous.comp (L.continuous.comp (basis.repr.continuous.comp hθ)), ?_⟩
  intro t j
  change basis.repr (p t) j = _
  simp only [p, LinearIsometryEquiv.apply_symm_apply]
  rfl

end Coelestis.ContinuumMechanics
