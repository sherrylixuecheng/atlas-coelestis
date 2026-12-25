import Coelestis.Microstructure.KohnOttoTorusCoarsening

/-!
# MK-15 · Kohn–Otto coarsening from the `Ḣ⁻¹` gradient-flow structure

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure, and
the negative Sobolev norm `‖f‖_{Ḣ⁻¹} = (∑_{k ≠ 0} |f̂_k|² / (4π²|k|²))^{1/2}` (`torusHMinusOneNorm`).

Results.
* `torusHMinusOneNorm_add_le`, `torusHMinusOneNorm_smul`: the `Ḣ⁻¹` norm is a seminorm on continuous
  fields (Minkowski via Cauchy–Schwarz on the weighted Fourier coefficients).
* `torusHMinusOneNorm_deriv_le`: if a path `t ↦ u(t)` of continuous fields has velocity `v(t)` in the
  `Ḣ⁻¹` sense (the `Ḣ⁻¹` norm of the difference quotient minus `v(t)` tends to `0`) and
  `L(t) = ‖u(t)‖_{Ḣ⁻¹}` is differentiable at `t`, then `|L'(t)| ≤ ‖v(t)‖_{Ḣ⁻¹}`.
* `gradientFlow_dissipation`: with the energy dissipation identity `E'(t) = -‖v(t)‖²_{Ḣ⁻¹}` this
  gives `(L')² ≤ -E'`.
* `chTorus_coarsening_gradientFlow`: Kohn–Otto's coarsening bound with the dissipation identity in
  place of the inequality `(L')² ≤ -E'`.

Assumption kept explicit: the dissipation identity `E'(t) = -‖∂ₜu‖²_{Ḣ⁻¹}` itself. For a smooth
Cahn–Hilliard solution `∂ₜu = Δμ`, `μ = -ε²Δu + W'(u)`, it follows by differentiating the energy
under the integral and integrating by parts on the torus; that PDE computation is not formalized
here.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusGradientFlow :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusGradientFlow :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusGradientFlow :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

private theorem torus_integrable_of_continuous {f : UnitAddTorus d → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- complexification as a continuous map -/
private def cplx (u : UnitAddTorus d → ℝ) (hu : Continuous u) : C(UnitAddTorus d, ℂ) :=
  ⟨fun y => (u y : ℂ), Complex.continuous_ofReal.comp hu⟩

private theorem parseval_sq' (u : UnitAddTorus d → ℝ) (hu : Continuous u) :
    HasSum (fun k => ‖mFourierCoeff (fun y => (u y : ℂ)) k‖ ^ 2) (∫ y, u y ^ 2) := by
  have h := hasSum_sq_mFourierCoeff ((cplx u hu).toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [(cplx u hu).coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)] with y h1
  rw [h1]
  simp [cplx]

private theorem one_le_sum_sq_of_ne_zero {k : d → ℤ} (hk : k ≠ 0) : 1 ≤ ∑ j, ((k j : ℝ)) ^ 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; exact hk (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k j ^ 2 := by nlinarith [sq_nonneg (k j), Int.one_le_abs hj, sq_abs (k j)]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- Weight of the `k`-th mode in the `Ḣ⁻¹` norm (zero for `k = 0`). -/
private def hwt (k : d → ℤ) : ℝ := 1 / (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2)

private theorem hwt_nonneg (k : d → ℤ) : 0 ≤ hwt k := by unfold hwt; positivity

private theorem hwt_le_one (k : d → ℤ) : hwt k ≤ 1 := by
  by_cases hk : k = 0
  · simp [hwt, hk]
  · have hq := one_le_sum_sq_of_ne_zero hk
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    unfold hwt
    rw [div_le_one (by positivity)]; nlinarith

private theorem norm_eq_sqrt (f : UnitAddTorus d → ℝ) :
    torusHMinusOneNorm f =
      Real.sqrt (∑' k, ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 * hwt k) := by
  unfold torusHMinusOneNorm hwt
  congr 1; congr 1; funext k; rw [mul_one_div]

private theorem summable_wt (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    Summable (fun k => ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 * hwt k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (hwt_nonneg k))
    (fun k => mul_le_of_le_one_right (sq_nonneg _) (hwt_le_one k)) (parseval_sq' f hf).summable

private theorem coeff_lin (f g : UnitAddTorus d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (k : d → ℤ) :
    mFourierCoeff (fun y => ((a * f y + b * g y : ℝ) : ℂ)) k =
      (a : ℂ) * mFourierCoeff (fun y => (f y : ℂ)) k + (b : ℂ) * mFourierCoeff (fun y => (g y : ℂ)) k := by
  have cf : Continuous fun y => mFourier (-k) y * (f y : ℂ) :=
    (mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp hf)
  have cg : Continuous fun y => mFourier (-k) y * (g y : ℂ) :=
    (mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp hg)
  have i1 : Integrable (fun y => (a : ℂ) * (mFourier (-k) y * (f y : ℂ))) :=
    (continuous_const.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun y => (b : ℂ) * (mFourier (-k) y * (g y : ℂ))) :=
    (continuous_const.mul cg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mFourierCoeff, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  push_cast; ring

/-- Homogeneity of the `Ḣ⁻¹` norm. -/
theorem torusHMinusOneNorm_smul (f : UnitAddTorus d → ℝ) (hf : Continuous f) (c : ℝ) :
    torusHMinusOneNorm (fun y => c * f y) = |c| * torusHMinusOneNorm f := by
  have e : (fun y => c * f y) = fun y => c * f y + 0 * f y := by funext y; ring
  rw [e, norm_eq_sqrt, norm_eq_sqrt]
  have hk : ∀ k, ‖mFourierCoeff (fun y => ((c * f y + 0 * f y : ℝ) : ℂ)) k‖ ^ 2 * hwt k =
      c ^ 2 * (‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 * hwt k) := by
    intro k
    rw [coeff_lin f f hf hf c 0 k]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hk]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for the `Ḣ⁻¹` norm of continuous fields. -/
theorem torusHMinusOneNorm_add_le (f g : UnitAddTorus d → ℝ) (hf : Continuous f)
    (hg : Continuous g) :
    torusHMinusOneNorm (fun y => f y + g y) ≤ torusHMinusOneNorm f + torusHMinusOneNorm g := by
  set F := fun k => mFourierCoeff (fun y => (f y : ℂ)) k
  set G := fun k => mFourierCoeff (fun y => (g y : ℂ)) k
  set A : (d → ℤ) → ℝ := fun k => ‖F k‖ * Real.sqrt (hwt k) with hA
  set B : (d → ℤ) → ℝ := fun k => ‖G k‖ * Real.sqrt (hwt k) with hB
  have hA0 : ∀ k, 0 ≤ A k := fun k => by positivity
  have hB0 : ∀ k, 0 ≤ B k := fun k => by positivity
  have hAsq : ∀ k, A k ^ 2 = ‖F k‖ ^ 2 * hwt k := fun k => by
    rw [hA]; simp only; rw [mul_pow, Real.sq_sqrt (hwt_nonneg k)]
  have hBsq : ∀ k, B k ^ 2 = ‖G k‖ ^ 2 * hwt k := fun k => by
    rw [hB]; simp only; rw [mul_pow, Real.sq_sqrt (hwt_nonneg k)]
  have hsA : Summable fun k => A k ^ 2 := by simp_rw [hAsq]; exact summable_wt f hf
  have hsB : Summable fun k => B k ^ 2 := by simp_rw [hBsq]; exact summable_wt g hg
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hA0 hB0
    (by simpa only [Real.rpow_two] using hsA) (by simpa only [Real.rpow_two] using hsB)
  have hsAB := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two hA0 hB0
    (by simpa only [Real.rpow_two] using hsA) (by simpa only [Real.rpow_two] using hsB)
  simp only [Real.rpow_two] at hcs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hfg : ∀ y, ((f y + g y : ℝ) : ℂ) = (((1 : ℝ) * f y + (1 : ℝ) * g y : ℝ) : ℂ) := by
    intro y; simp
  have hterm : ∀ k, ‖mFourierCoeff (fun y => ((f y + g y : ℝ) : ℂ)) k‖ ^ 2 * hwt k ≤
      (A k + B k) ^ 2 := by
    intro k
    simp_rw [hfg]
    rw [coeff_lin f g hf hg 1 1 k]
    simp only [Complex.ofReal_one, one_mul]
    have h1 : ‖F k + G k‖ ≤ ‖F k‖ + ‖G k‖ := norm_add_le _ _
    have h2 : ‖F k + G k‖ ^ 2 ≤ (‖F k‖ + ‖G k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e : (A k + B k) ^ 2 = (‖F k‖ + ‖G k‖) ^ 2 * hwt k := by
      rw [hA, hB]; simp only
      rw [← add_mul, mul_pow, Real.sq_sqrt (hwt_nonneg k)]
    rw [e]; exact mul_le_mul_of_nonneg_right h2 (hwt_nonneg k)
  have hsum2 : Summable fun k => (A k + B k) ^ 2 := by
    have : (fun k => (A k + B k) ^ 2) = fun k => A k ^ 2 + 2 * (A k * B k) + B k ^ 2 := by
      funext k; ring
    rw [this]; exact (hsA.add (hsAB.mul_left 2)).add hsB
  have hle : ∑' k, ‖mFourierCoeff (fun y => ((f y + g y : ℝ) : ℂ)) k‖ ^ 2 * hwt k ≤
      (Real.sqrt (∑' k, A k ^ 2) + Real.sqrt (∑' k, B k ^ 2)) ^ 2 := by
    calc _ ≤ ∑' k, (A k + B k) ^ 2 :=
          (summable_wt _ (hf.add hg)).tsum_le_tsum hterm hsum2
      _ = ∑' k, A k ^ 2 + 2 * ∑' k, A k * B k + ∑' k, B k ^ 2 := by
          have : (fun k => (A k + B k) ^ 2) = fun k => A k ^ 2 + 2 * (A k * B k) + B k ^ 2 := by
            funext k; ring
          rw [this, (hsA.add (hsAB.mul_left 2)).tsum_add hsB, hsA.tsum_add (hsAB.mul_left 2),
            hsAB.tsum_mul_left]
      _ ≤ _ := by
          have hA' := Real.sq_sqrt
            (tsum_nonneg fun k => sq_nonneg (A k) : (0 : ℝ) ≤ ∑' k, A k ^ 2)
          have hB' := Real.sq_sqrt
            (tsum_nonneg fun k => sq_nonneg (B k) : (0 : ℝ) ≤ ∑' k, B k ^ 2)
          have hAn := Real.sqrt_nonneg (∑' k, A k ^ 2)
          have hBn := Real.sqrt_nonneg (∑' k, B k ^ 2)
          nlinarith
  have hfA : torusHMinusOneNorm f = Real.sqrt (∑' k, A k ^ 2) := by
    rw [norm_eq_sqrt]; congr 1; exact tsum_congr fun k => (hAsq k).symm
  have hgB : torusHMinusOneNorm g = Real.sqrt (∑' k, B k ^ 2) := by
    rw [norm_eq_sqrt]; congr 1; exact tsum_congr fun k => (hBsq k).symm
  rw [norm_eq_sqrt, hfA, hgB]
  calc Real.sqrt _ ≤ Real.sqrt ((Real.sqrt (∑' k, A k ^ 2) + Real.sqrt (∑' k, B k ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = _ := Real.sqrt_sq (by positivity)

private theorem norm_neg (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm (fun y => -f y) = torusHMinusOneNorm f := by
  have h := torusHMinusOneNorm_smul f hf (-1)
  simp only [neg_one_mul, abs_neg, abs_one, one_mul] at h
  exact h

/-- Reverse triangle inequality. -/
private theorem norm_sub_ge (f g : UnitAddTorus d → ℝ) (hf : Continuous f) (hg : Continuous g) :
    |torusHMinusOneNorm f - torusHMinusOneNorm g| ≤ torusHMinusOneNorm (fun y => f y - g y) := by
  have h1 := torusHMinusOneNorm_add_le (fun y => f y - g y) g (hf.sub hg) hg
  have h2 := torusHMinusOneNorm_add_le (fun y => g y - f y) f (hg.sub hf) hf
  simp only [sub_add_cancel] at h1 h2
  have e : torusHMinusOneNorm (fun y => g y - f y) = torusHMinusOneNorm (fun y => f y - g y) := by
    have := norm_neg (fun y => f y - g y) (hf.sub hg)
    rw [← this]; congr 1; funext y; ring
  rw [e] at h2
  rw [abs_le]; constructor <;> linarith

/-- The derivative of the `Ḣ⁻¹` length along a path is bounded by the `Ḣ⁻¹` norm of the velocity. -/
theorem torusHMinusOneNorm_deriv_le (u v : ℝ → UnitAddTorus d → ℝ) (t l : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0))
    (hL : HasDerivAt (fun s => torusHMinusOneNorm (u s)) l t) :
    |l| ≤ torusHMinusOneNorm (v t) := by
  have hslope := hL.tendsto_slope_zero
  have habs : Tendsto (fun h : ℝ => |h⁻¹ • (torusHMinusOneNorm (u (t + h)) - torusHMinusOneNorm (u t))|)
      (𝓝[≠] 0) (𝓝 |l|) := hslope.abs
  have hbound : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y) +
      torusHMinusOneNorm (v t)) (𝓝[≠] 0) (𝓝 (0 + torusHMinusOneNorm (v t))) :=
    hVel.add tendsto_const_nhds
  rw [zero_add] at hbound
  refine le_of_tendsto_of_tendsto habs hbound ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  have hq : Continuous fun y => (u (t + h) y - u t y) / h := ((hu _).sub (hu t)).div_const h
  have step1 : |h⁻¹ • (torusHMinusOneNorm (u (t + h)) - torusHMinusOneNorm (u t))| ≤
      torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h) := by
    rw [smul_eq_mul, abs_mul, abs_inv]
    have e : (fun y => (u (t + h) y - u t y) / h) = fun y => h⁻¹ * (u (t + h) y - u t y) := by
      funext y; ring
    rw [e, torusHMinusOneNorm_smul (fun y => u (t + h) y - u t y) ((hu _).sub (hu t)), abs_inv]
    exact mul_le_mul_of_nonneg_left (norm_sub_ge _ _ (hu _) (hu t)) (by positivity)
  have step2 := torusHMinusOneNorm_add_le (fun y => (u (t + h) y - u t y) / h - v t y) (v t)
    (hq.sub hv) hv
  simp only [sub_add_cancel] at step2
  linarith

/-- The `Ḣ⁻¹` gradient-flow dissipation identity implies the Kohn–Otto dissipation inequality. -/
theorem gradientFlow_dissipation (u v : ℝ → UnitAddTorus d → ℝ) (t l e : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0))
    (hL : HasDerivAt (fun s => torusHMinusOneNorm (u s)) l t)
    (hEnergy : e = -torusHMinusOneNorm (v t) ^ 2) :
    l ^ 2 ≤ -e := by
  have h := torusHMinusOneNorm_deriv_le u v t l hu hv hVel hL
  rw [hEnergy, neg_neg, ← sq_abs l]
  exact pow_le_pow_left₀ (abs_nonneg l) h 2

/-- **Kohn–Otto coarsening bound** on the `d`-torus from the `Ḣ⁻¹` gradient-flow structure:
the dissipation inequality of `chTorus_coarsening` is replaced by the energy dissipation identity
`E'(t) = -‖∂ₜu‖²_{Ḣ⁻¹}` and the velocity `∂ₜu` in the `Ḣ⁻¹` sense. -/
theorem chTorus_coarsening_gradientFlow [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u v : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : ∀ t ∈ Icc 0 T, Continuous (v t))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x w : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • w))) (∑ j, γ t (torusProj x) j * w j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hVel : ∀ t ∈ Icc 0 T,
      Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
        (𝓝[≠] 0) (𝓝 0))
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hEnergy : ∀ t ∈ Icc 0 T, e t = -torusHMinusOneNorm (v t) ^ 2)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening hε hT u γ e l (fun t _ => hu t) hγ hGrad hMean hEc hEd hLd
    (fun t ht => gradientFlow_dissipation u v t (l t) (e t) hu (hv t ht) (hVel t ht) (hLd t ht)
      (hEnergy t ht)) hSmall hLong

end Coelestis.Microstructure
