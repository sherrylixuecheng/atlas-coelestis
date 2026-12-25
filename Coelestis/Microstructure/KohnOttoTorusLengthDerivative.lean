import Coelestis.Microstructure.KohnOttoTorusDissipation

/-!
# MK-15 · Differentiability of the `Ḣ⁻¹` length along a path on the `d`-torus

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure and
the negative Sobolev norm `L(f) = ‖f‖_{Ḣ⁻¹}` (`torusHMinusOneNorm`), defined from the Fourier
coefficients with weight `1/(4π²|k|²)` (the `k = 0` term is zero).

Results.
* `torusHMinusOneInner`: the `Ḣ⁻¹` inner product `⟨f, g⟩ = Σ_k Re(conj f̂_k ĝ_k)/(4π²|k|²)`.
* `torusHMinusOneNorm_sq_add_smul`: for continuous `f, g` and real `h`,
  `‖f + h g‖² = ‖f‖² + 2h⟨f, g⟩ + h²‖g‖²` (termwise in Fourier space, summability from
  Parseval).
* `torusHMinusOneNorm_hasDerivAt`: if a path `t ↦ u(t)` of continuous fields has velocity `v(t)`
  in the `Ḣ⁻¹` sense at `t` and `L(u(t)) ≠ 0`, then `s ↦ L(u(s))` is differentiable at `t` with
  derivative `⟨u(t), v(t)⟩ / L(u(t))`. Proof: `s ↦ L(u(t) + (s-t) v(t))` is the square root of a
  quadratic polynomial that is positive at `s = t`, and `L(u(s))` differs from it by at most
  `|s - t| · ‖(u(s) - u(t))/(s - t) - v(t)‖_{Ḣ⁻¹} = o(s - t)` (triangle inequality).
* `chTorus_coarsening_cahnHilliard_smooth`: Kohn–Otto's coarsening bound for smooth
  Cahn–Hilliard solutions with zero initial mean, with the differentiability hypothesis on
  `L(t)` of `chTorus_coarsening_cahnHilliard` removed. `L(t) > 0` on `[0, T]` follows from the
  interpolation `E L ≥ c ε` and the monotonicity of `E` (dissipation identity), so the previous
  result applies.

Assumptions: those of `chTorus_coarsening_cahnHilliard` except the differentiability of `L`:
existence and regularity of the smooth solution are hypotheses.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions; nonzero mean (see
`KohnOttoTorusGeneralMean`); other potentials and mobilities.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusLengthDerivative :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusLengthDerivative :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusLengthDerivative :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- The `Ḣ⁻¹` inner product on the unit torus, via Fourier coefficients (the `k = 0` term is
zero). -/
def torusHMinusOneInner (f g : UnitAddTorus d → ℝ) : ℝ :=
  ∑' k : d → ℤ, (conj (mFourierCoeff (fun y => (f y : ℂ)) k) *
    mFourierCoeff (fun y => (g y : ℂ)) k).re / (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2)

/-- complexification as a continuous map -/
private def cplx (u : UnitAddTorus d → ℝ) (hu : Continuous u) : C(UnitAddTorus d, ℂ) :=
  ⟨fun y => (u y : ℂ), Complex.continuous_ofReal.comp hu⟩

private theorem parseval_sq (u : UnitAddTorus d → ℝ) (hu : Continuous u) :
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

/-- Dividing by the `Ḣ⁻¹` weight denominator does not increase absolute values. -/
private theorem abs_div_weight_le (x : ℝ) (k : d → ℤ) :
    |x / (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2)| ≤ |x| := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hq := one_le_sum_sq_of_ne_zero hk
    rw [abs_div]
    refine div_le_self (abs_nonneg _) ?_
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]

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

private theorem norm_sq_eq_tsum (f : UnitAddTorus d → ℝ) :
    torusHMinusOneNorm f ^ 2 = ∑' k, ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) := by
  unfold torusHMinusOneNorm
  exact Real.sq_sqrt (tsum_nonneg fun k => by positivity)

private theorem summable_wt (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    Summable (fun k => ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2)) := by
  refine Summable.of_norm_bounded (parseval_sq f hf).summable fun k => ?_
  rw [Real.norm_eq_abs]
  refine (abs_div_weight_le _ k).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]

/-- **Quadratic expansion of the `Ḣ⁻¹` norm**: `‖f + h g‖² = ‖f‖² + 2h⟨f, g⟩ + h²‖g‖²`. -/
theorem torusHMinusOneNorm_sq_add_smul (f g : UnitAddTorus d → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ℝ) :
    torusHMinusOneNorm (fun y => f y + h * g y) ^ 2 =
      torusHMinusOneNorm f ^ 2 + 2 * h * torusHMinusOneInner f g +
        h ^ 2 * torusHMinusOneNorm g ^ 2 := by
  set q : (d → ℤ) → ℝ := fun k => 4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2 with hq
  set F := fun k => mFourierCoeff (fun y => (f y : ℂ)) k with hF
  set G := fun k => mFourierCoeff (fun y => (g y : ℂ)) k with hG
  have hcoef : ∀ k, mFourierCoeff (fun y => ((f y + h * g y : ℝ) : ℂ)) k = F k + (h : ℂ) * G k := by
    intro k
    have e : (fun y => ((f y + h * g y : ℝ) : ℂ)) = fun y => (((1 : ℝ) * f y + h * g y : ℝ) : ℂ) := by
      funext y; simp
    rw [e, coeff_lin f g hf hg 1 h k]
    simp [hF, hG]
  have hterm : ∀ k, ‖F k + (h : ℂ) * G k‖ ^ 2 =
      ‖F k‖ ^ 2 + 2 * h * (conj (F k) * G k).re + h ^ 2 * ‖G k‖ ^ 2 := by
    intro k
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have s1 : Summable fun k => ‖F k‖ ^ 2 / q k := summable_wt f hf
  have s3 : Summable fun k => ‖G k‖ ^ 2 / q k := summable_wt g hg
  have s2 : Summable fun k => (conj (F k) * G k).re / q k := by
    refine Summable.of_norm_bounded
      (((parseval_sq f hf).summable.add (parseval_sq g hg).summable)) fun k => ?_
    rw [Real.norm_eq_abs]
    refine (abs_div_weight_le _ k).trans ?_
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖F k‖ - ‖G k‖), norm_nonneg (F k), norm_nonneg (G k)]
  have hInner : torusHMinusOneInner f g = ∑' k, (conj (F k) * G k).re / q k := rfl
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, norm_sq_eq_tsum, hInner]
  have e : ∀ k, ‖mFourierCoeff (fun y => ((f y + h * g y : ℝ) : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) =
      ‖F k‖ ^ 2 / q k + (2 * h) * ((conj (F k) * G k).re / q k) + h ^ 2 * (‖G k‖ ^ 2 / q k) := by
    intro k
    rw [hcoef, hterm]
    simp only [hq]
    ring
  rw [tsum_congr e, (s1.add (s2.mul_left _)).tsum_add (s3.mul_left _), s1.tsum_add (s2.mul_left _),
    s2.tsum_mul_left, s3.tsum_mul_left]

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

/-- **Differentiability of the `Ḣ⁻¹` length** along a path with an `Ḣ⁻¹` velocity, where the
length is nonzero: `d/dt ‖u(t)‖_{Ḣ⁻¹} = ⟨u(t), v(t)⟩_{Ḣ⁻¹} / ‖u(t)‖_{Ḣ⁻¹}`. -/
theorem torusHMinusOneNorm_hasDerivAt (u v : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0))
    (hpos : torusHMinusOneNorm (u t) ≠ 0) :
    HasDerivAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) t := by
  set Lt := torusHMinusOneNorm (u t) with hLt
  set G := torusHMinusOneInner (u t) (v t) with hG
  set Lv := torusHMinusOneNorm (v t) with hLv
  -- the comparison path along the tangent line
  set φ : ℝ → ℝ := fun s => torusHMinusOneNorm (fun y => u t y + (s - t) * v t y) with hφ
  set P : ℝ → ℝ := fun s => Lt ^ 2 + 2 * (s - t) * G + (s - t) ^ 2 * Lv ^ 2 with hP
  have hφP : φ = fun s => Real.sqrt (P s) := by
    funext s
    have h := torusHMinusOneNorm_sq_add_smul (u t) (v t) (hu t) hv (s - t)
    have h0 : 0 ≤ φ s := by
      simp only [hφ]; unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
    rw [← Real.sqrt_sq h0]
    congr 1
  have hPd : HasDerivAt P (2 * G) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h2 := ((h1.const_mul 2).mul_const G).add ((h1.pow 2).mul_const (Lv ^ 2))
    have h3 := h2.const_add (Lt ^ 2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp
    · simp only [hP, Pi.add_apply, Pi.pow_apply]; ring
  have hPt : P t = Lt ^ 2 := by simp [hP]
  have hLt0 : 0 ≤ Lt := by rw [hLt]; unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
  have hφd : HasDerivAt φ (G / Lt) t := by
    rw [hφP]
    have h := hPd.sqrt (by rw [hPt]; exact pow_ne_zero 2 hpos)
    refine h.congr_deriv ?_
    rw [hPt, Real.sqrt_sq hLt0]
    field_simp
  -- the remainder is `o(s - t)`
  have hφt : φ t = Lt := by
    simp only [hφ, sub_self, zero_mul, add_zero]
    rfl
  have hrem : HasDerivAt (fun s => torusHMinusOneNorm (u s) - φ s) 0 t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ hVel
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have hφh : φ (t + h) = torusHMinusOneNorm (fun y => u t y + h * v t y) := by
      simp only [hφ, add_sub_cancel_left]
    rw [hφh, hφt, ← hLt, sub_self, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hc : Continuous fun y => u t y + h * v t y := (hu t).add (continuous_const.mul hv)
    have hb := norm_sub_ge (u (t + h)) (fun y => u t y + h * v t y) (hu _) hc
    have e : (fun y => (u (t + h) y - u t y) / h - v t y) =
        fun y => h⁻¹ * (u (t + h) y - (u t y + h * v t y)) := by
      funext y; field_simp; ring
    rw [e, torusHMinusOneNorm_smul (fun y => u (t + h) y - (u t y + h * v t y)) ((hu _).sub hc) h⁻¹,
      abs_inv]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum := hφd.add hrem
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp

omit [Fintype d] in
private theorem torusProj_add (x y : d → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i; simp [torusProj]

omit [Fintype d] in
private theorem torusProj_surj : Function.Surjective (torusProj (d := d)) := by
  intro y
  refine ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose, funext fun i => ?_⟩
  exact (QuotientAddGroup.mk_surjective (y i)).choose_spec

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions** on the `d`-torus (zero
initial mean), with no hypothesis on the time derivative of the `Ḣ⁻¹` length: its
differentiability is derived. All-time version: the solution hypotheses quantify over every
`t : ℝ` (eternal solutions); the headline finite-time version is
`chTorus_coarsening_cahnHilliard_Icc`. -/
theorem chTorus_coarsening_cahnHilliard_smooth [DecidableEq d] [Nonempty d] {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2)
    (hγ : ∀ t, Continuous (γ t)) (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hsec : ∀ (G : ℝ → UnitAddTorus d → ℝ),
      (Continuous fun p : ℝ × UnitAddTorus d => G p.1 p.2) → ∀ s, Continuous (G s) :=
    fun G hG s => hG.comp (continuous_const.prodMk continuous_id)
  have hGradU : ∀ t j, TorusPartial (u t) (fun y => γ t y j) j := by
    intro t j y
    obtain ⟨x, rfl⟩ := torusProj_surj y
    have h := hGrad t x (Pi.single j 1)
    have e : (fun s : ℝ => u t (torusProj (x + s • (Pi.single j 1 : d → ℝ)))) =
        fun s => u t (torusProj x + torusProj (Pi.single j s)) := by
      funext s
      have hs : s • (Pi.single j 1 : d → ℝ) = Pi.single j s := by
        funext i; by_cases hij : i = j <;> simp [hij]
      rw [hs, torusProj_add]
    rw [e] at h
    refine h.congr_deriv ?_
    simp [Pi.single_apply]
  have hE := chTorusEnergy_hasDerivAt_cahnHilliard ε u w μ γ H ζ M hu hw hH hγ hμ hζ hM hTime
    hGradU hHess hGradMu hDivMu hChem hCH
  have hanti : Antitone fun t => chTorusEnergy ε (u t) (γ t) :=
    antitone_of_hasDerivAt_nonpos (f' := fun t => -torusHMinusOneNorm (w t) ^ 2) hE fun t => by
      show -torusHMinusOneNorm (w t) ^ 2 ≤ (0 : ℝ)
      have := sq_nonneg (torusHMinusOneNorm (w t)); linarith
  have hLpos : ∀ t ∈ Icc 0 T, torusHMinusOneNorm (u t) ≠ 0 := by
    intro t ht hzero
    have hm := (chTorus_mean_conserved u w ζ M hu hw hζ hM hTime hDivMu hCH t).trans hMean
    have hI := chTorus_energy_length_interpolation hε (u t) (γ t) (hsec u hu t) (hγ t) (hGrad t) hm
      ((hanti ht.1).trans hSmall)
    rw [hzero, mul_zero] at hI
    norm_num at hI
    exact hε.ne' hI
  exact chTorus_coarsening_cahnHilliard hε hT u w μ γ H ζ M
    (fun t => torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t))
    hu hw hH hγ hμ hζ hM hTime hGrad hHess hGradMu hDivMu hChem hCH hMean
    (fun t ht => torusHMinusOneNorm_hasDerivAt u w t (hsec u hu) (hsec w hw t)
      (torusHMinusOneNorm_slope_tendsto u w t hu hw hTime) (hLpos t ht))
    hSmall hLong

end Coelestis.Microstructure
