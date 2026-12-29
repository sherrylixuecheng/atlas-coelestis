import Coelestis.QuantumDynamics.WignerWeyl

/-!
# Joint integrability of phase-space averages against the Wigner function (QD-13)

Theory. For a Schwartz state `ψ` and a polynomial symbol `f(x, p)`, the product `f · W` of the
symbol with the Wigner function is Lebesgue integrable on phase space `ℝ²`, so the phase-space
average `∫_{ℝ²} f W` is an honest double integral. By Fubini it equals both iterated integrals,
and by the Weyl correspondence of `WignerWeyl` it equals `⟨ψ, Ŵ(f) ψ⟩`.

Version (one degree of freedom). Schwartz states `ψ ∈ 𝓢(ℝ, ℂ)`, `ħ > 0`, polynomial symbols in
`ℂ[x, p]` (`PhaseSym`), Lebesgue measure on `ℝ × ℝ`. `Ŵ` is McCoy's symmetric ordering of
`x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)` (`ccrWeylQuant posOpS (momOpS ħ)`).

Results.
* `integrable_symbol_mul_wigner`: `f · W ∈ L¹(ℝ²)`.
* `integral_symbol_mul_wigner_prod`: `∫_{ℝ²} f W = ∫ (∫ f W dp) dx = ∫ (∫ f W dx) dp`.
* `integral_prod_symbol_mul_wigner`: `∫_{ℝ²} f W = ⟨ψ, Ŵ(f) ψ⟩`.

Proof sketch. `pᵇ W(x, ·)` is a rescaled inverse Fourier transform of `(iħ∂_y)ᵇ` of the
correlation `conj ψ(x + y/2) ψ(x - y/2)`, so `|p|ᵇ |W(x,p)|` is bounded by the `L¹` norm of a
binomial sum of products `u(x + y/2) v(x - y/2)` of Schwartz functions. Since
`|x|ᵃ ≤ |x + y/2|ᵃ + |x - y/2|ᵃ`, the weighted `L¹` norm `|x|ᵃ ∫ |u(x + y/2)| |v(x - y/2)| dy` is
bounded uniformly in `x`. Hence `|x|ᵃ |p|ᵇ |W| ≤ K` for all `a, b`, so `|xᵃ pᵇ W|` is dominated by
`K' (1 + x²)⁻¹ (1 + p²)⁻¹`; measurability of `W` on `ℝ²` comes from the parametric integral.
Linearity covers all polynomial symbols; `integral_prod` and `integral_prod_symm` give Fubini.

Not covered: non-polynomial symbols, mixed states (see `WignerMixed`), several degrees of
freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate LineDeriv Finset

/-! ### Joint integrability of the correlation -/

/-- `(iħ∂_y)ᵇ` of the correlation, pointwise, as a binomial sum of shifted products. -/
private lemma corr_pow_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (x y : ℝ) :
    (momOpS (-ħ) ^ b) (wignerCorrS ψ x) y =
      ∑ j ∈ range (b + 1), (b.choose j : ℂ) * ((2 : ℂ) ^ b)⁻¹ *
        (conj ((momOpS ħ ^ j) ψ (x + 1 / 2 * y)) * (momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y)) := by
  rw [Wigner.wignerCorrS_eq_mulS, Wigner.momOpS_pow_mulS, sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [smul_apply, Wigner.mulS_apply, Wigner.momOpS_neg_pow_conj_affS, Wigner.momOpS_neg_pow_affS,
    smul_apply, smul_apply, wignerConjS_apply, wignerAffS_apply, wignerAffS_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have hPow : ((1 / 2 : ℝ) : ℂ) ^ j * ((-(-(1 / 2)) : ℝ) : ℂ) ^ (b - j) = ((2 : ℂ) ^ b)⁻¹ := by
    rw [neg_neg, ← pow_add, Nat.add_sub_cancel' hj']
    push_cast
    rw [one_div, inv_pow]
  linear_combination ((b.choose j : ℂ) * (conj ((momOpS ħ ^ j) ψ (x + 1 / 2 * y)) *
    (momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y))) * hPow

/-! ### Decay estimates -/

private lemma norm_fourierInv_le (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ‖𝓕⁻ g ξ‖ ≤ ∫ y, ‖g y‖ := by
  rw [fourierInv_coe, Real.fourierInv_eq']
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext y
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma pow_abs_le_add (a : ℕ) (x y : ℝ) :
    |x| ^ a ≤ |x + 1 / 2 * y| ^ a + |x + -(1 / 2) * y| ^ a := by
  have hx : |x| ≤ max |x + 1 / 2 * y| |x + -(1 / 2) * y| := by
    have h2 : |2 * x| ≤ |x + 1 / 2 * y| + |x + -(1 / 2) * y| := by
      have := abs_add_le (x + 1 / 2 * y) (x + -(1 / 2) * y)
      rwa [show x + 1 / 2 * y + (x + -(1 / 2) * y) = 2 * x by ring] at this
    rw [abs_mul, abs_two] at h2
    rcases le_total |x + 1 / 2 * y| |x + -(1 / 2) * y| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc |x| ^ a ≤ (max |x + 1 / 2 * y| |x + -(1 / 2) * y|) ^ a :=
        pow_le_pow_left₀ (abs_nonneg x) hx a
    _ ≤ _ := by
      rcases le_total |x + 1 / 2 * y| |x + -(1 / 2) * y| with h | h
      · rw [max_eq_right h]; nlinarith [pow_nonneg (abs_nonneg (x + 1 / 2 * y)) a]
      · rw [max_eq_left h]; nlinarith [pow_nonneg (abs_nonneg (x + -(1 / 2) * y)) a]

private lemma integral_norm_affine (v : 𝓢(ℝ, ℂ)) (x c : ℝ) :
    ∫ y, ‖v (x + c * y)‖ = |c⁻¹| * ∫ z, ‖v z‖ := by
  rw [Measure.integral_comp_mul_left (fun z => ‖v (x + z)‖) c, smul_eq_mul,
    integral_add_left_eq_self (fun z => ‖v z‖) x]

private lemma integrable_norm_affine (v : 𝓢(ℝ, ℂ)) (x c : ℝ) (hc : c ≠ 0) :
    Integrable (fun y => ‖v (x + c * y)‖) := (wignerAffS x c hc v).integrable.norm

/-- Uniform weighted `L¹` bound for the shifted products `u(x + y/2) v(x - y/2)`. -/
private lemma pair_bound (u v : 𝓢(ℝ, ℂ)) (a : ℕ) :
    ∃ K, ∀ x : ℝ, |x| ^ a * ∫ y, ‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖ ≤ K := by
  obtain ⟨Su, -, hSu⟩ := u.decay a 0
  obtain ⟨Sv, -, hSv⟩ := v.decay a 0
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hSu hSv
  refine ⟨Su * (|(1 / 2 : ℝ)⁻¹| * ∫ z, ‖v z‖) + Sv * (|(1 / 2 : ℝ)⁻¹| * ∫ z, ‖u z‖), fun x => ?_⟩
  have hInt : Integrable (fun y => ‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖) := by
    have h := (Wigner.mulS (wignerAffS x (1 / 2) (by norm_num) u) (wignerAffS x (-(1 / 2)) (by norm_num) v)).integrable (μ := volume) |>.norm
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Wigner.mulS_apply, wignerAffS_apply, wignerAffS_apply, norm_mul]
  have hBoundInt : Integrable (fun y => Su * ‖v (x + -(1 / 2) * y)‖ + Sv * ‖u (x + 1 / 2 * y)‖) :=
    ((integrable_norm_affine v x _ (by norm_num)).const_mul Su).add
      ((integrable_norm_affine u x _ (by norm_num)).const_mul Sv)
  rw [← integral_const_mul]
  calc ∫ y, |x| ^ a * (‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖)
      ≤ ∫ y, (Su * ‖v (x + -(1 / 2) * y)‖ + Sv * ‖u (x + 1 / 2 * y)‖) := by
        refine integral_mono (hInt.const_mul _) hBoundInt fun y => ?_
        have hA := pow_abs_le_add a x y
        have hU := hSu (x + 1 / 2 * y)
        have hV := hSv (x + -(1 / 2) * y)
        have hu0 := norm_nonneg (u (x + 1 / 2 * y))
        have hv0 := norm_nonneg (v (x + -(1 / 2) * y))
        calc |x| ^ a * (‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖)
            ≤ (|x + 1 / 2 * y| ^ a + |x + -(1 / 2) * y| ^ a) *
                (‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖) :=
              mul_le_mul_of_nonneg_right hA (by positivity)
          _ = (|x + 1 / 2 * y| ^ a * ‖u (x + 1 / 2 * y)‖) * ‖v (x + -(1 / 2) * y)‖ +
                (|x + -(1 / 2) * y| ^ a * ‖v (x + -(1 / 2) * y)‖) * ‖u (x + 1 / 2 * y)‖ := by ring
          _ ≤ Su * ‖v (x + -(1 / 2) * y)‖ + Sv * ‖u (x + 1 / 2 * y)‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hU hv0) (mul_le_mul_of_nonneg_right hV hu0)
    _ = _ := by
        rw [integral_add ((integrable_norm_affine v x _ (by norm_num)).const_mul Su)
          ((integrable_norm_affine u x _ (by norm_num)).const_mul Sv), integral_const_mul,
          integral_const_mul, integral_norm_affine v x _,
          integral_norm_affine u x _, abs_inv, abs_inv, abs_neg]

/-- Weighted sup bound: `|x|ᵃ |p|ᵇ |W(x,p)| ≤ K`. -/
private lemma wigner_weighted_bound (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) :
    ∃ K, ∀ x p : ℝ, |x| ^ a * |p| ^ b * ‖wigner ħ ψ x p‖ ≤ K := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  have hPair := fun j : ℕ => pair_bound ((momOpS ħ ^ j) ψ) ((momOpS ħ ^ (b - j)) ψ) a
  choose K hK using hPair
  refine ⟨(2 * Real.pi * ħ)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℝ) * K j, fun x p => ?_⟩
  set G : ℕ → ℝ → ℝ := fun j y =>
    ‖(momOpS ħ ^ j) ψ (x + 1 / 2 * y)‖ * ‖(momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y)‖ with hG
  have hGInt : ∀ j, Integrable (G j) := by
    intro j
    have h := (Wigner.mulS (wignerAffS x (1 / 2) (by norm_num) ((momOpS ħ ^ j) ψ))
      (wignerAffS x (-(1 / 2)) (by norm_num) ((momOpS ħ ^ (b - j)) ψ))).integrable (μ := volume) |>.norm
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hG]
    rw [Wigner.mulS_apply, wignerAffS_apply, wignerAffS_apply, norm_mul]
  have hPt : ∀ y, ‖(momOpS (-ħ) ^ b) (wignerCorrS ψ x) y‖ ≤
      ∑ j ∈ range (b + 1), (b.choose j : ℝ) * G j y := by
    intro y
    rw [corr_pow_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_two,
      Complex.norm_conj]
    have h2 : ((2 : ℝ) ^ b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    simp only [hG]
    have hn : 0 ≤ (b.choose j : ℝ) := by positivity
    have hg : 0 ≤ ‖(momOpS ħ ^ j) ψ (x + 1 / 2 * y)‖ * ‖(momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y)‖ :=
      by positivity
    calc _ = ((b.choose j : ℝ) * (‖(momOpS ħ ^ j) ψ (x + 1 / 2 * y)‖ *
          ‖(momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y)‖)) * ((2 : ℝ) ^ b)⁻¹ := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hn hg) h2
  have hW : |p| ^ b * ‖wigner ħ ψ x p‖ ≤
      (2 * Real.pi * ħ)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℝ) * ∫ y, G j y := by
    have hEq := Wigner.pow_mul_wigner_eq ħ hħ ψ b x p
    have hNorm : |p| ^ b * ‖wigner ħ ψ x p‖ = (2 * Real.pi * ħ)⁻¹ *
        ‖𝓕⁻ ((momOpS (-ħ) ^ b) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ))‖ := by
      have := congrArg norm hEq
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at this
      exact this
    rw [hNorm]
    refine mul_le_mul_of_nonneg_left ((norm_fourierInv_le _ _).trans ?_) (by positivity)
    have hSum : ∫ y, ∑ j ∈ range (b + 1), (b.choose j : ℝ) * G j y =
        ∑ j ∈ range (b + 1), (b.choose j : ℝ) * ∫ y, G j y := by
      rw [integral_finsetSum _ fun j _ => (hGInt j).const_mul _]
      simp_rw [integral_const_mul]
    rw [← hSum]
    refine integral_mono (((momOpS (-ħ) ^ b) (wignerCorrS ψ x)).integrable (μ := volume)).norm
      (integrable_finsetSum _ fun j _ => (hGInt j).const_mul _) fun y => ?_
    simpa using hPt y
  calc |x| ^ a * |p| ^ b * ‖wigner ħ ψ x p‖ = |x| ^ a * (|p| ^ b * ‖wigner ħ ψ x p‖) := by ring
    _ ≤ |x| ^ a * ((2 * Real.pi * ħ)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℝ) * ∫ y, G j y) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (2 * Real.pi * ħ)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℝ) * (|x| ^ a * ∫ y, G j y) := by
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hK j x) (by positivity)

/-! ### Joint integrability on phase space -/

private lemma stronglyMeasurable_wigner (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    StronglyMeasurable (fun z : ℝ × ℝ => wigner ħ ψ z.1 z.2) := by
  have hCont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      wignerCorr ψ q.1.1 q.2 * Complex.exp (((q.1.2 * q.2 / ħ : ℝ) : ℂ) * Complex.I)) := by
    have hψ := ψ.continuous
    unfold wignerCorr
    fun_prop
  have h : StronglyMeasurable (fun z : ℝ × ℝ => ∫ y : ℝ,
      wignerCorr ψ z.1 y * Complex.exp (((z.2 * y / ħ : ℝ) : ℂ) * Complex.I)) :=
    StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))
      (f := fun (z : ℝ × ℝ) (y : ℝ) =>
        wignerCorr ψ z.1 y * Complex.exp (((z.2 * y / ħ : ℝ) : ℂ) * Complex.I))
      hCont.stronglyMeasurable
  exact stronglyMeasurable_const.mul h

private lemma integrable_mono_mul_wigner_prod (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) :
    Integrable (fun z : ℝ × ℝ => (z.1 : ℂ) ^ a * (z.2 : ℂ) ^ b * wigner ħ ψ z.1 z.2) := by
  obtain ⟨K1, hK1⟩ := wigner_weighted_bound ħ hħ ψ a b
  obtain ⟨K2, hK2⟩ := wigner_weighted_bound ħ hħ ψ (a + 2) b
  obtain ⟨K3, hK3⟩ := wigner_weighted_bound ħ hħ ψ a (b + 2)
  obtain ⟨K4, hK4⟩ := wigner_weighted_bound ħ hħ ψ (a + 2) (b + 2)
  have hDom : Integrable (fun z : ℝ × ℝ => (K1 + K2 + K3 + K4) * ((1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  have hMeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => (z.1 : ℂ) ^ a * (z.2 : ℂ) ^ b * wigner ħ ψ z.1 z.2) volume := by
    refine (Continuous.aestronglyMeasurable ?_).mul
      (stronglyMeasurable_wigner ħ ψ).aestronglyMeasurable
    fun_prop
  refine hDom.mono' hMeas (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨x, p⟩ := z
  dsimp only
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hp : 0 < 1 + p ^ 2 := by positivity
  set A := |x| ^ a * |p| ^ b * ‖wigner ħ ψ x p‖ with hA
  have hNorm : ‖(x : ℂ) ^ a * (p : ℂ) ^ b * wigner ħ ψ x p‖ = A := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hNorm, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hx hp)]
  have h1 := hK1 x p
  have h2 := hK2 x p
  have h3 := hK3 x p
  have h4 := hK4 x p
  have hx2 : |x| ^ (a + 2) = |x| ^ a * x ^ 2 := by rw [pow_add, sq_abs]
  have hp2 : |p| ^ (b + 2) = |p| ^ b * p ^ 2 := by rw [pow_add, sq_abs]
  rw [hx2] at h2 h4
  rw [hp2] at h3 h4
  have hExp : A * ((1 + x ^ 2) * (1 + p ^ 2)) =
      |x| ^ a * |p| ^ b * ‖wigner ħ ψ x p‖ + |x| ^ a * x ^ 2 * |p| ^ b * ‖wigner ħ ψ x p‖ +
        |x| ^ a * (|p| ^ b * p ^ 2) * ‖wigner ħ ψ x p‖ +
        |x| ^ a * x ^ 2 * (|p| ^ b * p ^ 2) * ‖wigner ħ ψ x p‖ := by
    rw [hA]; ring
  rw [hExp]
  linarith

/-- **Joint integrability.** For a Schwartz state and every polynomial symbol `f(x, p)`, the
function `f · W` is Lebesgue integrable on phase space `ℝ²`. -/
theorem integrable_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ => MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    simp_rw [Wigner.eval_monomial_two, mul_assoc r]
    exact (integrable_mono_mul_wigner_prod ħ hħ ψ (s 0) (s 1)).const_mul r
  | add f g hf hg =>
    simp_rw [map_add, add_mul]
    exact hf.add hg

/-- **Fubini for phase-space averages.** The joint phase-space integral of `f · W` equals both
iterated integrals. -/
theorem integral_symbol_mul_wigner_prod (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) ∧
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ p : ℝ, ∫ x : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) := by
  have hI := integrable_symbol_mul_wigner ħ hħ ψ f
  exact ⟨integral_prod _ hI, integral_prod_symm _ hI⟩

/-- **Weyl correspondence as a phase-space integral.** `∫_{ℝ²} f W = ⟨ψ, Ŵ(f) ψ⟩` for every
polynomial symbol `f`, with `Ŵ` McCoy's ordering of `x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
theorem integral_prod_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x := by
  rw [(integral_symbol_mul_wigner_prod ħ hħ ψ f).1, integral_symbol_mul_wigner ħ hħ ψ f]

end Coelestis.QuantumDynamics
