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

/-! ### Operator identities for the correlation (local copies of private helpers) -/

private lemma clm_pow_succ_apply (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (T ^ (j + 1)) φ = T ((T ^ j) φ) := by
  rw [pow_succ']; rfl

private lemma sum_range_choose_succ {M : Type*} [AddCommGroup M] [Module ℂ M] (u : ℕ → M)
    (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℂ) • u k =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u k +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u (k + 1) := by
  simp only [Nat.cast_smul_eq_nsmul]
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib, Nat.choose_zero_right, one_smul]
  rw [sum_range_succ' (fun k => n.choose k • u k) n,
    sum_range_succ (fun k => n.choose (k + 1) • u (k + 1)) n]
  simp only [Nat.choose_succ_self, zero_smul, add_zero, Nat.choose_zero_right, one_smul]
  abel

private lemma affine_upper (a b : ℝ) (hb : b ≠ 0) :
    ∃ (k : ℕ) (C : ℝ), ∀ y : ℝ, ‖y‖ ≤ C * (1 + ‖a + b * y‖) ^ k := by
  refine ⟨1, (1 + |a|) / |b|, fun y => ?_⟩
  have hb' : 0 < |b| := abs_pos.mpr hb
  simp only [Real.norm_eq_abs, pow_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  have hTri : |b * y| ≤ |a + b * y| + |a| := by
    have := abs_sub (a + b * y) a
    simpa using this
  rw [abs_mul] at hTri
  nlinarith [abs_nonneg a, abs_nonneg (a + b * y), abs_nonneg y, abs_nonneg b]

private noncomputable def affS (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  compCLM ℂ (g := fun y : ℝ => a + b * y) (by fun_prop) (affine_upper a b hb) ψ

private lemma affS_apply (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    affS a b hb ψ y = ψ (a + b * y) := rfl

private noncomputable def conjS (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

private lemma conjS_apply (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) : conjS ψ y = conj (ψ y) := rfl

private noncomputable def mulS (u v : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  pairing (ContinuousLinearMap.mul ℂ ℂ) u v

private lemma mulS_apply (u v : 𝓢(ℝ, ℂ)) (y : ℝ) : mulS u v y = u y * v y := by
  simp [mulS, pairing_apply_apply]

private lemma hasDerivAt_affine (a b y : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun y => ψ (a + b * y)) ((b : ℂ) * deriv (ψ : ℝ → ℂ) (a + b * y)) y := by
  have hInner : HasDerivAt (fun y : ℝ => a + b * y) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).const_add a
  have h := (ψ.differentiableAt (x := a + b * y)).hasDerivAt.scomp y hInner
  rw [Complex.real_smul] at h
  exact h

private lemma momOpS_neg_affS (ħ a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    momOpS (-ħ) (affS a b hb φ) = ((-b : ℝ) : ℂ) • affS a b hb (momOpS ħ φ) := by
  ext y
  have hFun : (affS a b hb φ : ℝ → ℂ) = fun y => φ (a + b * y) := funext (affS_apply a b hb φ)
  rw [momOpS_apply, smul_apply, affS_apply, momOpS_apply, hFun,
    (hasDerivAt_affine a b y φ).deriv, smul_eq_mul]
  push_cast
  ring

private lemma momOpS_neg_conj_affS (ħ a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    momOpS (-ħ) (conjS (affS a b hb φ)) = (b : ℂ) • conjS (affS a b hb (momOpS ħ φ)) := by
  ext y
  have hFun : (conjS (affS a b hb φ) : ℝ → ℂ) = fun y => star (φ (a + b * y)) := rfl
  have hD := (hasDerivAt_affine a b y φ).star
  rw [momOpS_apply, smul_apply, conjS_apply, affS_apply, momOpS_apply, hFun,
    hD.deriv, smul_eq_mul]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma momOpS_neg_pow_affS (ħ a b : ℝ) (hb : b ≠ 0) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (momOpS (-ħ) ^ j) (affS a b hb φ) =
      (((-b : ℝ) : ℂ) ^ j) • affS a b hb ((momOpS ħ ^ j) φ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_succ_apply, ih, map_smul, momOpS_neg_affS, smul_smul, ← clm_pow_succ_apply,
      ← pow_succ]

private lemma momOpS_neg_pow_conj_affS (ħ a b : ℝ) (hb : b ≠ 0) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (momOpS (-ħ) ^ j) (conjS (affS a b hb φ)) =
      ((b : ℂ) ^ j) • conjS (affS a b hb ((momOpS ħ ^ j) φ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_succ_apply, ih, map_smul, momOpS_neg_conj_affS, smul_smul, ← clm_pow_succ_apply,
      ← pow_succ]

private lemma momOpS_mulS (ħ : ℝ) (u v : 𝓢(ℝ, ℂ)) :
    momOpS ħ (mulS u v) = mulS (momOpS ħ u) v + mulS u (momOpS ħ v) := by
  ext y
  have hFun : (mulS u v : ℝ → ℂ) = fun y => u y * v y := funext (mulS_apply u v)
  have h : HasDerivAt (fun y => u y * v y)
      (deriv (u : ℝ → ℂ) y * v y + u y * deriv (v : ℝ → ℂ) y) y :=
    (u.differentiableAt (x := y)).hasDerivAt.mul (v.differentiableAt (x := y)).hasDerivAt
  rw [add_apply, mulS_apply, mulS_apply, momOpS_apply, momOpS_apply, momOpS_apply, hFun, h.deriv]
  ring

private lemma momOpS_pow_mulS (ħ : ℝ) (b : ℕ) (u v : 𝓢(ℝ, ℂ)) :
    (momOpS ħ ^ b) (mulS u v) =
      ∑ j ∈ range (b + 1), (b.choose j : ℂ) • mulS ((momOpS ħ ^ j) u) ((momOpS ħ ^ (b - j)) v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [clm_pow_succ_apply, ih, map_sum]
    simp_rw [map_smul, momOpS_mulS, smul_add]
    rw [sum_add_distrib, sum_range_choose_succ (fun j => mulS ((momOpS ħ ^ j) u)
      ((momOpS ħ ^ (b + 1 - j)) v)) b, add_comm]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← clm_pow_succ_apply, show b + 1 - j = b - j + 1 by omega]
    · refine sum_congr rfl fun j _ => ?_
      rw [← clm_pow_succ_apply, show b + 1 - (j + 1) = b - j by omega]

private lemma fourierInv_momOpS_neg (ħ : ℝ) (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕⁻ (momOpS (-ħ) g) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) * 𝓕⁻ g ξ := by
  have hD : derivCLM ℂ ℂ g = ∂_{(1 : ℝ)} g := by
    ext x
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hS : momOpS (-ħ) g = (-(Complex.I * ((-ħ : ℝ) : ℂ))) • ∂_{(1 : ℝ)} g := by
    rw [← hD]; rfl
  rw [hS, fourierInv_smul, fourierInv_lineDerivOp_eq]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  rw [Complex.real_smul]
  ring

private lemma fourierInv_momOpS_neg_pow (ħ : ℝ) (g : 𝓢(ℝ, ℂ)) (b : ℕ) (ξ : ℝ) :
    𝓕⁻ ((momOpS (-ħ) ^ b) g) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * 𝓕⁻ g ξ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [clm_pow_succ_apply, fourierInv_momOpS_neg, ih, pow_succ']
    ring

private lemma wignerCorrS_eq_mulS (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    wignerCorrS ψ x =
      mulS (conjS (affS x (1 / 2) (by norm_num) ψ)) (affS x (-(1 / 2)) (by norm_num) ψ) := by
  ext y
  rw [wignerCorrS_apply, mulS_apply, conjS_apply, affS_apply, affS_apply, wignerCorr]
  congr 3 <;> ring

private lemma pow_mul_wigner_eq (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (x p : ℝ) :
    (p : ℂ) ^ b * wigner ħ ψ x p = ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
      𝓕⁻ ((momOpS (-ħ) ^ b) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ)) := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  rw [wigner_eq_fourierInv, fourierInv_momOpS_neg_pow, mul_div_cancel₀ _ hc.ne']
  ring

/-- `(iħ∂_y)ᵇ` of the correlation, pointwise, as a binomial sum of shifted products. -/
private lemma corr_pow_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (x y : ℝ) :
    (momOpS (-ħ) ^ b) (wignerCorrS ψ x) y =
      ∑ j ∈ range (b + 1), (b.choose j : ℂ) * ((2 : ℂ) ^ b)⁻¹ *
        (conj ((momOpS ħ ^ j) ψ (x + 1 / 2 * y)) * (momOpS ħ ^ (b - j)) ψ (x + -(1 / 2) * y)) := by
  rw [wignerCorrS_eq_mulS, momOpS_pow_mulS, sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [smul_apply, mulS_apply, momOpS_neg_pow_conj_affS, momOpS_neg_pow_affS,
    smul_apply, smul_apply, conjS_apply, affS_apply, affS_apply, smul_eq_mul, smul_eq_mul,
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
    Integrable (fun y => ‖v (x + c * y)‖) := (affS x c hc v).integrable.norm

/-- Uniform weighted `L¹` bound for the shifted products `u(x + y/2) v(x - y/2)`. -/
private lemma pair_bound (u v : 𝓢(ℝ, ℂ)) (a : ℕ) :
    ∃ K, ∀ x : ℝ, |x| ^ a * ∫ y, ‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖ ≤ K := by
  obtain ⟨Su, -, hSu⟩ := u.decay a 0
  obtain ⟨Sv, -, hSv⟩ := v.decay a 0
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hSu hSv
  refine ⟨Su * (|(1 / 2 : ℝ)⁻¹| * ∫ z, ‖v z‖) + Sv * (|(1 / 2 : ℝ)⁻¹| * ∫ z, ‖u z‖), fun x => ?_⟩
  have hInt : Integrable (fun y => ‖u (x + 1 / 2 * y)‖ * ‖v (x + -(1 / 2) * y)‖) := by
    have h := (mulS (affS x (1 / 2) (by norm_num) u) (affS x (-(1 / 2)) (by norm_num) v)).integrable (μ := volume) |>.norm
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [mulS_apply, affS_apply, affS_apply, norm_mul]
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
    have h := (mulS (affS x (1 / 2) (by norm_num) ((momOpS ħ ^ j) ψ))
      (affS x (-(1 / 2)) (by norm_num) ((momOpS ħ ^ (b - j)) ψ))).integrable (μ := volume) |>.norm
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hG]
    rw [mulS_apply, affS_apply, affS_apply, norm_mul]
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
    have hEq := pow_mul_wigner_eq ħ hħ ψ b x p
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

private lemma eval_monomial_two (s : Fin 2 →₀ ℕ) (r : ℂ) (x p : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (p : ℂ)] (MvPolynomial.monomial s r) =
      r * ((x : ℂ) ^ s 0 * (p : ℂ) ^ s 1) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

/-- **Joint integrability.** For a Schwartz state and every polynomial symbol `f(x, p)`, the
function `f · W` is Lebesgue integrable on phase space `ℝ²`. -/
theorem integrable_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ => MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    simp_rw [eval_monomial_two, mul_assoc r]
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
