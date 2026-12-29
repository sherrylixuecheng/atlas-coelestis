import CoelestisShared.AdvancedQuantum.LandauPlanarModes
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import Mathlib.Analysis.PSeries

/-!
# QA-19 (helper) · Hermite functions are dense in the Schwartz space `𝓢(ℝ, ℂ)`

One-dimensional core of the Schwartz-topology density of the Landau modes. For an oscillator `Q`
(any mass `m > 0`, frequency `ω > 0`; length `ξ = √(ℏ/(mω))`), let `hₙ = eigenSchwartz Q n` be the
`n`-th Hermite function `(2ⁿ n! √π ξ)^{-1/2} Hₙ(x/ξ) e^{-x²/(2ξ²)}` as an element of `𝓢(ℝ, ℂ)`
(`CoelestisShared.AdvancedQuantum.LandauPlanarModes`). Proved here, with no hypotheses on `Q`
beyond those in its structure:

1. `hermiteSchwartz_coeff_decay`: for `f ∈ 𝓢` and every `k`, `|⟨hₙ, f⟩| (n + 1)^k` is bounded in `n`;
2. `hermiteSchwartz_seminorm_poly`: every Schwartz seminorm `sup |x|^k |hₙ^{(l)}(x)|` is bounded by
   `C (n + 1)^r` for some `C`, `r` depending only on `k`, `l`, `Q`;
3. `hermiteSchwartz_expansion_tendsto`: the partial sums `∑_{n<N} ⟨hₙ, f⟩ hₙ` converge to `f` in the
   Schwartz topology;
4. `hermiteSchwartz_span_dense`: `span ℂ {hₙ}` is dense in `𝓢(ℝ, ℂ)`.

**Proof sketch.** With `A = x/ξ + ξ d/dx`, `R = x/ξ − ξ d/dx` on `𝓢` (`[A, R] = 2`, `A h₀ = 0`,
`R` the formal `L²` adjoint of `A` by integration by parts), `uₙ = Rⁿ h₀` satisfies
`uₙ(x) = Hₙ(x/ξ) h₀(x)` (Physlib's Hermite recursion), so `hₙ = (2ⁿ n!)^{-1/2} uₙ`, and
`A uₙ₊₁ = 2(n+1) uₙ`, `‖uₙ₊₁‖² = 2(n+1)‖uₙ‖²`. (1) `K = AR` is symmetric with `K hₙ = 2(n+1) hₙ`,
so `(2(n+1))^k ⟨hₙ, f⟩ = ⟨hₙ, K^k f⟩` and Cauchy–Schwarz gives the decay. (2) Right composition
with `A` or `R` raises an `L²` polynomial bound `‖T uₙ‖ ≤ C (n+1)^r ‖uₙ‖` by one degree; `x` and
`d/dx` are combinations of `A`, `R`; the sup bound `|g(x)|² ≤ ‖g‖₂² + ‖g'‖₂²` (fundamental theorem of
calculus on `(-∞, x]`) turns `L²` bounds of `xᵏ g^{(l)}` and its derivative into the seminorm bound.
(3) For such a word `W`, `∑ ⟨hₙ, f⟩ W hₙ` converges absolutely in `L²` by (1)–(2); testing the limit
against `hₘ` through the formal adjoint of `W` and the `L²` convergence of the Hermite expansion
(Physlib's completeness, Plancherel hypothesis discharged by `real_plancherel_integral`) identifies
it with `W f`; the sup bound applied to `W = xᵏ (d/dx)^l` gives convergence in every seminorm.

**Not covered.** The two-dimensional Landau-mode density in `𝓢(ℝ²)` (tensor products and the
chirped transform of `LandauSchwartzCore`); tempered eigenfunctions.

Catalogue id: helper toward QA-19 (unnumbered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap Filter Topology Polynomial
open scoped ENNReal InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension

variable (Q : HarmonicOscillator)

private lemma hs_tg : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := by fun_prop

/-- Multiplication by `x` on `𝓢(ℝ, ℂ)`. -/
private noncomputable def hsX : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))

/-- The derivative on `𝓢(ℝ, ℂ)`. -/
private noncomputable def hsP : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ

private lemma hsX_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : hsX f x = x * f x := by
  simp [hsX, smulLeftCLM_apply_apply hs_tg]

private lemma hsX_coe (f : 𝓢(ℝ, ℂ)) : ⇑(hsX f) = fun x : ℝ => (x : ℂ) * f x :=
  funext (hsX_apply f)

private lemma hsP_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : hsP f x = deriv f x := rfl

private lemma hsP_hsX (f : 𝓢(ℝ, ℂ)) : hsP (hsX f) = f + hsX (hsP f) := by
  ext x
  rw [hsP_apply, hsX_coe, add_apply, hsX_apply, hsP_apply]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * f t) (1 * f x + x * deriv f x) x :=
    h1.mul (f.differentiableAt (x := x)).hasDerivAt
  rw [h.deriv]; ring

/-- Lowering-type ladder `A = x/ξ + ξ d/dx` (twice the usual `√2 a`). -/
private noncomputable def hsA : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Q.ξ : ℂ)⁻¹) • hsX + (Q.ξ : ℂ) • hsP

/-- Raising-type ladder `R = x/ξ − ξ d/dx`. -/
private noncomputable def hsR : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Q.ξ : ℂ)⁻¹) • hsX - (Q.ξ : ℂ) • hsP

private lemma hs_xi_ne : (Q.ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr Q.ξ_ne_zero

private lemma hsA_hsR (f : 𝓢(ℝ, ℂ)) : hsA Q (hsR Q f) = hsR Q (hsA Q f) + (2 : ℂ) • f := by
  have hξ := hs_xi_ne Q
  simp only [hsA, hsR, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, map_add, map_sub, map_smul, hsP_hsX]
  ext x
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma hsX_eq : hsX = ((Q.ξ : ℂ) / 2) • (hsA Q + hsR Q) := by
  have hξ := hs_xi_ne Q
  ext f x
  simp only [hsA, hsR, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma hsP_eq : hsP = (2 * (Q.ξ : ℂ))⁻¹ • (hsA Q - hsR Q) := by
  have hξ := hs_xi_ne Q
  ext f x
  simp only [hsA, hsR, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Unnormalized Hermite functions `uₙ = Rⁿ φ₀`. -/
private noncomputable def hsU : ℕ → 𝓢(ℝ, ℂ)
  | 0 => eigenSchwartz Q 0
  | n + 1 => hsR Q (hsU n)

private lemma hsA_hsU_zero : hsA Q (hsU Q 0) = 0 := by
  have hξ := hs_xi_ne Q
  ext x
  have hc : ⇑(eigenSchwartz Q 0) = Q.eigenfunction 0 := funext (eigenSchwartz_apply Q 0)
  simp only [hsU, hsA, _root_.add_apply, _root_.smul_apply, add_apply,
    smul_apply, smul_eq_mul, hsX_apply, hsP_apply, hc, Q.deriv_eigenfunction_zero, zero_apply]
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma hsA_hsU_succ (n : ℕ) :
    hsA Q (hsU Q (n + 1)) = (2 * ((n : ℂ) + 1)) • hsU Q n := by
  induction n with
  | zero =>
    show hsA Q (hsR Q (hsU Q 0)) = _
    rw [hsA_hsR, hsA_hsU_zero, map_zero, zero_add]; simp
  | succ n ih =>
    show hsA Q (hsR Q (hsU Q (n + 1))) = _
    rw [hsA_hsR, ih, map_smul]
    have hR : hsR Q (hsU Q n) = hsU Q (n + 1) := rfl
    rw [hR, ← add_smul]
    congr 1
    push_cast; ring

private lemma hsU_apply (n : ℕ) (x : ℝ) :
    hsU Q n x = (physHermite n (x / Q.ξ) : ℂ) * Q.eigenfunction 0 x := by
  induction n generalizing x with
  | zero => simp [hsU, eigenSchwartz_apply]
  | succ n ih =>
    have hξ := hs_xi_ne Q
    have hcoe : ⇑(hsU Q n) = fun t => (physHermite n (t / Q.ξ) : ℂ) * Q.eigenfunction 0 t :=
      funext ih
    show hsR Q (hsU Q n) x = _
    simp only [hsR, _root_.sub_apply, _root_.smul_apply, sub_apply,
      smul_apply, smul_eq_mul, hsX_apply, hsP_apply]
    rw [hcoe]
    beta_reduce
    rw [deriv_fun_mul (by fun_prop) (by fun_prop),
      Q.deriv_physHermite_characteristic_length, Q.deriv_eigenfunction_zero,
      physHermite_succ_apply']
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

private lemma eigenSchwartz_eq_smul (n : ℕ) :
    eigenSchwartz Q n = ((1 / √(2 ^ n * n ! : ℝ) : ℝ) : ℂ) • hsU Q n := by
  ext x
  rw [eigenSchwartz_apply, smul_apply, hsU_apply, Q.eigenfunction_eq_mul_eigenfunction_zero]
  simp only [smul_eq_mul]
  ring

/-! ### `L²` structure -/

private noncomputable abbrev hsJ : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  toLpCLM ℂ ℂ 2 volume

private lemma hsJ_inner (f g : 𝓢(ℝ, ℂ)) :
    ⟪hsJ f, hsJ g⟫_ℂ = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [toLpCLM_apply, toLpCLM_apply, inner_toL2_toL2_eq f g volume]
  congr 1; funext x; rw [RCLike.inner_apply]; ring

private lemma hsX_symm (f g : 𝓢(ℝ, ℂ)) : ⟪hsJ (hsX f), hsJ g⟫_ℂ = ⟪hsJ f, hsJ (hsX g)⟫_ℂ := by
  rw [hsJ_inner, hsJ_inner]
  congr 1; funext x
  rw [hsX_apply, hsX_apply, map_mul, Complex.conj_ofReal]; ring

private lemma hsP_skew (f g : 𝓢(ℝ, ℂ)) : ⟪hsJ (hsP f), hsJ g⟫_ℂ = -⟪hsJ f, hsJ (hsP g)⟫_ℂ := by
  have h := integral_bilinear_deriv_right_eq_neg_left f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h
  rw [hsJ_inner, hsJ_inner]
  simp only [hsP_apply]
  rw [h, neg_neg]

private lemma hsA_adj (f g : 𝓢(ℝ, ℂ)) :
    ⟪hsJ (hsA Q f), hsJ g⟫_ℂ = ⟪hsJ f, hsJ (hsR Q g)⟫_ℂ := by
  simp only [hsA, hsR, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, map_add, map_sub, map_smul, inner_add_left, inner_sub_right,
    inner_smul_left, inner_smul_right, hsX_symm, hsP_skew f g, map_inv₀, Complex.conj_ofReal]
  ring

private lemma hsR_adj (f g : 𝓢(ℝ, ℂ)) :
    ⟪hsJ (hsR Q f), hsJ g⟫_ℂ = ⟪hsJ f, hsJ (hsA Q g)⟫_ℂ := by
  rw [← inner_conj_symm, ← hsA_adj, inner_conj_symm]

private lemma hsU_norm_sq (n : ℕ) :
    ‖hsJ (hsU Q (n + 1))‖ ^ 2 = 2 * ((n : ℝ) + 1) * ‖hsJ (hsU Q n)‖ ^ 2 := by
  have h : ⟪hsJ (hsU Q (n + 1)), hsJ (hsU Q (n + 1))⟫_ℂ =
      (2 * ((n : ℂ) + 1)) * ⟪hsJ (hsU Q n), hsJ (hsU Q n)⟫_ℂ := by
    show ⟪hsJ (hsR Q (hsU Q n)), hsJ (hsU Q (n + 1))⟫_ℂ = _
    rw [hsR_adj, hsA_hsU_succ, map_smul, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  linear_combination h

private lemma hsU_norm_le_succ (n : ℕ) : ‖hsJ (hsU Q n)‖ ≤ ‖hsJ (hsU Q (n + 1))‖ := by
  have h := hsU_norm_sq Q n
  have h0 : 0 ≤ ‖hsJ (hsU Q n)‖ ^ 2 := by positivity
  have hle : ‖hsJ (hsU Q n)‖ ^ 2 ≤ ‖hsJ (hsU Q (n + 1))‖ ^ 2 := by
    rw [h]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle

private lemma hsU_norm_succ_le (n : ℕ) :
    ‖hsJ (hsU Q (n + 1))‖ ≤ 2 * ((n : ℝ) + 1) * ‖hsJ (hsU Q n)‖ := by
  have h := hsU_norm_sq Q n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : ‖hsJ (hsU Q (n + 1))‖ ^ 2 ≤ (2 * ((n : ℝ) + 1) * ‖hsJ (hsU Q n)‖) ^ 2 := by
    rw [h, mul_pow]
    have : 2 * ((n : ℝ) + 1) ≤ (2 * ((n : ℝ) + 1)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

private lemma hsJ_e (n : ℕ) :
    hsJ (eigenSchwartz Q n) = QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n) := by
  apply Lp.ext
  rw [toLpCLM_apply]
  refine ((eigenSchwartz Q n).coeFn_toLp two_ne_zero).trans ?_
  refine (Filter.EventuallyEq.of_eq (funext (eigenSchwartz_apply Q n))).trans ?_
  exact (QuantumMechanics.OneDimension.HilbertSpace.coe_mk_ae _).symm

private lemma hs_family : (fun n => hsJ (eigenSchwartz Q n)) =
    fun n => QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n) := funext (hsJ_e Q)

private lemma hs_orthonormal : Orthonormal ℂ (fun n => hsJ (eigenSchwartz Q n)) := by
  rw [hs_family]; exact Q.eigenfunction_orthonormal

private lemma hs_complete :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun n => hsJ (eigenSchwartz Q n)))).topologicalClosure := by
  rw [hs_family, Q.eigenfunction_completeness (fun hInt hL2 => real_plancherel_integral hInt hL2)]

/-- The Hermite functions as a Hilbert basis of `L²(ℝ)`. -/
private noncomputable def hsB : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mk (hs_orthonormal Q) (hs_complete Q)

private lemma hsB_apply (n : ℕ) : hsB Q n = hsJ (eigenSchwartz Q n) := by
  simp [hsB]

private lemma hs_norm_e (n : ℕ) : ‖hsJ (eigenSchwartz Q n)‖ = 1 := (hs_orthonormal Q).1 n

/-! ### Coefficient decay -/

/-- `K = A R`, with `K uₙ = 2(n+1) uₙ`. -/
private noncomputable def hsK : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := hsA Q ∘L hsR Q

private lemma hsK_e (n : ℕ) :
    hsK Q (eigenSchwartz Q n) = (2 * ((n : ℂ) + 1)) • eigenSchwartz Q n := by
  rw [eigenSchwartz_eq_smul, map_smul, smul_comm]
  congr 1
  exact hsA_hsU_succ Q n

private lemma hsK_symm (f g : 𝓢(ℝ, ℂ)) :
    ⟪hsJ f, hsJ (hsK Q g)⟫_ℂ = ⟪hsJ (hsK Q f), hsJ g⟫_ℂ := by
  simp only [hsK, ContinuousLinearMap.comp_apply]
  rw [← hsR_adj, hsA_adj]

private lemma hsK_pow_coeff (n k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ⟪hsJ (eigenSchwartz Q n), hsJ ((hsK Q ^ k) f)⟫_ℂ =
      (2 * ((n : ℂ) + 1)) ^ k * ⟪hsJ (eigenSchwartz Q n), hsJ f⟫_ℂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, hsK_symm, hsK_e, map_smul, inner_smul_left,
      ih, pow_succ']
    simp only [map_mul, map_add, map_one, map_natCast, map_ofNat]
    ring

private lemma hs_norm_two (n : ℕ) : ‖(2 * ((n : ℂ) + 1))‖ = 2 * ((n : ℝ) + 1) := by
  have h : (2 * ((n : ℂ) + 1)) = ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma hs_coeff_bound (f : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ‖⟪hsJ (eigenSchwartz Q n), hsJ f⟫_ℂ‖ * (2 * ((n : ℝ) + 1)) ^ k ≤ ‖hsJ ((hsK Q ^ k) f)‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (hsJ (eigenSchwartz Q n)) (hsJ ((hsK Q ^ k) f))
  rw [hsK_pow_coeff, hs_norm_e, one_mul, norm_mul, norm_pow, hs_norm_two] at h
  rw [mul_comm]; exact h

private lemma hs_coeff_bound' (f : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ‖⟪hsJ (eigenSchwartz Q n), hsJ f⟫_ℂ‖ * ((n : ℝ) + 1) ^ k ≤ ‖hsJ ((hsK Q ^ k) f)‖ := by
  refine le_trans ?_ (hs_coeff_bound Q f k n)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _)

/-- Rapid decay of the Hermite coefficients of a Schwartz function. -/
theorem hermiteSchwartz_coeff_decay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖⟪(eigenSchwartz Q n).toLp 2, f.toLp 2⟫_ℂ‖ * ((n : ℝ) + 1) ^ k ≤ C :=
  ⟨_, hs_coeff_bound' Q f k⟩

/-! ### Polynomial bounds of `‖T uₙ‖` for words `T` in `x` and `d/dx` -/

/-- `T` grows at most polynomially along the Hermite functions (relative to `‖uₙ‖`). -/
private def hsQ (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ n : ℕ,
    ‖hsJ (T (hsU Q n))‖ ≤ C * ((n : ℝ) + 1) ^ r * ‖hsJ (hsU Q n)‖

private lemma hsQ_id : hsQ Q (ContinuousLinearMap.id ℂ _) :=
  ⟨1, zero_le_one, 0, fun n => by simp⟩

private lemma hsQ_R {T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hT : hsQ Q T) : hsQ Q (T ∘L hsR Q) := by
  obtain ⟨C, hC, r, h⟩ := hT
  refine ⟨C * 2 ^ (r + 1), by positivity, r + 1, fun n => ?_⟩
  have e : (T ∘L hsR Q) (hsU Q n) = T (hsU Q (n + 1)) := rfl
  rw [e]
  have h1 : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  calc ‖hsJ (T (hsU Q (n + 1)))‖ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ r * ‖hsJ (hsU Q (n + 1))‖ :=
        h (n + 1)
    _ ≤ C * (2 * ((n : ℝ) + 1)) ^ r * (2 * ((n : ℝ) + 1) * ‖hsJ (hsU Q n)‖) := by
        gcongr
        exact hsU_norm_succ_le Q n
    _ = C * 2 ^ (r + 1) * ((n : ℝ) + 1) ^ (r + 1) * ‖hsJ (hsU Q n)‖ := by rw [mul_pow]; ring

private lemma hsQ_A {T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hT : hsQ Q T) : hsQ Q (T ∘L hsA Q) := by
  obtain ⟨C, hC, r, h⟩ := hT
  refine ⟨2 * C, by positivity, r + 1, fun n => ?_⟩
  cases n with
  | zero =>
    rw [ContinuousLinearMap.comp_apply, hsA_hsU_zero, map_zero, map_zero, norm_zero]
    positivity
  | succ m =>
    rw [ContinuousLinearMap.comp_apply, hsA_hsU_succ, map_smul, map_smul, norm_smul, hs_norm_two]
    have h1 := hsU_norm_le_succ Q m
    have h2 : ((m : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    calc 2 * ((m : ℝ) + 1) * ‖hsJ (T (hsU Q m))‖
        ≤ 2 * ((m : ℝ) + 1) * (C * ((m : ℝ) + 1) ^ r * ‖hsJ (hsU Q m)‖) := by
          gcongr; exact h m
      _ = 2 * C * ((m : ℝ) + 1) ^ (r + 1) * ‖hsJ (hsU Q m)‖ := by ring
      _ ≤ 2 * C * (((m + 1 : ℕ) : ℝ) + 1) ^ (r + 1) * ‖hsJ (hsU Q (m + 1))‖ := by gcongr

private lemma hsQ_comb {T₁ T₂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (h₁ : hsQ Q T₁) (h₂ : hsQ Q T₂)
    (a b : ℂ) : hsQ Q (a • T₁ + b • T₂) := by
  obtain ⟨C₁, hC₁, r₁, h1⟩ := h₁
  obtain ⟨C₂, hC₂, r₂, h2⟩ := h₂
  refine ⟨‖a‖ * C₁ + ‖b‖ * C₂, by positivity, r₁ + r₂, fun n => ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have p1 : ((n : ℝ) + 1) ^ r₁ ≤ ((n : ℝ) + 1) ^ (r₁ + r₂) := pow_le_pow_right₀ hn (by omega)
  have p2 : ((n : ℝ) + 1) ^ r₂ ≤ ((n : ℝ) + 1) ^ (r₁ + r₂) := pow_le_pow_right₀ hn (by omega)
  calc ‖a • hsJ (T₁ (hsU Q n)) + b • hsJ (T₂ (hsU Q n))‖
      ≤ ‖a‖ * ‖hsJ (T₁ (hsU Q n))‖ + ‖b‖ * ‖hsJ (T₂ (hsU Q n))‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    _ ≤ ‖a‖ * (C₁ * ((n : ℝ) + 1) ^ r₁ * ‖hsJ (hsU Q n)‖) +
          ‖b‖ * (C₂ * ((n : ℝ) + 1) ^ r₂ * ‖hsJ (hsU Q n)‖) := by
        gcongr; exacts [h1 n, h2 n]
    _ ≤ ‖a‖ * (C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) * ‖hsJ (hsU Q n)‖) +
          ‖b‖ * (C₂ * ((n : ℝ) + 1) ^ (r₁ + r₂) * ‖hsJ (hsU Q n)‖) := by gcongr
    _ = _ := by ring

private lemma hsQ_X {T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hT : hsQ Q T) : hsQ Q (T ∘L hsX) := by
  have e : T ∘L hsX = ((Q.ξ : ℂ) / 2) • (T ∘L hsA Q) + ((Q.ξ : ℂ) / 2) • (T ∘L hsR Q) := by
    rw [hsX_eq Q]; ext1 f
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, map_add, map_smul]
    module
  rw [e]; exact hsQ_comb Q (hsQ_A Q hT) (hsQ_R Q hT) _ _

private lemma hsQ_P {T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hT : hsQ Q T) : hsQ Q (T ∘L hsP) := by
  have e : T ∘L hsP = (2 * (Q.ξ : ℂ))⁻¹ • (T ∘L hsA Q) + (-(2 * (Q.ξ : ℂ))⁻¹) • (T ∘L hsR Q) := by
    rw [hsP_eq Q]; ext1 f
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.sub_apply, _root_.smul_apply, map_sub, map_smul]
    module
  rw [e]; exact hsQ_comb Q (hsQ_A Q hT) (hsQ_R Q hT) _ _

private lemma hsQ_pow {S : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)}
    (hS : ∀ T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ), hsQ Q T → hsQ Q (T ∘L S)) (k : ℕ) :
    ∀ T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ), hsQ Q T → hsQ Q (T ∘L (S ^ k)) := by
  induction k with
  | zero =>
    intro T hT
    have e : T ∘L (S ^ 0) = T := by ext1 f; simp
    rw [e]; exact hT
  | succ k ih =>
    intro T hT
    have e : T ∘L (S ^ (k + 1)) = (T ∘L (S ^ k)) ∘L S := by
      ext1 f; simp [pow_succ, ContinuousLinearMap.mul_apply]
    rw [e]; exact hS _ (ih T hT)

/-- Bound on a Hermite function from the polynomial bound of `T`. -/
private lemma hsQ_e {T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hT : hsQ Q T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ n : ℕ, ‖hsJ (T (eigenSchwartz Q n))‖ ≤ C * ((n : ℝ) + 1) ^ r := by
  obtain ⟨C, hC, r, h⟩ := hT
  refine ⟨C, hC, r, fun n => ?_⟩
  have hn := hs_norm_e Q n
  rw [eigenSchwartz_eq_smul, map_smul, norm_smul] at hn
  rw [eigenSchwartz_eq_smul, map_smul, map_smul, norm_smul]
  calc _ ≤ ‖((1 / √(2 ^ n * n ! : ℝ) : ℝ) : ℂ)‖ * (C * ((n : ℝ) + 1) ^ r * ‖hsJ (hsU Q n)‖) := by
        gcongr; exact h n
    _ = C * ((n : ℝ) + 1) ^ r * (‖((1 / √(2 ^ n * n ! : ℝ) : ℝ) : ℂ)‖ * ‖hsJ (hsU Q n)‖) := by
        ring
    _ = C * ((n : ℝ) + 1) ^ r := by rw [hn, mul_one]

/-! ### Formal adjoints -/

private def hsAdj (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) : Prop :=
  ∀ a : 𝓢(ℝ, ℂ), ∃ v : 𝓢(ℝ, ℂ), ∀ g : 𝓢(ℝ, ℂ), ⟪hsJ a, hsJ (T g)⟫_ℂ = ⟪hsJ v, hsJ g⟫_ℂ

private lemma hsAdj_X : hsAdj hsX := fun a => ⟨hsX a, fun g => (hsX_symm a g).symm⟩

private lemma hsAdj_P : hsAdj hsP := fun a => ⟨-hsP a, fun g => by
  rw [map_neg, inner_neg_left, hsP_skew, neg_neg]⟩

private lemma hsAdj_comp {T₁ T₂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (h₁ : hsAdj T₁) (h₂ : hsAdj T₂) :
    hsAdj (T₁ ∘L T₂) := fun a => by
  obtain ⟨v₁, hv₁⟩ := h₁ a
  obtain ⟨v₂, hv₂⟩ := h₂ v₁
  exact ⟨v₂, fun g => by rw [ContinuousLinearMap.comp_apply, hv₁, hv₂]⟩

private lemma hsAdj_pow {S : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hS : hsAdj S) (k : ℕ) : hsAdj (S ^ k) := by
  induction k with
  | zero => exact fun a => ⟨a, fun g => by simp⟩
  | succ k ih =>
    have e : S ^ (k + 1) = (S ^ k) ∘L S := by rw [pow_succ]; rfl
    rw [e]; exact hsAdj_comp ih hS

/-! ### Sup bound and Schwartz seminorms -/

private lemma hs_normsq (g : 𝓢(ℝ, ℂ)) : ‖hsJ g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 := by
  have h2 : (fun t => starRingEnd ℂ (g t) * g t) = fun t => ((‖g t‖ ^ 2 : ℝ) : ℂ) :=
    funext fun t => by rw [Complex.conj_mul']; push_cast; rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hsJ_inner, h2, integral_complex_ofReal]
  simp

private lemma hs_int_sq (g : 𝓢(ℝ, ℂ)) : Integrable (fun t => ‖g t‖ ^ 2) := by
  have h : MemLp g ((2 : ℕ) : ℝ≥0∞) volume := by simpa using g.memLp 2 two_ne_zero volume
  exact h.integrable_norm_pow two_ne_zero

private lemma hs_sup (g : 𝓢(ℝ, ℂ)) (x : ℝ) : ‖g x‖ ≤ ‖hsJ g‖ + ‖hsJ (hsP g)‖ := by
  set H : ℝ → ℝ := fun t => ‖g t‖ ^ 2 + ‖deriv g t‖ ^ 2 with hH
  have hHint : Integrable H := (hs_int_sq g).add (hs_int_sq (hsP g))
  have hderiv : ∀ t, HasDerivAt (fun t => ‖g t‖ ^ 2)
      (2 * inner ℝ (g t) (deriv g t)) t := fun t => (g.hasDerivAt t).norm_sq
  have hbound : ∀ t, |2 * inner ℝ (g t) (deriv g t)| ≤ H t := fun t => by
    have h := abs_real_inner_le_norm (g t) (deriv g t)
    rw [abs_mul, abs_two]
    nlinarith [sq_nonneg (‖g t‖ - ‖deriv g t‖)]
  have hcont : Continuous (fun t => 2 * inner ℝ (g t) (deriv g t)) := by
    have h1 : Continuous (deriv g) := (hsP g).continuous
    exact continuous_const.mul (g.continuous.inner h1)
  have hint : Integrable (fun t => 2 * inner ℝ (g t) (deriv g t)) :=
    hHint.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hbound t)
  have htend : Tendsto (fun t => ‖g t‖ ^ 2) atBot (𝓝 0) := by
    have h := ((g.tendsto_cocompact).norm.pow 2)
    rw [norm_zero, zero_pow two_ne_zero] at h
    exact h.mono_left atBot_le_cocompact
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto (a := x) (f := fun t => ‖g t‖ ^ 2)
    ((g.continuous.norm.pow 2).continuousWithinAt) (fun t _ => hderiv t) hint.integrableOn htend
  rw [sub_zero] at hFTC
  have hle : ‖g x‖ ^ 2 ≤ (‖hsJ g‖ + ‖hsJ (hsP g)‖) ^ 2 := by
    calc ‖g x‖ ^ 2 = ∫ t in Iic x, 2 * inner ℝ (g t) (deriv g t) := hFTC.symm
      _ ≤ ∫ t in Iic x, H t :=
          setIntegral_mono hint.integrableOn hHint.integrableOn
            (fun t => (le_abs_self _).trans (hbound t))
      _ ≤ ∫ t, H t := setIntegral_le_integral hHint (Eventually.of_forall fun t => by positivity)
      _ = ‖hsJ g‖ ^ 2 + ‖hsJ (hsP g)‖ ^ 2 := by
          show ∫ t, (‖g t‖ ^ 2 + ‖(hsP g) t‖ ^ 2) = _
          rw [integral_add (hs_int_sq g) (hs_int_sq (hsP g)), hs_normsq, hs_normsq]
      _ ≤ _ := by nlinarith [norm_nonneg (hsJ g), norm_nonneg (hsJ (hsP g))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

private lemma hsXpow_apply (k : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : (hsX ^ k) g x = (x : ℂ) ^ k * g x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, hsX_apply, ih]; ring

private lemma hsPpow_apply (l : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : (hsP ^ l) g x = iteratedDeriv l g x := by
  induction l generalizing g with
  | zero => simp
  | succ l ih => rw [pow_succ, ContinuousLinearMap.mul_apply, ih, iteratedDeriv_succ']; rfl

/-- The word `x^k (d/dx)^l`. -/
private noncomputable def hsW (k l : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := (hsX ^ k) ∘L (hsP ^ l)

private lemma hs_seminorm_le (k l : ℕ) (g : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k l g ≤ ‖hsJ (hsW k l g)‖ + ‖hsJ ((hsP ∘L hsW k l) g)‖ := by
  refine SchwartzMap.seminorm_le_bound' ℂ k l g (by positivity) fun x => ?_
  have h := hs_sup (hsW k l g) x
  rw [hsW, ContinuousLinearMap.comp_apply, hsXpow_apply, hsPpow_apply, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private lemma hsQ_W (k l : ℕ) : hsQ Q (hsW k l) := by
  have e : hsW k l = ((ContinuousLinearMap.id ℂ _) ∘L (hsX ^ k)) ∘L (hsP ^ l) := by
    simp [hsW, ContinuousLinearMap.id_comp]
  rw [e]
  exact hsQ_pow Q (fun T hT => hsQ_P Q hT) l _
    (hsQ_pow Q (fun T hT => hsQ_X Q hT) k _ (hsQ_id Q))

private lemma hsQ_PW (k l : ℕ) : hsQ Q (hsP ∘L hsW k l) := by
  have e : hsP ∘L hsW k l = ((ContinuousLinearMap.id ℂ _ ∘L hsP) ∘L (hsX ^ k)) ∘L (hsP ^ l) := by
    simp [hsW, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
  rw [e]
  exact hsQ_pow Q (fun T hT => hsQ_P Q hT) l _
    (hsQ_pow Q (fun T hT => hsQ_X Q hT) k _ (hsQ_P Q (hsQ_id Q)))

private lemma hsAdj_W (k l : ℕ) : hsAdj (hsW k l) :=
  hsAdj_comp (hsAdj_pow hsAdj_X k) (hsAdj_pow hsAdj_P l)

private lemma hsAdj_PW (k l : ℕ) : hsAdj (hsP ∘L hsW k l) := hsAdj_comp hsAdj_P (hsAdj_W k l)

/-- Every Schwartz seminorm of the Hermite functions grows at most polynomially in `n`. -/
theorem hermiteSchwartz_seminorm_poly (k l : ℕ) :
    ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ,
      SchwartzMap.seminorm ℂ k l (eigenSchwartz Q n) ≤ C * ((n : ℝ) + 1) ^ r := by
  obtain ⟨C₁, hC₁, r₁, h1⟩ := hsQ_e Q (hsQ_W Q k l)
  obtain ⟨C₂, hC₂, r₂, h2⟩ := hsQ_e Q (hsQ_PW Q k l)
  refine ⟨C₁ + C₂, r₁ + r₂, fun n => ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have p1 : ((n : ℝ) + 1) ^ r₁ ≤ ((n : ℝ) + 1) ^ (r₁ + r₂) := pow_le_pow_right₀ hn (by omega)
  have p2 : ((n : ℝ) + 1) ^ r₂ ≤ ((n : ℝ) + 1) ^ (r₁ + r₂) := pow_le_pow_right₀ hn (by omega)
  calc _ ≤ _ := hs_seminorm_le k l (eigenSchwartz Q n)
    _ ≤ C₁ * ((n : ℝ) + 1) ^ r₁ + C₂ * ((n : ℝ) + 1) ^ r₂ := add_le_add (h1 n) (h2 n)
    _ ≤ C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) + C₂ * ((n : ℝ) + 1) ^ (r₁ + r₂) := by gcongr
    _ = _ := by ring

/-! ### Convergence of the Hermite expansion in every seminorm -/

private lemma hs_summable_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- For a word `W` with polynomial growth and a formal adjoint, `W` applied to the Hermite
partial sums of `f` converges to `W f` in `L²`. -/
private lemma hs_tendsto_word (f : 𝓢(ℝ, ℂ)) {W : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)} (hQ : hsQ Q W)
    (hA : hsAdj W) :
    Tendsto (fun N : ℕ => hsJ (W (∑ n ∈ Finset.range N,
      ⟪hsJ (eigenSchwartz Q n), hsJ f⟫_ℂ • eigenSchwartz Q n))) atTop (𝓝 (hsJ (W f))) := by
  set a : ℕ → ℂ := fun n => ⟪hsJ (eigenSchwartz Q n), hsJ f⟫_ℂ with ha
  obtain ⟨C, hC, r, hW⟩ := hsQ_e Q hQ
  set B := ‖hsJ ((hsK Q ^ (r + 2)) f)‖ with hB
  have hterm : ∀ n : ℕ, ‖a n • hsJ (W (eigenSchwartz Q n))‖ ≤ B * C * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [norm_smul]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have h1 : ‖a n‖ ≤ B / ((n : ℝ) + 1) ^ (r + 2) := by
      rw [le_div_iff₀ (by positivity)]; exact hs_coeff_bound' Q f (r + 2) n
    calc ‖a n‖ * ‖hsJ (W (eigenSchwartz Q n))‖
        ≤ (B / ((n : ℝ) + 1) ^ (r + 2)) * (C * ((n : ℝ) + 1) ^ r) :=
          mul_le_mul h1 (hW n) (norm_nonneg _) (by positivity)
      _ = B * C * (1 / ((n : ℝ) + 1) ^ 2) := by
          field_simp; ring
  have hsum : Summable (fun n => a n • hsJ (W (eigenSchwartz Q n))) :=
    Summable.of_norm_bounded (hs_summable_sq.mul_left (B * C)) hterm
  have hpart : ∀ N : ℕ, hsJ (W (∑ n ∈ Finset.range N, a n • eigenSchwartz Q n)) =
      ∑ n ∈ Finset.range N, a n • hsJ (W (eigenSchwartz Q n)) := by
    intro N; simp only [map_sum, map_smul]
  have hlim := hsum.hasSum.tendsto_sum_nat
  set σ := ∑' n, a n • hsJ (W (eigenSchwartz Q n)) with hσdef
  have hSf : Tendsto (fun N : ℕ => hsJ (∑ n ∈ Finset.range N, a n • eigenSchwartz Q n)) atTop
      (𝓝 (hsJ f)) := by
    have h := ((hsB Q).hasSum_repr (hsJ f)).tendsto_sum_nat
    simp only [HilbertBasis.repr_apply_apply, hsB_apply] at h
    refine h.congr fun N => ?_
    simp only [map_sum, map_smul, ha]
  have hcoord : ∀ m, ⟪hsB Q m, σ⟫_ℂ = ⟪hsB Q m, hsJ (W f)⟫_ℂ := by
    intro m
    obtain ⟨v, hv⟩ := hA (eigenSchwartz Q m)
    rw [hsB_apply, hv]
    have t1 : Tendsto (fun N : ℕ => ⟪hsJ (eigenSchwartz Q m),
        hsJ (W (∑ n ∈ Finset.range N, a n • eigenSchwartz Q n))⟫_ℂ) atTop
        (𝓝 ⟪hsJ (eigenSchwartz Q m), σ⟫_ℂ) := by
      simp only [hpart]; exact tendsto_const_nhds.inner hlim
    have t2 : Tendsto (fun N : ℕ => ⟪hsJ (eigenSchwartz Q m),
        hsJ (W (∑ n ∈ Finset.range N, a n • eigenSchwartz Q n))⟫_ℂ) atTop
        (𝓝 ⟪hsJ v, hsJ f⟫_ℂ) := by
      simp only [hv]; exact tendsto_const_nhds.inner hSf
    exact tendsto_nhds_unique t1 t2
  have hzero : σ - hsJ (W f) = 0 := by
    have h := (hsB Q).hasSum_repr (σ - hsJ (W f))
    have h0 : (fun i => (hsB Q).repr (σ - hsJ (W f)) i • hsB Q i) = fun _ => 0 := by
      funext i; rw [HilbertBasis.repr_apply_apply, inner_sub_right, hcoord, sub_self, zero_smul]
    rw [h0] at h; exact h.unique hasSum_zero
  have hσ : σ = hsJ (W f) := sub_eq_zero.mp hzero
  rw [← hσ]
  exact hlim.congr fun N => (hpart N).symm

/-- The Hermite expansion of a Schwartz function converges to it in the Schwartz topology. -/
theorem hermiteSchwartz_expansion_tendsto (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ⟪(eigenSchwartz Q n).toLp 2, f.toLp 2⟫_ℂ • eigenSchwartz Q n) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ f]
  rintro ⟨k, l⟩ ε hε
  have t1 := hs_tendsto_word Q f (hsQ_W Q k l) (hsAdj_W k l)
  have t2 := hs_tendsto_word Q f (hsQ_PW Q k l) (hsAdj_PW k l)
  have u1 := tendsto_iff_norm_sub_tendsto_zero.mp t1
  have u2 := tendsto_iff_norm_sub_tendsto_zero.mp t2
  have u := u1.add u2
  rw [add_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds hε)] with N hN
  rw [schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (hs_seminorm_le k l _) ?_
  simp only [map_sub] at hN ⊢
  exact hN

/-- The span of the Hermite functions is dense in `𝓢(ℝ, ℂ)` for the Schwartz topology. -/
theorem hermiteSchwartz_span_dense :
    Dense (Submodule.span ℂ (Set.range (eigenSchwartz Q)) : Set 𝓢(ℝ, ℂ)) := by
  intro f
  refine mem_closure_of_tendsto (hermiteSchwartz_expansion_tendsto Q f)
    (Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end Coelestis.AdvancedQuantum
