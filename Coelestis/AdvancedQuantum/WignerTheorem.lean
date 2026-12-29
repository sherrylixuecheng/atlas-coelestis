import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# QA-03 · Wigner's theorem on symmetry transformations (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/WignerTheorem.lean`, under the
same names. Catalogue id QA-03. Setting: a finite-dimensional complex inner-product space `E`; a
symmetry is a map `T : E → E` with `‖⟨T x, T y⟩‖ = ‖⟨x, y⟩‖` for all unit vectors `x, y`
(Bargmann's form; no linearity, continuity or surjectivity assumed).

**Proof sketch** (coordinate proof in the style of Bargmann 1964). Fix an orthonormal basis
`e_k` of `E` and a base index `0`.
1. The images `T e_k` are orthonormal, hence (by counting dimensions) an orthonormal basis. Rephase
   them, `f_k = φ_k T e_k` with `|φ_k| = 1`, so that `T((e_0 + e_j)/√2)` is a phase times
   `(f_0 + f_j)/√2` for every `j ≠ 0`. For a unit vector `x` with coordinates `x_k = ⟨e_k, x⟩`
   and `c_k = ⟨f_k, T x⟩`, this gives `|c_k| = |x_k|` and `|c_0 + c_j| = |x_0 + x_j|`.
2. The image of `(e_0 + i e_j)/√2` is a phase times `(f_0 ± i f_j)/√2`; the sign makes the
   pair `(0, j)` "linear" (`conj c_0 · c_j = conj x_0 · x_j` for all `x`) or "antilinear"
   (`conj c_0 · c_j = conj (conj x_0 · x_j)`).
3. A linear pair `(0, j)` and an antilinear pair `(0, j')` with `j ≠ j'` contradict each other:
   compare the images of `(e_0 + e_j + e_j')/√3` and `(e_0 + i e_j + i e_j')/√3`, whose transition
   probability would come out as `1/9` instead of `5/9`.
4. If every pair is linear, let `U` be the unitary `e_k ↦ f_k`. For `x_0 ≠ 0` the relations of
   step 2 give `c = (c_0 / x_0) x`, i.e. `T x = λ U x` with `|λ| = 1`. For `x_0 = 0`, apply this to
   `y = (e_0 + x)/√2` and use `|⟨y, x⟩| = 1/√2` to get `|⟨U x, T x⟩| = 1`; equality in
   Cauchy–Schwarz (`norm_inner_eq_norm_iff`) then gives `T x = λ U x`.
5. If every pair is antilinear, apply step 4 to `K ∘ T`, where `K` conjugates the coordinates in
   the basis `f` (an antiunitary built here as `WignerAux.conjOf`); then `U = K ∘ (e_k ↦ f_k)` is
   antiunitary.
The converse uses `⟨U x, U y⟩ = ⟨x, y⟩` for unitaries (Mathlib) and `⟨U x, U y⟩ = conj ⟨x, y⟩`
for antiunitaries (proved here by real polarization).

Reused: Mathlib orthonormal bases (`OrthonormalBasis`, `stdOrthonormalBasis`,
`OrthonormalBasis.equiv`), Parseval (`OrthonormalBasis.sum_sq_norm_inner_right`), and
`norm_inner_eq_norm_iff`.
-/
open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum

namespace WignerAux

/-! ### Elementary facts about complex numbers -/

theorem alg_lin (p q a b : ℂ) (hp : ‖p‖ = ‖a‖) (hq : ‖q‖ = ‖b‖) (h1 : ‖p + q‖ = ‖a + b‖)
    (h2 : ‖p - I * q‖ = ‖a - I * b‖) : conj p * q = conj a * b := by
  have e : ∀ {z w : ℂ}, ‖z‖ = ‖w‖ → normSq z = normSq w := fun h => by
    rw [← Complex.sq_norm, ← Complex.sq_norm, h]
  have hp' := e hp; have hq' := e hq; have h1' := e h1; have h2' := e h2
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im] at hp' hq' h1' h2'
  apply Complex.ext <;> simp <;> nlinarith

theorem alg_anti (p q a b : ℂ) (hp : ‖p‖ = ‖a‖) (hq : ‖q‖ = ‖b‖) (h1 : ‖p + q‖ = ‖a + b‖)
    (h2 : ‖p + I * q‖ = ‖a - I * b‖) : conj p * q = conj (conj a * b) := by
  have hSum : ‖conj p + conj q‖ = ‖a + b‖ := by
    rwa [← map_add, Complex.norm_conj]
  have hRotated : ‖conj p - I * conj q‖ = ‖a - I * b‖ := by
    rw [← Complex.norm_conj (p + I * q), map_add, map_mul, Complex.conj_I, neg_mul,
      ← sub_eq_add_neg] at h2
    exact h2
  have h := alg_lin (conj p) (conj q) a b (by simpa only [Complex.norm_conj] using hp)
    (by simpa only [Complex.norm_conj] using hq) hSum hRotated
  simpa only [map_mul, Complex.conj_conj] using congrArg conj h

theorem alg_rot (p q : ℂ) (hpq : ‖q‖ = ‖p‖) (h : ‖p + q‖ ^ 2 = 2 * ‖p‖ ^ 2) :
    q = I * p ∨ q = -(I * p) := by
  rw [Complex.sq_norm, Complex.sq_norm] at h
  have hq : normSq q = normSq p := by rw [← Complex.sq_norm, ← Complex.sq_norm, hpq]
  simp only [normSq_apply, add_re, add_im] at h hq
  have hdot : p.re * q.re + p.im * q.im = 0 := by nlinarith
  have hcross : (p.im * q.re - p.re * q.im - (p.re * p.re + p.im * p.im)) *
      (p.im * q.re - p.re * q.im + (p.re * p.re + p.im * p.im)) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcross with h' | h'
  · right
    have : (q.re - p.im) ^ 2 + (q.im + p.re) ^ 2 = 0 := by nlinarith
    have h1 : q.re - p.im = 0 := by nlinarith [sq_nonneg (q.re - p.im), sq_nonneg (q.im + p.re)]
    have h2 : q.im + p.re = 0 := by nlinarith [sq_nonneg (q.re - p.im), sq_nonneg (q.im + p.re)]
    apply Complex.ext <;> simp <;> linarith
  · left
    have : (q.re + p.im) ^ 2 + (q.im - p.re) ^ 2 = 0 := by nlinarith
    have h1 : q.re + p.im = 0 := by nlinarith [sq_nonneg (q.re + p.im), sq_nonneg (q.im - p.re)]
    have h2 : q.im - p.re = 0 := by nlinarith [sq_nonneg (q.re + p.im), sq_nonneg (q.im - p.re)]
    apply Complex.ext <;> simp <;> linarith

/-- If `conj p * q = conj p * r` with `p ≠ 0` then `q = r`. -/
theorem cancel_conj {p q r : ℂ} (hp : p ≠ 0) (h : conj p * q = conj p * r) : q = r :=
  mul_left_cancel₀ ((map_ne_zero _).2 hp) h

/-- `1/√2` and `1/√3`. -/
noncomputable def sH : ℝ := (Real.sqrt 2)⁻¹
noncomputable def tH : ℝ := (Real.sqrt 3)⁻¹

theorem sH_pos : 0 < sH := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
theorem tH_pos : 0 < tH := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
theorem csH_mul : (sH : ℂ) * sH = 1 / 2 := by
  rw [← Complex.ofReal_mul, sH, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
theorem sH_mul : sH * sH = 1 / 2 := by
  rw [sH, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
theorem ctH_mul : (tH : ℂ) * tH = 1 / 3 := by
  rw [← Complex.ofReal_mul, tH, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
theorem norm_csH : ‖(sH : ℂ)‖ = sH := by simp [Complex.norm_real, abs_of_pos sH_pos]
theorem norm_ctH : ‖(tH : ℂ)‖ = tH := by simp [Complex.norm_real, abs_of_pos tH_pos]
theorem csH_ne : (sH : ℂ) ≠ 0 := by exact_mod_cast sH_pos.ne'
theorem ctH_ne : (tH : ℂ) ≠ 0 := by exact_mod_cast tH_pos.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Maps on unit vectors that preserve all transition probabilities `|⟨x, y⟩|`. -/
def IsWigner (T : E → E) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖

theorem norm_eq_one_of_inner_self {v : E} (h : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
  have h'' : ‖v‖ ^ 2 = 1 := by exact_mod_cast h'
  nlinarith [norm_nonneg v]

theorem IsWigner.norm_map {T : E → E} (hT : IsWigner T) {x : E} (hx : ‖x‖ = 1) : ‖T x‖ = 1 := by
  have h := hT x x hx hx
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx] at h
  simp at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (T x)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem eq_of_inner_basis (b : OrthonormalBasis ι ℂ E) {x y : E}
    (h : ∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) : x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]; simp_rw [h]

/-! ### Complex conjugation with respect to an orthonormal basis -/

theorem inner_conjSum (b : OrthonormalBasis ι ℂ E) (x : E) (k : ι) :
    ⟪b k, ∑ l, conj ⟪b l, x⟫_ℂ • b l⟫_ℂ = conj ⟪b k, x⟫_ℂ := by
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

/-- The antiunitary `x ↦ ∑ conj ⟨b k, x⟩ b k` (complex conjugation of coordinates in `b`). -/
noncomputable def conjOf (b : OrthonormalBasis ι ℂ E) : E ≃ₗᵢ⋆[ℂ] E :=
  { toFun := fun x => ∑ k, conj ⟪b k, x⟫_ℂ • b k
    invFun := fun x => ∑ k, conj ⟪b k, x⟫_ℂ • b k
    map_add' := fun x y => by simp [inner_add_right, Finset.sum_add_distrib, add_smul]
    map_smul' := fun c x => by simp [inner_smul_right, Finset.smul_sum, smul_smul]
    left_inv := fun x => eq_of_inner_basis b fun k => by
      dsimp only; rw [inner_conjSum, inner_conjSum, Complex.conj_conj]
    right_inv := fun x => eq_of_inner_basis b fun k => by
      dsimp only; rw [inner_conjSum, inner_conjSum, Complex.conj_conj]
    norm_map' := fun x => by
      have h := b.sum_sq_norm_inner_right (∑ k, conj ⟪b k, x⟫_ℂ • b k)
      simp only [inner_conjSum, Complex.norm_conj, b.sum_sq_norm_inner_right] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm }

theorem inner_conjOf (b : OrthonormalBasis ι ℂ E) (x : E) (k : ι) :
    ⟪b k, conjOf b x⟫_ℂ = conj ⟪b k, x⟫_ℂ := inner_conjSum b x k

theorem inner_conjOf_conjOf (b : OrthonormalBasis ι ℂ E) (x y : E) :
    ⟪conjOf b x, conjOf b y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  rw [← b.sum_inner_mul_inner x y, ← b.sum_inner_mul_inner]
  simp only [map_sum, map_mul]
  congr 1; ext k
  rw [inner_conjOf, ← inner_conj_symm (conjOf b x), inner_conjOf]
  simp [inner_conj_symm, mul_comm]

theorem conjOf_conjOf (b : OrthonormalBasis ι ℂ E) (x : E) : conjOf b (conjOf b x) = x :=
  (conjOf b).symm_apply_apply x

/-! ### Coefficient bookkeeping -/

/-- Linear relation of the `j`-th coefficient to the base coefficient. -/
def LinAt (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E) (j : ι) : Prop :=
  ∀ x : E, ‖x‖ = 1 → conj ⟪b' i0, T x⟫_ℂ * ⟪b' j, T x⟫_ℂ = conj ⟪b i0, x⟫_ℂ * ⟪b j, x⟫_ℂ

/-- Antilinear relation of the `j`-th coefficient to the base coefficient. -/
def AntiAt (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E) (j : ι) : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    conj ⟪b' i0, T x⟫_ℂ * ⟪b' j, T x⟫_ℂ = conj (conj ⟪b i0, x⟫_ℂ * ⟪b j, x⟫_ℂ)

variable (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E)

/-- Hypothesis `P1`: moduli of coefficients are preserved. -/
def CoeffNorm : Prop := ∀ x : E, ‖x‖ = 1 → ∀ k, ‖⟪b' k, T x⟫_ℂ‖ = ‖⟪b k, x⟫_ℂ‖

omit [DecidableEq ι] in
theorem coeff_zero {b b' : OrthonormalBasis ι ℂ E} {T : E → E} (hP : CoeffNorm b b' T) {x : E}
    (hx : ‖x‖ = 1) {k : ι} (h : ⟪b k, x⟫_ℂ = 0) : ⟪b' k, T x⟫_ℂ = 0 := by
  have := hP x hx k; rw [h, norm_zero] at this; exact norm_eq_zero.1 this


/-- Simp set for inner products of combinations of basis vectors. -/
macro "inner_simp" b:term "," b':term : tactic =>
  `(tactic| simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, ($b).inner_eq_ite, ($b').inner_eq_ite, ite_true, ite_false,
    Complex.conj_ofReal, Complex.conj_I, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    sub_zero, map_one, map_zero, one_mul])

theorem lin_or_anti (hT : IsWigner T) (hP : CoeffNorm b b' T) {j : ι} (hj : j ≠ i0)
    (hU : ∀ x : E, ‖x‖ = 1 →
      ‖⟪b' i0, T x⟫_ℂ + ⟪b' j, T x⟫_ℂ‖ = ‖⟪b i0, x⟫_ℂ + ⟪b j, x⟫_ℂ‖) :
    LinAt b b' i0 T j ∨ AntiAt b b' i0 T j := by
  set v : E := (sH : ℂ) • (b i0 + I • b j) with hv
  have hv1 : ‖v‖ = 1 := norm_eq_one_of_inner_self (by
    rw [hv]; inner_simp b, b
    simp only [hj, hj.symm, ite_false]
    linear_combination 2 * csH_mul - (sH : ℂ) ^ 2 * Complex.I_sq)
  have hv0 : ⟪b i0, v⟫_ℂ = sH := by rw [hv]; inner_simp b, b; simp [hj.symm]
  have hvj : ⟪b j, v⟫_ℂ = sH * I := by rw [hv]; inner_simp b, b; simp [hj]
  have hvk : ∀ k, k ≠ i0 → k ≠ j → ⟪b k, v⟫_ℂ = 0 := fun k hk0 hkj => by
    rw [hv]; inner_simp b, b; simp [hk0, hkj]
  obtain ⟨d0, hd0⟩ : ∃ d, d = ⟪b' i0, T v⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨dj, hdj⟩ : ∃ d, d = ⟪b' j, T v⟫_ℂ := ⟨_, rfl⟩
  have hTv : T v = d0 • b' i0 + dj • b' j := eq_of_inner_basis b' fun k => by
    by_cases hk0 : k = i0
    · rw [hk0]; inner_simp b', b'; simp [hj.symm, hd0]
    by_cases hkj : k = j
    · rw [hkj]; inner_simp b', b'; simp [hj, hdj]
    rw [coeff_zero hP hv1 (hvk k hk0 hkj)]; inner_simp b', b'; simp [hk0, hkj]
  have hnd0 : ‖d0‖ = sH := by rw [hd0, hP v hv1 i0, hv0, norm_csH]
  have hndj : ‖dj‖ = sH := by rw [hdj, hP v hv1 j, hvj, norm_mul, norm_csH, Complex.norm_I, mul_one]
  have hsum : ‖d0 + dj‖ ^ 2 = 2 * ‖d0‖ ^ 2 := by
    rw [hd0, hdj, hU v hv1, hv0, hvj, ← hd0, hnd0, Complex.sq_norm]
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rcases alg_rot d0 dj (hndj.trans hnd0.symm) hsum with hrot | hrot
  · left
    intro x hx
    have e1 : ⟪T v, T x⟫_ℂ = conj d0 * (⟪b' i0, T x⟫_ℂ - I * ⟪b' j, T x⟫_ℂ) := by
      rw [hTv, hrot]; simp only [inner_add_left, inner_smul_left, map_mul, Complex.conj_I]
      ring
    have e2 : ⟪v, x⟫_ℂ = sH * (⟪b i0, x⟫_ℂ - I * ⟪b j, x⟫_ℂ) := by
      rw [hv]; simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_I]
      ring
    have key := hT v x hv1 hx
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj, hnd0, norm_csH] at key
    exact alg_lin _ _ _ _ (hP x hx i0) (hP x hx j) (hU x hx)
      (mul_left_cancel₀ sH_pos.ne' key)
  · right
    intro x hx
    have e1 : ⟪T v, T x⟫_ℂ = conj d0 * (⟪b' i0, T x⟫_ℂ + I * ⟪b' j, T x⟫_ℂ) := by
      rw [hTv, hrot]; simp only [inner_add_left, inner_smul_left, map_mul, map_neg, Complex.conj_I]
      ring
    have e2 : ⟪v, x⟫_ℂ = sH * (⟪b i0, x⟫_ℂ - I * ⟪b j, x⟫_ℂ) := by
      rw [hv]; simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_I]
      ring
    have key := hT v x hv1 hx
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj, hnd0, norm_csH] at key
    exact alg_anti _ _ _ _ (hP x hx i0) (hP x hx j) (hU x hx)
      (mul_left_cancel₀ sH_pos.ne' key)


/-- The two kinds of coefficient relation cannot occur at two different indices. -/
theorem not_lin_anti (hT : IsWigner T) (hP : CoeffNorm b b' T) {j j1 : ι} (hj : j ≠ i0)
    (hj1 : j1 ≠ i0) (hjj : j ≠ j1) (hL : LinAt b b' i0 T j) (hA : AntiAt b b' i0 T j1) :
    False := by
  set y : E := (tH : ℂ) • (b i0 + b j + b j1) with hy
  set w : E := (tH : ℂ) • (b i0 + I • b j + I • b j1) with hw
  have h3 : (tH : ℂ) * tH * 3 = 1 := by rw [ctH_mul]; norm_num
  have hy1 : ‖y‖ = 1 := norm_eq_one_of_inner_self (by
    rw [hy]; inner_simp b, b
    simp only [hj, hj.symm, hj1, hj1.symm, hjj, hjj.symm, ite_false]
    linear_combination h3)
  have hw1 : ‖w‖ = 1 := norm_eq_one_of_inner_self (by
    rw [hw]; inner_simp b, b
    simp only [hj, hj.symm, hj1, hj1.symm, hjj, hjj.symm, ite_false]
    linear_combination h3 - 2 * (tH : ℂ) ^ 2 * Complex.I_sq)
  have hy0 : ⟪b i0, y⟫_ℂ = tH := by rw [hy]; inner_simp b, b; simp [hj.symm, hj1.symm]
  have hyj : ⟪b j, y⟫_ℂ = tH := by rw [hy]; inner_simp b, b; simp [hj, hjj]
  have hyj1 : ⟪b j1, y⟫_ℂ = tH := by rw [hy]; inner_simp b, b; simp [hj1, hjj.symm]
  have hw0 : ⟪b i0, w⟫_ℂ = tH := by rw [hw]; inner_simp b, b; simp [hj.symm, hj1.symm]
  have hwj : ⟪b j, w⟫_ℂ = tH * I := by rw [hw]; inner_simp b, b; simp [hj, hjj]
  have hwj1 : ⟪b j1, w⟫_ℂ = tH * I := by rw [hw]; inner_simp b, b; simp [hj1, hjj.symm]
  have hyk : ∀ k, k ≠ i0 → k ≠ j → k ≠ j1 → ⟪b k, y⟫_ℂ = 0 := fun k h0 h1 h2 => by
    rw [hy]; inner_simp b, b; simp [h0, h1, h2]
  have hwk : ∀ k, k ≠ i0 → k ≠ j → k ≠ j1 → ⟪b k, w⟫_ℂ = 0 := fun k h0 h1 h2 => by
    rw [hw]; inner_simp b, b; simp [h0, h1, h2]
  -- coefficients of `T y`
  obtain ⟨c0, hc0⟩ : ∃ c, c = ⟪b' i0, T y⟫_ℂ := ⟨_, rfl⟩
  have hnc0 : ‖c0‖ = tH := by rw [hc0, hP y hy1 i0, hy0, norm_ctH]
  have hc0ne : c0 ≠ 0 := by intro h; rw [h, norm_zero] at hnc0; exact tH_pos.ne' hnc0.symm
  have hcc : conj c0 * c0 = (tH : ℂ) * tH := by
    rw [Complex.conj_mul', hnc0]; ring
  have hcj : ⟪b' j, T y⟫_ℂ = c0 := by
    apply cancel_conj hc0ne
    rw [hc0, hL y hy1, hy0, hyj, ← hc0, hcc, Complex.conj_ofReal]
  have hcj1 : ⟪b' j1, T y⟫_ℂ = c0 := by
    apply cancel_conj hc0ne
    rw [hc0, hA y hy1, hy0, hyj1, ← hc0, hcc, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]
  have hTy : T y = c0 • (b' i0 + b' j + b' j1) := eq_of_inner_basis b' fun k => by
    by_cases hk0 : k = i0
    · rw [hk0, ← hc0]; inner_simp b', b'; simp [hj.symm, hj1.symm]
    by_cases hkj : k = j
    · rw [hkj, hcj]; inner_simp b', b'; simp [hj, hjj]
    by_cases hkj1 : k = j1
    · rw [hkj1, hcj1]; inner_simp b', b'; simp [hj1, hjj.symm]
    rw [coeff_zero hP hy1 (hyk k hk0 hkj hkj1)]; inner_simp b', b'; simp [hk0, hkj, hkj1]
  -- coefficients of `T w`
  obtain ⟨e0, he0⟩ : ∃ c, c = ⟪b' i0, T w⟫_ℂ := ⟨_, rfl⟩
  have hne0 : ‖e0‖ = tH := by rw [he0, hP w hw1 i0, hw0, norm_ctH]
  have he0ne : e0 ≠ 0 := by intro h; rw [h, norm_zero] at hne0; exact tH_pos.ne' hne0.symm
  have hee : conj e0 * e0 = (tH : ℂ) * tH := by
    rw [Complex.conj_mul', hne0]; ring
  have hej : ⟪b' j, T w⟫_ℂ = I * e0 := by
    apply cancel_conj he0ne
    rw [he0, hL w hw1, hw0, hwj, ← he0, Complex.conj_ofReal]
    linear_combination (-I) * hee
  have hej1 : ⟪b' j1, T w⟫_ℂ = -(I * e0) := by
    apply cancel_conj he0ne
    rw [he0, hA w hw1, hw0, hwj1, ← he0, Complex.conj_ofReal]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination I * hee
  have hTw : T w = e0 • (b' i0 + I • b' j - I • b' j1) := eq_of_inner_basis b' fun k => by
    by_cases hk0 : k = i0
    · rw [hk0, ← he0]; inner_simp b', b'; simp [hj.symm, hj1.symm]
    by_cases hkj : k = j
    · rw [hkj, hej]; inner_simp b', b'; simp [hj, hjj]; ring
    by_cases hkj1 : k = j1
    · rw [hkj1, hej1]; inner_simp b', b'; simp [hj1, hjj.symm]; ring
    rw [coeff_zero hP hw1 (hwk k hk0 hkj hkj1)]; inner_simp b', b'; simp [hk0, hkj, hkj1]
  -- compare transition probabilities
  have key := hT y w hy1 hw1
  have e1 : ⟪T y, T w⟫_ℂ = conj c0 * e0 := by
    rw [hTy, hTw]; inner_simp b', b'
    simp only [hj, hj.symm, hj1, hj1.symm, hjj, hjj.symm, ite_false]
    ring
  have e2 : ⟪y, w⟫_ℂ = (tH : ℂ) * tH * (1 + 2 * I) := by
    rw [hy, hw]; inner_simp b, b
    simp only [hj, hj.symm, hj1, hj1.symm, hjj, hjj.symm, ite_false]
    ring
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj, hnc0, hne0, norm_mul, norm_ctH] at key
  have ht : tH * tH ≠ 0 := (mul_pos tH_pos tH_pos).ne'
  have h5 : ‖(1 + 2 * I : ℂ)‖ = 1 := by
    have := mul_left_cancel₀ ht (key.symm.trans (mul_one _).symm)
    exact this
  have h5' : normSq (1 + 2 * I : ℂ) = 1 := by rw [← Complex.sq_norm, h5]; norm_num
  simp [normSq_apply] at h5'


/-- With linear relations at every index, `T` is a phase times the unitary `b k ↦ b' k`. -/
theorem final_lin (hT : IsWigner T) (hP : CoeffNorm b b' T)
    (hL : ∀ j, j ≠ i0 → LinAt b b' i0 T j) :
    ∀ x : E, ‖x‖ = 1 → ∃ l : ℂ, ‖l‖ = 1 ∧ T x = l • b.equiv b' (Equiv.refl ι) x := by
  set U := b.equiv b' (Equiv.refl ι) with hUdef
  have hUb : ∀ k, U (b k) = b' k := fun k => by
    rw [hUdef, OrthonormalBasis.equiv_apply_basis]; rfl
  have hUc : ∀ k x, ⟪b' k, U x⟫_ℂ = ⟪b k, x⟫_ℂ := fun k x => by
    rw [← hUb, LinearIsometryEquiv.inner_map_map]
  have case1 : ∀ x : E, ‖x‖ = 1 → ⟪b i0, x⟫_ℂ ≠ 0 → ∃ l : ℂ, ‖l‖ = 1 ∧ T x = l • U x := by
    intro x hx hx0
    have hc0 : ⟪b' i0, T x⟫_ℂ ≠ 0 := by
      intro h; apply hx0; rw [← norm_eq_zero, ← hP x hx i0, h, norm_zero]
    have hmod : conj ⟪b' i0, T x⟫_ℂ * ⟪b' i0, T x⟫_ℂ = conj ⟪b i0, x⟫_ℂ * ⟪b i0, x⟫_ℂ := by
      rw [Complex.conj_mul', Complex.conj_mul', hP x hx i0]
    refine ⟨⟪b' i0, T x⟫_ℂ / ⟪b i0, x⟫_ℂ, ?_, ?_⟩
    · rw [norm_div, hP x hx i0, div_self (norm_ne_zero_iff.2 hx0)]
    · apply eq_of_inner_basis b'; intro k
      rw [inner_smul_right, hUc]
      by_cases hk : k = i0
      · rw [hk]; field_simp
      · apply cancel_conj hc0
        rw [hL k hk x hx]
        field_simp
        linear_combination (-⟪b k, x⟫_ℂ) * hmod
  intro x hx
  by_cases hx0 : ⟪b i0, x⟫_ℂ = 0
  · set y : E := (sH : ℂ) • (b i0 + x) with hy
    have hxb : ⟪x, b i0⟫_ℂ = 0 := by rw [← inner_conj_symm, hx0, map_zero]
    have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
    have hbb : ⟪b i0, b i0⟫_ℂ = 1 := by rw [b.inner_eq_ite]; simp
    have hy1 : ‖y‖ = 1 := norm_eq_one_of_inner_self (by
      rw [hy]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hx0, hxb, hxx, hbb]
      linear_combination 2 * csH_mul)
    have hy0 : ⟪b i0, y⟫_ℂ ≠ 0 := by
      rw [hy, inner_smul_right, inner_add_right, hbb, hx0, add_zero, mul_one]; exact csH_ne
    obtain ⟨l, hl1, hTy⟩ := case1 y hy1 hy0
    have key := hT y x hy1 hx
    have e1 : ⟪T y, T x⟫_ℂ = conj l * sH * ⟪U x, T x⟫_ℂ := by
      rw [hTy, hy, map_smul, map_add, hUb, inner_smul_left, inner_smul_left, inner_add_left,
        coeff_zero hP hx hx0, Complex.conj_ofReal]
      ring
    have e2 : ⟪y, x⟫_ℂ = sH := by
      rw [hy, inner_smul_left, inner_add_left, hx0, hxx, Complex.conj_ofReal]; ring
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj, hl1, norm_csH, one_mul] at key
    have hUx : ‖U x‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx]
    have hTx : ‖T x‖ = 1 := hT.norm_map hx
    have hin : ‖⟪U x, T x⟫_ℂ‖ = ‖U x‖ * ‖T x‖ := by
      rw [hUx, hTx, one_mul]
      exact mul_left_cancel₀ sH_pos.ne' (key.trans (mul_one _).symm)
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (by rw [← norm_ne_zero_iff, hUx]; norm_num)
      (by rw [← norm_ne_zero_iff, hTx]; norm_num)).1 hin
    refine ⟨r, ?_, hr⟩
    have := congrArg norm hr
    rwa [norm_smul, hUx, hTx, mul_one, eq_comm] at this
  · exact case1 x hx hx0


/-- Rephase the images of `b` so that the images of `(b i0 + b j)/√2` are again of this form. -/
theorem exists_basis [FiniteDimensional ℂ E] (hT : IsWigner T) :
    ∃ b' : OrthonormalBasis ι ℂ E, CoeffNorm b b' T ∧ ∀ j, j ≠ i0 → ∀ x : E, ‖x‖ = 1 →
      ‖⟪b' i0, T x⟫_ℂ + ⟪b' j, T x⟫_ℂ‖ = ‖⟪b i0, x⟫_ℂ + ⟪b j, x⟫_ℂ‖ := by
  have hb1 : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
  set f : ι → E := fun k => T (b k) with hf
  have hfo : ∀ k l, ⟪f k, f l⟫_ℂ = if k = l then 1 else 0 := fun k l => by
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte]
      rw [hf, inner_self_eq_norm_sq_to_K, hT.norm_map (hb1 l)]; simp
    · simp only [hkl, ite_false]
      have := hT (b k) (b l) (hb1 k) (hb1 l)
      simp only [b.inner_eq_ite, hkl, ite_false, norm_zero] at this
      exact norm_eq_zero.1 this
  set u : ι → E := fun j => (sH : ℂ) • (b i0 + b j) with hu
  have hu1 : ∀ j, j ≠ i0 → ‖u j‖ = 1 := fun j hj => norm_eq_one_of_inner_self (by
    rw [hu]; inner_simp b, b
    simp only [hj, hj.symm, ite_false]
    linear_combination 2 * csH_mul)
  set α : ι → ℂ := fun j => ⟪f i0, T (u j)⟫_ℂ with hα
  set β : ι → ℂ := fun j => ⟪f j, T (u j)⟫_ℂ with hβ
  have hnα : ∀ j, j ≠ i0 → ‖α j‖ = sH := fun j hj => by
    rw [hα, hf]; dsimp only
    rw [hT _ _ (hb1 i0) (hu1 j hj), hu]; dsimp only
    inner_simp b, b; simp [hj.symm, sH_pos.le]
  have hnβ : ∀ j, j ≠ i0 → ‖β j‖ = sH := fun j hj => by
    rw [hβ, hf]; dsimp only
    rw [hT _ _ (hb1 j) (hu1 j hj), hu]; dsimp only
    inner_simp b, b; simp [hj, sH_pos.le]
  set φ : ι → ℂ := fun k => if k = i0 then 1 else 2 * β k * conj (α k) with hφ
  have hφ1 : ∀ k, conj (φ k) * φ k = 1 := fun k => by
    by_cases hk : k = i0
    · simp [hφ, hk]
    · have hn : ‖φ k‖ = 1 := by
        simp only [hφ, hk, ite_false, norm_mul, Complex.norm_conj, hnα k hk, hnβ k hk]
        rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
        linear_combination 2 * sH_mul
      rw [Complex.conj_mul', hn]; simp
  have hφn : ∀ k, ‖φ k‖ = 1 := fun k => by
    have h := hφ1 k
    rw [Complex.conj_mul'] at h
    have h' : ‖φ k‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (φ k)]
  set v : ι → E := fun k => φ k • f k with hv
  have hvo : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro k l
    simp only [hv, inner_smul_left, inner_smul_right, hfo]
    split_ifs with hkl
    · rw [hkl, mul_one, mul_comm]; exact hφ1 l
    · ring
  have hcard : Fintype.card ι = Module.finrank ℂ E := (Module.finrank_eq_card_basis b.toBasis).symm
  have : Nonempty ι := ⟨i0⟩
  let b' : OrthonormalBasis ι ℂ E :=
    OrthonormalBasis.mk hvo (hvo.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have hb' : ∀ k, b' k = φ k • T (b k) := fun k => by
    simp only [b', OrthonormalBasis.coe_mk, hv, hf]
  have hP : CoeffNorm b b' T := fun x hx k => by
    rw [hb', inner_smul_left, norm_mul, Complex.norm_conj, hφn, one_mul, hT _ _ (hb1 k) hx]
  refine ⟨b', hP, fun j hj x hx => ?_⟩
  -- the image of `u j`
  have huk : ∀ k, k ≠ i0 → k ≠ j → ⟪b k, u j⟫_ℂ = 0 := fun k h0 h1 => by
    rw [hu]; dsimp only; inner_simp b, b; simp [h0, h1]
  have hTu : T (u j) = α j • (b' i0 + b' j) := eq_of_inner_basis b' fun k => by
    by_cases hk0 : k = i0
    · rw [hk0]; inner_simp b', b'; simp only [hj.symm, ite_false, add_zero]
      rw [hb', inner_smul_left]; simp [hφ, hα, hf]
    by_cases hkj : k = j
    · rw [hkj]; inner_simp b', b'; simp only [hj, ite_false, zero_add]
      rw [hb', inner_smul_left]
      simp only [hφ, hj, ite_false, map_mul, Complex.conj_conj, map_ofNat]
      have hβ2 : conj (β j) * β j = 1 / 2 := by
        rw [Complex.conj_mul', hnβ j hj, sq, csH_mul]
      have : ⟪T (b j), T (u j)⟫_ℂ = β j := rfl
      rw [this]
      linear_combination (2 * α j) * hβ2
    rw [coeff_zero hP (hu1 j hj) (huk k hk0 hkj)]; inner_simp b', b'; simp [hk0, hkj]
  have key := hT (u j) x (hu1 j hj) hx
  rw [hTu, inner_smul_left, inner_add_left, hu] at key
  dsimp only at key
  rw [inner_smul_left, inner_add_left, norm_mul, norm_mul, Complex.norm_conj, hnα j hj,
    Complex.conj_ofReal, norm_csH] at key
  exact mul_left_cancel₀ sH_pos.ne' key


/-- A conjugate-linear isometry conjugates inner products. -/
theorem inner_map_map_antiunitary (U : E ≃ₗᵢ⋆[ℂ] E) (x y : E) :
    ⟪U x, U y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hre : ∀ a c : E, (⟪U a, U c⟫_ℂ).re = (⟪a, c⟫_ℂ).re := fun a c => by
    change RCLike.re ⟪U a, U c⟫_ℂ = RCLike.re ⟪a, c⟫_ℂ
    rw [re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      U.norm_map, U.norm_map, U.norm_map]
  have him := hre x ((-I) • y)
  rw [LinearIsometryEquiv.map_smulₛₗ, inner_smul_right, inner_smul_right] at him
  simp only [map_neg, Complex.conj_I, neg_neg, mul_re, I_re, I_im, neg_re, zero_mul,
    one_mul, zero_sub, neg_mul] at him
  have hr := hre x y
  apply Complex.ext
  · rw [hr, Complex.conj_re]
  · rw [Complex.conj_im]; linarith

theorem exp_arg_of_norm_one {l : ℂ} (hl : ‖l‖ = 1) : Complex.exp (l.arg * I) = l := by
  have := Complex.norm_mul_exp_arg_mul_I l
  rw [hl, Complex.ofReal_one, one_mul] at this
  exact this

end WignerAux

open WignerAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Wigner's theorem** (finite dimension): a map that preserves every transition probability
`|⟨x, y⟩|` between unit vectors is, up to a phase on each unit vector, a unitary or an
antiunitary operator. -/
theorem wigner_theorem [FiniteDimensional ℂ E] (T : E → E)
    (hT : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
    (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) := by
  have hW : IsWigner T := hT
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ E) with h0 | hpos
  · left
    refine ⟨LinearIsometryEquiv.refl ℂ E, fun x hx => ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.1 h0
    rw [Subsingleton.elim x 0, norm_zero] at hx
    exact absurd hx zero_ne_one
  set b := stdOrthonormalBasis ℂ E
  set i0 : Fin (Module.finrank ℂ E) := ⟨0, hpos⟩
  obtain ⟨b', hP, hU⟩ := exists_basis b i0 T hW
  by_cases hall : ∀ j, j ≠ i0 → LinAt b b' i0 T j
  · left
    refine ⟨b.equiv b' (Equiv.refl _), fun x hx => ?_⟩
    obtain ⟨l, hl, h⟩ := final_lin b b' i0 T hW hP hall x hx
    exact ⟨l.arg, by rw [exp_arg_of_norm_one hl]; exact h⟩
  · right
    push Not at hall
    obtain ⟨j1, hj1, hn⟩ := hall
    have hA1 : AntiAt b b' i0 T j1 := (lin_or_anti b b' i0 T hW hP hj1 (hU j1 hj1)).resolve_left hn
    have hA : ∀ j, j ≠ i0 → AntiAt b b' i0 T j := fun j hj => by
      by_cases hjj : j = j1
      · rw [hjj]; exact hA1
      rcases lin_or_anti b b' i0 T hW hP hj (hU j hj) with hL | hA
      · exact (not_lin_anti b b' i0 T hW hP hj hj1 hjj hL hA1).elim
      · exact hA
    set K := conjOf b'
    set T2 : E → E := fun x => K (T x) with hT2def
    have hT2 : IsWigner T2 := fun x y hx hy => by
      simp only [hT2def, K, inner_conjOf_conjOf, Complex.norm_conj]; exact hT x y hx hy
    have hP2 : CoeffNorm b b' T2 := fun x hx k => by
      simp only [hT2def, K, inner_conjOf, Complex.norm_conj]; exact hP x hx k
    have hL2 : ∀ j, j ≠ i0 → LinAt b b' i0 T2 j := fun j hj x hx => by
      simp only [hT2def, K, inner_conjOf]
      rw [← map_mul, hA j hj x hx, Complex.conj_conj]
    refine ⟨(b.equiv b' (Equiv.refl _)).trans K, fun x hx => ?_⟩
    obtain ⟨l, hl, h⟩ := final_lin b b' i0 T2 hT2 hP2 hL2 x hx
    refine ⟨(conj l).arg, ?_⟩
    rw [exp_arg_of_norm_one (by rw [Complex.norm_conj, hl]), LinearIsometryEquiv.trans_apply]
    have hx' : T x = K (T2 x) := by simp only [hT2def, K, conjOf_conjOf]
    rw [hx', h, LinearIsometryEquiv.map_smulₛₗ]

/-- Converse, unitary case: a unitary up to phases preserves transition probabilities. -/
theorem transitionProbability_of_unitary (T : E → E) (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  intro x y hx hy
  obtain ⟨θ, hθ⟩ := hU x hx
  obtain ⟨φ, hφ⟩ := hU y hy
  rw [hθ, hφ, inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
    LinearIsometryEquiv.inner_map_map]

/-- Converse, antiunitary case: an antiunitary up to phases preserves transition
probabilities. -/
theorem transitionProbability_of_antiunitary (T : E → E) (U : E ≃ₗᵢ⋆[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  intro x y hx hy
  obtain ⟨θ, hθ⟩ := hU x hx
  obtain ⟨φ, hφ⟩ := hU y hy
  rw [hθ, hφ, inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
    inner_map_map_antiunitary, Complex.norm_conj]

/-- Wigner's theorem as an equivalence (finite dimension). -/
theorem wigner_iff [FiniteDimensional ℂ E] (T : E → E) :
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ↔
    ((∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
     (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x)) := by
  refine ⟨wigner_theorem T, ?_⟩
  rintro (⟨U, hU⟩ | ⟨U, hU⟩)
  · exact transitionProbability_of_unitary T U hU
  · exact transitionProbability_of_antiunitary T U hU

end Coelestis.AdvancedQuantum
