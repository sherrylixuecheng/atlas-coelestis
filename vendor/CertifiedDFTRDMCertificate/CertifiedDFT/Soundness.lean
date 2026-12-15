import Mathlib

/-!
# Soundness of the lower-bound checker

This is the linear-algebra core of `certified/checker.py`.

The 2-RDM `D` of an `N`-electron state is positive semidefinite and has trace `c = N(N-1)/2`, and
it makes the `Q` and `G` matrices `Q₀ + Qlin D` and `Glin D` positive semidefinite. A certificate
consists of matrices `Y_Q`, `Y_G` (so `Z = Y Yᴴ` is PSD by construction) and a factorization
`S - μ • 1 = L * diagonal d * Lᴴ` with `d ≥ 0`, which is what exact fraction-free elimination
produces. Here `S` is defined by the adjoint identity `hadj`. The theorem `lower_bound_sound`
then gives `⟨K, D⟩ ≥ μ c - ⟨Y_Q Y_Qᴴ, Q₀⟩`.
-/

open Matrix

namespace CertifiedDFT

/-- `tr (Y Yᴴ X) ≥ 0` whenever `X` is positive semidefinite. -/
theorem trace_gram_mul_nonneg {n k : Type*} [Fintype n] [Fintype k] {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (Y : Matrix n k ℝ) : 0 ≤ (Y * Yᴴ * X).trace := by
  have h := (hX.conjTranspose_mul_mul_same Y).trace_nonneg
  rwa [Matrix.trace_mul_cycle] at h

/-- An `L D Lᴴ` factorization with `d ≥ 0` is a Gram factorization. -/
theorem LDL_eq_gram {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) {d : n → ℝ}
    (hd : 0 ≤ d) :
    L * diagonal d * Lᴴ =
      (L * diagonal (fun i => Real.sqrt (d i))) * (L * diagonal (fun i => Real.sqrt (d i)))ᴴ := by
  set s : n → ℝ := fun i => Real.sqrt (d i)
  have hs : diagonal s * (diagonal s)ᴴ = diagonal d := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [s, Real.mul_self_sqrt (hd i)]
  calc L * diagonal d * Lᴴ = L * (diagonal s * (diagonal s)ᴴ) * Lᴴ := by rw [hs]
    _ = (L * diagonal s) * (L * diagonal s)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- `tr (L D Lᴴ X) ≥ 0` whenever `X` is positive semidefinite and `d ≥ 0`. -/
theorem trace_LDL_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (L : Matrix n n ℝ) {d : n → ℝ} (hd : 0 ≤ d) :
    0 ≤ (L * diagonal d * Lᴴ * X).trace := by
  rw [LDL_eq_gram L hd]
  exact trace_gram_mul_nonneg hX _

variable {p q g k₁ k₂ : Type*} [Fintype p] [Fintype q] [Fintype g] [Fintype k₁] [Fintype k₂]
  [DecidableEq p]

/-- **Soundness of the certified lower bound.** For every 2-RDM `D` that satisfies the
positivity conditions, the energy `tr (Kᴴ D)` is at least `μ c - tr (Y_Q Y_Qᴴ Q₀)`. -/
theorem lower_bound_sound
    (K S : Matrix p p ℝ) (Q₀ : Matrix q q ℝ)
    (Qlin : Matrix p p ℝ →ₗ[ℝ] Matrix q q ℝ) (Glin : Matrix p p ℝ →ₗ[ℝ] Matrix g g ℝ)
    (YQ : Matrix q k₁ ℝ) (YG : Matrix g k₂ ℝ) (L : Matrix p p ℝ) (d : p → ℝ) (μ c : ℝ)
    (hd : 0 ≤ d) (hS : S - μ • (1 : Matrix p p ℝ) = L * diagonal d * Lᴴ)
    (hadj : ∀ D, (Kᴴ * D).trace =
      (S * D).trace + (YQ * YQᴴ * Qlin D).trace + (YG * YGᴴ * Glin D).trace)
    (D : Matrix p p ℝ) (hD : D.PosSemidef) (hQ : (Q₀ + Qlin D).PosSemidef)
    (hG : (Glin D).PosSemidef) (htr : D.trace = c) :
    μ * c - (YQ * YQᴴ * Q₀).trace ≤ (Kᴴ * D).trace := by
  -- the `S` term: tr(S D) = tr((S - μ) D) + μ tr D ≥ μ c
  have hSD : (S * D).trace = (L * diagonal d * Lᴴ * D).trace + μ * c := by
    rw [← hS, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, htr, smul_eq_mul]
    ring
  have h1 := trace_LDL_mul_nonneg hD L hd
  -- the `Q` term: tr(Z_Q Qlin D) = tr(Z_Q (Q₀ + Qlin D)) - tr(Z_Q Q₀)
  have hQD : (YQ * YQᴴ * Qlin D).trace =
      (YQ * YQᴴ * (Q₀ + Qlin D)).trace - (YQ * YQᴴ * Q₀).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]
    ring
  have h2 := trace_gram_mul_nonneg hQ YQ
  have h3 := trace_gram_mul_nonneg hG YG
  rw [hadj D, hSD, hQD]
  linarith

/-- `tr (diagonal w * D) = ∑ₐ wₐ Dₐₐ`. -/
theorem trace_diagonal_mul' {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) (D : Matrix n n ℝ) :
    (diagonal w * D).trace = ∑ a, w a * D a a := by
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- **Soundness of the general (spin-blocked) certificate.** The checker handles any finite
family of positivity conditions `C₀ i + Alin i D ⪰ 0`, each with a Gram certificate
`Y i (Y i)ᴴ`, and a block-dependent shift `w`: `S - diagonal w = L * diagonal d * Lᴴ`.
With `w` constant (= `μ_b`) on each spin block of `D` and the exact block traces, the bound
`∑ₐ wₐ Dₐₐ` equals `∑_b μ_b tr_b`, which is what `checker.lower_bound_blocked` evaluates. -/
theorem lower_bound_sound_general {ι : Type*} [Fintype ι] {q k : ι → Type*}
    [∀ i, Fintype (q i)] [∀ i, Fintype (k i)]
    (K S : Matrix p p ℝ) (C₀ : ∀ i, Matrix (q i) (q i) ℝ)
    (Alin : ∀ i, Matrix p p ℝ →ₗ[ℝ] Matrix (q i) (q i) ℝ) (Y : ∀ i, Matrix (q i) (k i) ℝ)
    (L : Matrix p p ℝ) (d w : p → ℝ) (hd : 0 ≤ d)
    (hS : S - diagonal w = L * diagonal d * Lᴴ) (D : Matrix p p ℝ)
    (hadj : (Kᴴ * D).trace = (S * D).trace + ∑ i, (Y i * (Y i)ᴴ * Alin i D).trace)
    (hD : D.PosSemidef) (hM : ∀ i, (C₀ i + Alin i D).PosSemidef) :
    (∑ a, w a * D a a) - ∑ i, (Y i * (Y i)ᴴ * C₀ i).trace ≤ (Kᴴ * D).trace := by
  have hSD : (S * D).trace = (L * diagonal d * Lᴴ * D).trace + ∑ a, w a * D a a := by
    rw [← hS, Matrix.sub_mul, Matrix.trace_sub, trace_diagonal_mul']
    ring
  have h1 := trace_LDL_mul_nonneg hD L hd
  have hterm : ∀ i, (Y i * (Y i)ᴴ * Alin i D).trace =
      (Y i * (Y i)ᴴ * (C₀ i + Alin i D)).trace - (Y i * (Y i)ᴴ * C₀ i).trace := by
    intro i
    rw [Matrix.mul_add, Matrix.trace_add]
    ring
  have h2 : ∀ i, 0 ≤ (Y i * (Y i)ᴴ * (C₀ i + Alin i D)).trace :=
    fun i => trace_gram_mul_nonneg (hM i) (Y i)
  have hsum : ∑ i, (Y i * (Y i)ᴴ * Alin i D).trace ≥ -∑ i, (Y i * (Y i)ᴴ * C₀ i).trace := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i]
  rw [hadj, hSD]
  linarith

/-- **Soundness with equality constraints.** Linear constraints that the target state satisfies
(for example `⟨S²⟩ = 0` for a singlet) enter the adjoint identity with free multipliers. Their total
contribution is the exact constant `c_eq = ∑ₑ yₑ (targetₑ − constₑ)`, which adds to the bound. -/
theorem lower_bound_sound_eq {ι : Type*} [Fintype ι] {q k : ι → Type*}
    [∀ i, Fintype (q i)] [∀ i, Fintype (k i)]
    (K S : Matrix p p ℝ) (C₀ : ∀ i, Matrix (q i) (q i) ℝ)
    (Alin : ∀ i, Matrix p p ℝ →ₗ[ℝ] Matrix (q i) (q i) ℝ) (Y : ∀ i, Matrix (q i) (k i) ℝ)
    (L : Matrix p p ℝ) (d w : p → ℝ) (c_eq : ℝ) (hd : 0 ≤ d)
    (hS : S - diagonal w = L * diagonal d * Lᴴ) (D : Matrix p p ℝ)
    (hadj : (Kᴴ * D).trace = (S * D).trace + ∑ i, (Y i * (Y i)ᴴ * Alin i D).trace + c_eq)
    (hD : D.PosSemidef) (hM : ∀ i, (C₀ i + Alin i D).PosSemidef) :
    (∑ a, w a * D a a) + c_eq - ∑ i, (Y i * (Y i)ᴴ * C₀ i).trace ≤ (Kᴴ * D).trace := by
  -- same argument as `lower_bound_sound_general`, carrying the constant `c_eq`
  have hSD : (S * D).trace = (L * diagonal d * Lᴴ * D).trace + ∑ a, w a * D a a := by
    rw [← hS, Matrix.sub_mul, Matrix.trace_sub, trace_diagonal_mul']
    ring
  have h1 := trace_LDL_mul_nonneg hD L hd
  have hterm : ∀ i, (Y i * (Y i)ᴴ * Alin i D).trace =
      (Y i * (Y i)ᴴ * (C₀ i + Alin i D)).trace - (Y i * (Y i)ᴴ * C₀ i).trace := by
    intro i
    rw [Matrix.mul_add, Matrix.trace_add]
    ring
  have h2 : ∀ i, 0 ≤ (Y i * (Y i)ᴴ * (C₀ i + Alin i D)).trace :=
    fun i => trace_gram_mul_nonneg (hM i) (Y i)
  have hsum : ∑ i, (Y i * (Y i)ᴴ * Alin i D).trace ≥ -∑ i, (Y i * (Y i)ᴴ * C₀ i).trace := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i]
  rw [hadj, hSD]
  linarith

/-- **Soundness with inequality terms** (window positivity). Besides Gram conditions and equality
constraints, the adjoint identity may contain a term `wD` (the translation-averaged window operator)
known to satisfy `wD + c_w ≥ 0` in the target state, because the window operator is positive. Its
constant `c_w` is subtracted from the bound. -/
theorem lower_bound_sound_ineq {ι : Type*} [Fintype ι] {q k : ι → Type*}
    [∀ i, Fintype (q i)] [∀ i, Fintype (k i)]
    (K S : Matrix p p ℝ) (C₀ : ∀ i, Matrix (q i) (q i) ℝ)
    (Alin : ∀ i, Matrix p p ℝ →ₗ[ℝ] Matrix (q i) (q i) ℝ) (Y : ∀ i, Matrix (q i) (k i) ℝ)
    (L : Matrix p p ℝ) (d w : p → ℝ) (c_eq c_w wD : ℝ) (hd : 0 ≤ d)
    (hS : S - diagonal w = L * diagonal d * Lᴴ) (D : Matrix p p ℝ)
    (hadj : (Kᴴ * D).trace = (S * D).trace + ∑ i, (Y i * (Y i)ᴴ * Alin i D).trace + c_eq + wD)
    (hwin : 0 ≤ wD + c_w)
    (hD : D.PosSemidef) (hM : ∀ i, (C₀ i + Alin i D).PosSemidef) :
    (∑ a, w a * D a a) + c_eq - c_w - ∑ i, (Y i * (Y i)ᴴ * C₀ i).trace ≤ (Kᴴ * D).trace := by
  have h := lower_bound_sound_eq K S C₀ Alin Y L d w (c_eq + wD) hd hS D
    (by rw [hadj]; ring) hD hM
  linarith

end CertifiedDFT
