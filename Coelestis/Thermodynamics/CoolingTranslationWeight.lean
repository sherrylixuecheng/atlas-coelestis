import Coelestis.Thermodynamics.CoolingAncillaWeightRegister

/-!
# TH-35 · Translation-invariant weight: mixture of work-capped unitaries and the floor

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation `[U, H_S + H_B + H_W] = 0`
(arXiv v4 eq. (4)), the worst-case work cap (arXiv v4 eq. (5)) and the translation invariance of
the weight `[U, Π] = 0`, with `e^{ixΠ}|y⟩_W = |y + x⟩_W` (arXiv v4 eq. (6)); the weight state is
arbitrary and may be coherent (assumption (iv)); Supplementary Result 1 states that the reduced
map on system and bath is then a mixture of unitaries.

Round 9 (`CoolingAncillaWeightRegister`) needed a full-rank weight state, and its
`mo_pure_weight_reset` showed that a pure weight defeats every floor without translation
invariance. This module models translation invariance and allows every weight state.

**Model (finite cyclic weight).** The weight's position register is a finite abelian group `A`
(for example `ZMod n`, a cyclic ladder of `n` positions). Its translations are the permutation
unitaries `Δ_a : |y, b⟩ ↦ |y, b + a⟩` (`moWeightShift`). The finite form of arXiv v4 eq. (6) is
`U Δ_a = Δ_a U` for every `a ∈ A` (`hTI`). The work cap is stated as in round 8 on the
system–bath energies of the matrix elements of `U` (`hWork`): on the paper's real-line weight,
eqs. (4) and (5) give exactly this. Exact conservation with a real weight Hamiltonian is not
imposed on the cyclic weight: `mo_cyclic_weight_conservation` proves that on a finite cyclic
weight, translation invariance and `[U, H_SB + H_W] = 0` together force every transition to
conserve the system–bath energy, so no work could be drawn at all. The cyclic model therefore
keeps eq. (6) exactly and eqs. (4)–(5) in their system–bath form. The infinite ladder `ℤ` or `ℝ`
is not covered.

**Results.**
* `mo_translation_intertwine`: with the Fourier matrix `Φ_{bψ} = ψ(b)` over the characters
  `ψ` of `A`, `U (1 ⊗ Φ) = (1 ⊗ Φ) · blockDiag(u_ψ)`, `u_ψ = Σ_d U_{(·,d),(·,0)} ψ(-d)`.
* `mo_translation_mixture`: for every weight state `ρ_W ⪰ 0` (pure allowed) and every `M`,
  `Tr_W(U (M ⊗ ρ_W) U†) = Σ_ψ p_ψ u_ψ M u_ψ†`, `p_ψ = ⟨ψ|ρ_W|ψ⟩ / |A|`. The `u_ψ` do not depend
  on `ρ_W`; `p_ψ ≥ 0`, `Σ p_ψ = Tr ρ_W` (`mo_weight_prob_nonneg`, `mo_weight_prob_sum`); each
  `u_ψ` is unitary (`mo_weight_block_unitary`) and obeys the work cap of `U`
  (`mo_weight_block_support`).
* `mo_translation_reduction`: the mixture `P = Σ_ψ p_ψ |u_ψ|²` is doubly stochastic, work-capped,
  and `moFinalExcited(λ_min, P)` is below the final excited population.
* `mo_translation_excited_population_floor`, `mo_translation_final_temperature_lower_bound`,
  `mo_translation_radiation_eventual_time_bound`: the round-8 floor, temperature bound and
  arXiv v4 eq. (14) time law for translation-invariant weights in arbitrary states.

Proof sketch. Translation invariance gives `U_{(y,a),(y',a')} = U_{(y,a-a'),(y',0)}`, so `U` is
block diagonal in the character basis of the weight. Expanding `ρ_W` in that basis
(`Φ Φ† = |A| 1`) and tracing out the weight (`Φ† Φ = |A| 1`) kills the off-diagonal blocks. The
floor is linear in the final state and in the transition matrix. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section TranslationWeight

theorem mo_mul_perm_apply {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (i j : α) : (M * moPermUnitary e) i j = M i (e j) := by
  simp [moPermUnitary, Matrix.mul_apply]

theorem mo_perm_mul_apply {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (i j : α) : (moPermUnitary e * M) i j = M (e.symm i) j := by
  have hc : ∀ x, (i = e x) ↔ (e.symm i = x) := fun x => (Equiv.symm_apply_eq e).symm
  simp only [moPermUnitary, Matrix.mul_apply, Matrix.of_apply, hc, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Translation `Δ_a : |y, b⟩ ↦ |y, b + a⟩` of the weight register. -/
def moWeightShift (Y : Type*) [DecidableEq Y] (a : A) : Matrix (Y × A) (Y × A) ℂ :=
  moPermUnitary (Equiv.prodCongr (Equiv.refl Y) (Equiv.addRight a))

/-- Fourier matrix `Φ_{bψ} = ψ(b)` over the characters of `A`. -/
noncomputable def moFourier (A : Type*) [AddCommGroup A] : Matrix A (AddChar A ℂ) ℂ :=
  Matrix.of fun b ψ => ψ b

/-- Block of `U` at the character `ψ`: `u_ψ(y, y') = Σ_d U_{(y,d),(y',0)} ψ(-d)`. -/
noncomputable def moWeightBlock (U : Matrix (Y × A) (Y × A) ℂ) (ψ : AddChar A ℂ) :
    Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ d, U (y, d) (y', 0) * ψ (-d)

/-- Weight of the character `ψ` in the weight state: `p_ψ = ⟨ψ|ρ_W|ψ⟩ / |A|`. -/
noncomputable def moWeightProb (ρW : Matrix A A ℂ) (ψ : AddChar A ℂ) : ℝ :=
  (((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re / Fintype.card A

/-- Partial trace over the second factor. -/
def moPartialTrace {Y K : Type*} [Fintype K] (X : Matrix (Y × K) (Y × K) ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ k, X (y, k) (y', k)

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
theorem mo_char_star [Finite A] (ψ : AddChar A ℂ) (b : A) : star (ψ b) = ψ (-b) := by
  rw [AddChar.map_neg_eq_conj, starRingEnd_apply]

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_char_orth (ψ χ : AddChar A ℂ) :
    ∑ b, star (ψ b) * χ b = if ψ = χ then (Fintype.card A : ℂ) else 0 := by
  have h : ∀ b, star (ψ b) * χ b = (χ - ψ) b := fun b => by
    rw [mo_char_star, AddChar.sub_apply, mul_comm]
  simp only [h]
  rw [AddChar.sum_eq_ite]
  by_cases hψ : ψ = χ
  · simp [hψ]
  · have : χ - ψ ≠ 0 := sub_ne_zero.2 (Ne.symm hψ)
    simp [hψ, this]

omit [Fintype Y] [DecidableEq Y] in
theorem mo_char_orth' (a b : A) :
    ∑ ψ : AddChar A ℂ, ψ a * star (ψ b) = if a = b then (Fintype.card A : ℂ) else 0 := by
  have h : ∀ ψ : AddChar A ℂ, ψ a * star (ψ b) = ψ (a - b) := fun ψ => by
    rw [mo_char_star, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp only [h]
  rw [AddChar.sum_apply_eq_ite]
  simp only [sub_eq_zero]

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_fourier_conj_mul :
    (moFourier A)ᴴ * moFourier A = (Fintype.card A : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext ψ χ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, moFourier, Matrix.of_apply,
    mo_char_orth, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype Y] [DecidableEq Y] in
theorem mo_fourier_mul_conj :
    moFourier A * (moFourier A)ᴴ = (Fintype.card A : ℂ) • (1 : Matrix A A ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, moFourier, Matrix.of_apply,
    mo_char_orth', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Translation invariance in matrix elements: `U_{(y,a),(y',a')} = U_{(y,a-a'),(y',0)}`. -/
theorem mo_translation_apply {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U) (y y' : Y) (a a' : A) :
    U (y, a) (y', a') = U (y, a - a') (y', 0) := by
  have h := congrFun (congrFun (hTI a') (y, a)) (y', 0)
  rw [moWeightShift, mo_mul_perm_apply, mo_perm_mul_apply] at h
  simpa [sub_eq_add_neg] using h

omit [DecidableEq A] in
theorem mo_kron_fourier_mul_apply {N : Type*} (X : Matrix (Y × AddChar A ℂ) N ℂ) (y : Y) (a : A)
    (n : N) : (((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * X) (y, a) n = ∑ ψ, ψ a * X (y, ψ) n := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y
    (fun z _ hz => by simp [Matrix.one_apply_ne (Ne.symm hz)]) (by simp)]
  simp [moFourier]

omit [DecidableEq A] in
theorem mo_mul_kron_fourier_conj_apply {N : Type*} (W : Matrix N (Y × AddChar A ℂ) ℂ) (n : N)
    (y : Y) (a : A) :
    (W * ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A)ᴴ) n (y, a) = ∑ ψ, W n (y, ψ) * star (ψ a) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y
    (fun z _ hz => by simp [Matrix.one_apply_ne (Ne.symm hz)]) (by simp)]
  simp [moFourier]

/-- `U` is block diagonal in the character basis of a translation-invariant weight. -/
theorem mo_translation_intertwine {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U) :
    U * ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * Matrix.blockDiagonal (moWeightBlock U) := by
  ext ⟨y, a⟩ ⟨y', ψ⟩
  rw [mo_kron_fourier_mul_apply]
  have hL : (U * ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A)) (y, a) (y', ψ) =
      ∑ b, U (y, a) (y', b) * ψ b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y'
      (fun z _ hz => by simp [Matrix.one_apply_ne hz]) (by simp)]
    simp [moFourier]
  rw [hL, Finset.sum_eq_single ψ (fun χ _ hχ => by simp [Matrix.blockDiagonal_apply', hχ])
    (by simp), Matrix.blockDiagonal_apply_eq, moWeightBlock, Matrix.of_apply,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
  have hab : a + (b - a) = b := by abel
  rw [mo_translation_apply hTI y y' a b, Equiv.subLeft_apply, neg_sub, mul_left_comm,
    ← AddChar.map_add_eq_mul, hab]

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_partial_trace_smul {K : Type*} [Fintype K] (c : ℂ) (X : Matrix (Y × K) (Y × K) ℂ) :
    moPartialTrace (c • X) = c • moPartialTrace X := by
  ext y y'
  simp [moPartialTrace, Finset.mul_sum]

omit [DecidableEq A] in
/-- Tracing out the weight after the Fourier change of basis: `Tr_A(Φ₁ X Φ₁†) = |A| Tr_K X`. -/
theorem mo_partial_trace_fourier (X : Matrix (Y × AddChar A ℂ) (Y × AddChar A ℂ) ℂ) :
    moPartialTrace (((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * X *
        ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A)ᴴ) =
      (Fintype.card A : ℂ) • moPartialTrace X := by
  ext y y'
  simp only [moPartialTrace, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    mo_mul_kron_fourier_conj_apply, mo_kron_fourier_mul_apply]
  have h : ∀ (a : A) (χ : AddChar A ℂ), (∑ ψ : AddChar A ℂ, ψ a * X (y, ψ) (y', χ)) * star (χ a) =
      ∑ ψ : AddChar A ℂ, X (y, ψ) (y', χ) * (star (χ a) * ψ a) := fun a χ => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mo_char_orth, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

omit [DecidableEq Y] in
/-- Tracing out the character index of a block-diagonal conjugation. -/
theorem mo_block_partial_trace {K : Type*} [Fintype K] [DecidableEq K] (u : K → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (R : Matrix K K ℂ) :
    moPartialTrace (Matrix.blockDiagonal u * (M ⊗ₖ R) * (Matrix.blockDiagonal u)ᴴ) =
      ∑ k, R k k • (u k * M * (u k)ᴴ) := by
  ext y y'
  have hB : ∀ (k : K) (z : Y), (Matrix.blockDiagonal u * (M ⊗ₖ R)) (y, k) (z, k) =
      ∑ z₁, u k y z₁ * (M z₁ z * R k k) := fun k z => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    simp [Matrix.blockDiagonal_apply']
  simp only [moPartialTrace, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single k (fun χ _ hχ => by
      simp [Matrix.blockDiagonal_apply', Ne.symm hχ]) (by simp), hB,
    Matrix.blockDiagonal_conjTranspose, Matrix.blockDiagonal_apply_eq, Matrix.mul_apply,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
theorem mo_weight_prob_diag {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (ψ : AddChar A ℂ) :
    0 ≤ (((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re ∧
      ((((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re : ℂ) =
        ((moFourier A)ᴴ * ρW * moFourier A) ψ ψ := by
  have h := Complex.le_def.1 ((hρ.conjTranspose_mul_mul_same (moFourier A)).diag_nonneg (i := ψ))
  refine ⟨by simpa using h.1, Complex.ext (by simp) ?_⟩
  simpa using h.2

omit [DecidableEq A] in
theorem mo_weight_prob_nonneg {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (ψ : AddChar A ℂ) :
    0 ≤ moWeightProb ρW ψ :=
  div_nonneg (mo_weight_prob_diag hρ ψ).1 (Nat.cast_nonneg _)

/-- The character weights sum to the trace of the weight state. -/
theorem mo_weight_prob_sum (ρW : Matrix A A ℂ) :
    ∑ ψ, moWeightProb ρW ψ = (Matrix.trace ρW).re := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have htr : Matrix.trace ((moFourier A)ᴴ * ρW * moFourier A) =
      (Fintype.card A : ℂ) * Matrix.trace ρW := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mo_fourier_mul_conj, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [moWeightProb]
  rw [← Finset.sum_div, ← Complex.re_sum]
  change (Matrix.trace ((moFourier A)ᴴ * ρW * moFourier A)).re / _ = _
  rw [htr, show (Fintype.card A : ℂ) = ((Fintype.card A : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  field_simp

/-- **Mixture of unitaries.** For a translation-invariant `U` and every weight state `ρ_W ⪰ 0`
(pure allowed), the reduced map is `M ↦ Σ_ψ p_ψ u_ψ M u_ψ†`. -/
theorem mo_translation_mixture {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (M : Matrix Y Y ℂ) :
    moPartialTrace (U * (M ⊗ₖ ρW) * Uᴴ) =
      ∑ ψ, ((moWeightProb ρW ψ : ℝ) : ℂ) • (moWeightBlock U ψ * M * (moWeightBlock U ψ)ᴴ) := by
  set Φ₁ : Matrix (Y × A) (Y × AddChar A ℂ) ℂ := (1 : Matrix Y Y ℂ) ⊗ₖ moFourier A with hΦ₁
  set R := (moFourier A)ᴴ * ρW * moFourier A with hR
  set B := Matrix.blockDiagonal (moWeightBlock U) with hB
  have hn : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hMR : Φ₁ * (M ⊗ₖ R) * Φ₁ᴴ = M ⊗ₖ (((Fintype.card A : ℂ) ^ 2) • ρW) := by
    rw [hΦ₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hR]
    congr 1
    rw [show moFourier A * ((moFourier A)ᴴ * ρW * moFourier A) * (moFourier A)ᴴ =
        (moFourier A * (moFourier A)ᴴ) * ρW * (moFourier A * (moFourier A)ᴴ) by
          simp only [Matrix.mul_assoc], mo_fourier_mul_conj]
    simp [smul_smul, pow_two]
  have hρ' : M ⊗ₖ ρW = ((Fintype.card A : ℂ) ^ 2)⁻¹ • (Φ₁ * (M ⊗ₖ R) * Φ₁ᴴ) := by
    rw [hMR, Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul]
  have hint : U * Φ₁ = Φ₁ * B := mo_translation_intertwine hTI
  have hint' : Φ₁ᴴ * Uᴴ = Bᴴ * Φ₁ᴴ := by
    rw [← Matrix.conjTranspose_mul, hint, Matrix.conjTranspose_mul]
  have h1 : U * (Φ₁ * (M ⊗ₖ R) * Φ₁ᴴ) * Uᴴ = Φ₁ * (B * (M ⊗ₖ R) * Bᴴ) * Φ₁ᴴ := by
    calc U * (Φ₁ * (M ⊗ₖ R) * Φ₁ᴴ) * Uᴴ = (U * Φ₁) * (M ⊗ₖ R) * (Φ₁ᴴ * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hint, hint']; simp only [Matrix.mul_assoc]
  rw [hρ', Matrix.mul_smul, Matrix.smul_mul, mo_partial_trace_smul, h1, hΦ₁,
    mo_partial_trace_fourier, hB, mo_block_partial_trace, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [smul_smul]
  congr 1
  rw [moWeightProb, Complex.ofReal_div, (mo_weight_prob_diag hρ ψ).2, ← hR]
  push_cast
  field_simp

/-- Each block `u_ψ` of a translation-invariant unitary is unitary. -/
theorem mo_weight_block_unitary {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    (hU : U ∈ Matrix.unitaryGroup (Y × A) ℂ) (ψ : AddChar A ℂ) :
    moWeightBlock U ψ ∈ Matrix.unitaryGroup Y ℂ := by
  set Φ₁ : Matrix (Y × A) (Y × AddChar A ℂ) ℂ := (1 : Matrix Y Y ℂ) ⊗ₖ moFourier A with hΦ₁
  set B := Matrix.blockDiagonal (moWeightBlock U) with hB
  set n : ℂ := (Fintype.card A : ℂ) with hn_def
  have hn : n ≠ 0 := by rw [hn_def]; exact_mod_cast Fintype.card_ne_zero
  have hstar : star n = n := by rw [hn_def]; exact star_natCast _
  have hCC : Φ₁ᴴ * Φ₁ = n • 1 := by
    rw [hΦ₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, mo_fourier_conj_mul, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hCC' : Φ₁ * Φ₁ᴴ = n • 1 := by
    rw [hΦ₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, mo_fourier_mul_conj, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hnB : n • B = Φ₁ᴴ * U * Φ₁ := by
    rw [Matrix.mul_assoc, mo_translation_intertwine hTI, ← Matrix.mul_assoc, hCC, Matrix.smul_mul,
      one_mul]
  have hBB : n • n • (Bᴴ * B) = n • n • (1 : Matrix (Y × AddChar A ℂ) (Y × AddChar A ℂ) ℂ) := by
    have h : (n • B)ᴴ * (n • B) = n • n • (Bᴴ * B) := by
      rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul]
    rw [← h, hnB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Φ₁ᴴ * (Uᴴ * Φ₁) * (Φ₁ᴴ * U * Φ₁) = Φ₁ᴴ * Uᴴ * (Φ₁ * Φ₁ᴴ) * U * Φ₁ := by
          simp only [Matrix.mul_assoc]
      _ = n • (Φ₁ᴴ * (Uᴴ * U) * Φ₁) := by
          rw [hCC']; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one, hCC]
  have hBB' : Bᴴ * B = 1 := smul_right_injective _ hn (smul_right_injective _ hn hBB)
  rw [hB, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one] at hBB'
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact congrFun (Matrix.blockDiagonal_injective hBB') ψ

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
/-- A nonzero block entry comes from a nonzero matrix element of `U`. -/
theorem mo_weight_block_support (U : Matrix (Y × A) (Y × A) ℂ) (ψ : AddChar A ℂ) {y x : Y}
    (h : moWeightBlock U ψ y x ≠ 0) : ∃ d, U (y, d) (x, 0) ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by simp [moWeightBlock, hc])

/-- Scope of the cyclic model. On a finite weight, translation invariance and exact conservation
`[U, H_Y + H_W] = 0` with a real weight Hamiltonian `h` force every transition of `U` to conserve
`H_Y`; such a weight supplies no work. -/
theorem mo_cyclic_weight_conservation (H : Y → ℝ) (h : A → ℝ) {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    (hComm : U * Matrix.diagonal (fun x : Y × A => ((H x.1 + h x.2 : ℝ) : ℂ)) =
      Matrix.diagonal (fun x : Y × A => ((H x.1 + h x.2 : ℝ) : ℂ)) * U) :
    ∀ y y' a a', U (y, a) (y', a') ≠ 0 → H y = H y' := by
  intro y y' a a' hne
  have hcons := mo_energy_conserving_of_commute (fun x : Y × A => H x.1 + h x.2) hComm
  have hb : ∀ b : A, H y + h (b + (a - a')) = H y' + h b := fun b => by
    have hb0 : U (y, b + (a - a')) (y', b) ≠ 0 := by
      rw [mo_translation_apply hTI y y' (b + (a - a')) b, add_sub_cancel_left,
        ← mo_translation_apply hTI y y' a a']
      exact hne
    simpa using hcons (y, b + (a - a')) (y', b) hb0
  have hsum := Finset.sum_congr (s₁ := (univ : Finset A)) rfl fun b _ => hb b
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fintype.sum_equiv (Equiv.addRight (a - a')) (fun b => h (b + (a - a'))) h (fun _ => rfl)]
    at hsum
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have := mul_left_cancel₀ hn.ne' (add_right_cancel hsum)
  exact this

end TranslationWeight

section TranslationFloor

variable {σ ι A : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
  [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Mixed transition matrix `P = Σ_ψ p_ψ |u_ψ|²` of a translation-invariant protocol. -/
noncomputable def moWeightTransition (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    (ρW : Matrix A A ℂ) : Matrix (σ × ι) (σ × ι) ℝ :=
  ∑ ψ, moWeightProb ρW ψ • moUnitaryTransition (moWeightBlock U ψ)

theorem mo_quantum_excited_sum {K : Type*} [Fintype K] (G : Finset σ) (c : K → ℝ)
    (T : K → Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (∑ k, (c k : ℂ) • T k) = ∑ k, c k * moQuantumExcited G (T k) := by
  simp only [mo_quantum_excited_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem mo_final_excited_sum {K : Type*} [Fintype K] (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (p : K → ℝ) (P : K → Matrix (σ × ι) (σ × ι) ℝ) :
    moFinalExcited β lam E G (∑ k, p k • P k) = ∑ k, p k * moFinalExcited β lam E G (P k) := by
  simp only [moFinalExcited, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Reduction for a translation-invariant weight.** For every weight state `ρ_W ⪰ 0` with
`Tr ρ_W = 1` (pure allowed), the mixed transition matrix `P = Σ_ψ p_ψ |u_ψ|²` is doubly
stochastic, obeys the work cap, and the diagonal problem `(λ_min, P)` lies below the final
excited population. -/
theorem mo_translation_reduction [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ) (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β w lamMin : ℝ} (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w) :
    (∀ y x, 0 ≤ moWeightTransition U ρW y x) ∧ (∀ y, ∑ x, moWeightTransition U ρW y x = 1) ∧
      (∀ x, ∑ y, moWeightTransition U ρW y x = 1) ∧
      (∀ y x, moWeightTransition U ρW y x ≠ 0 →
        moJointEnergy ε E y - moJointEnergy ε E x ≤ w) ∧
      moFinalExcited β (fun _ => lamMin) E G (moWeightTransition U ρW) ≤
        moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) := by
  have hp := mo_weight_prob_nonneg hρW
  have hsum : ∑ ψ, moWeightProb ρW ψ = 1 := by rw [mo_weight_prob_sum, hTr, Complex.one_re]
  have hblk := fun ψ : AddChar A ℂ => mo_unitary_transition_stochastic (mo_weight_block_unitary hTI hU ψ)
  have happ : ∀ y x, moWeightTransition U ρW y x =
      ∑ ψ, moWeightProb ρW ψ * moUnitaryTransition (moWeightBlock U ψ) y x := fun y x => by
    simp [moWeightTransition, Matrix.sum_apply]
  refine ⟨fun y x => ?_, fun y => ?_, fun x => ?_, fun y x hyx => ?_, ?_⟩
  · rw [happ]
    exact Finset.sum_nonneg fun ψ _ => mul_nonneg (hp ψ) ((hblk ψ).1 y x)
  · simp only [happ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hblk _).2.1, mul_one, hsum]
  · simp only [happ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hblk _).2.2, mul_one, hsum]
  · rw [happ] at hyx
    obtain ⟨ψ, -, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyx
    have hT : moWeightBlock U ψ y x ≠ 0 := fun h0 =>
      hψ (by simp [moUnitaryTransition, h0])
    obtain ⟨d, hd⟩ := mo_weight_block_support U ψ hT
    simpa using hWork _ _ hd
  · rw [mo_translation_mixture hTI hρW, mo_quantum_excited_sum, moWeightTransition,
      mo_final_excited_sum]
    refine Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left ?_ (hp ψ)
    rw [← mo_unitary_identity_bath_eq]
    exact mo_unitary_coherent_excited_ge β E G ρS _ hLoewner

/-- Round-8 counting floor for a translation-invariant weight in an arbitrary (possibly pure)
state. -/
theorem mo_translation_excited_population_floor [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ) {β J w X lamMin : ℝ} (hβ : 0 ≤ β)
    (hlamMin : 0 ≤ lamMin) (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) := by
  obtain ⟨hn, hrow, hcol, hcap, hle⟩ :=
    mo_translation_reduction ε E G ρS ρW U (β := β) hLoewner hρW hTr hU hTI hWork
  exact (mo_excited_population_floor ε E (fun _ => lamMin) G _ hβ hlamMin (fun _ => le_rfl) hn
    hrow hcol hGround hTop hcap).trans hle

/-- Final-temperature bound for a translation-invariant weight in an arbitrary state. -/
theorem mo_translation_final_temperature_lower_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ) {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_translation_excited_population_floor ε E G ρS ρW U hβ hlamMin hLoewner hρW hTr hU hTI
      hGround hTop hWork).trans hFinal.le)).2

/-- A final Gibbs population at `T'` gives a `T'' ∈ (0, T']` at which the mixed diagonal problem
`(λ_min, P)` ends exactly Gibbs. -/
theorem mo_translation_gibbs_reduction [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ) (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β Δ w lamMin T' : ℝ} (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧
      moFinalExcited β (fun _ => lamMin) E G (moWeightTransition U ρW) =
        moGibbsExcited ε G T'' := by
  obtain ⟨-, -, -, -, hle⟩ :=
    mo_translation_reduction ε E G ρS ρW U (β := β) hLoewner hρW hTr hU hTI hWork
  rw [hFinal] at hle
  by_cases hExc : ∃ s, s ∉ G
  · have hp := mo_weight_prob_nonneg hρW
    have hsum : ∑ ψ, moWeightProb ρW ψ = 1 := by rw [mo_weight_prob_sum, hTr, Complex.one_re]
    obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ, 0 < moWeightProb ρW ψ := by
      by_contra hc
      push Not at hc
      have : ∑ ψ, moWeightProb ρW ψ ≤ 0 := Finset.sum_nonpos fun ψ _ => hc ψ
      linarith
    have hpos : 0 < moFinalExcited β (fun _ => lamMin) E G (moWeightTransition U ρW) := by
      rw [moWeightTransition, mo_final_excited_sum]
      exact Finset.sum_pos' (fun ψ _ => mul_nonneg (hp ψ) (mo_unitary_identity_bath_pos β E G
        (mo_weight_block_unitary hTI hU ψ) hlamMin hExc).le)
        ⟨ψ₀, mem_univ _, mul_pos hψ₀ (mo_unitary_identity_bath_pos β E G
          (mo_weight_block_unitary hTI hU ψ₀) hlamMin hExc)⟩
    obtain ⟨T'', h0, h1, h2⟩ :=
      mo_gibbs_excited_attains ε G hΔ hT' hGne hGround hGap hpos hle
    exact ⟨T'', h0, h1, h2.symm⟩
  · refine ⟨T', hT', le_rfl, ?_⟩
    simp only [not_exists, not_not] at hExc
    have hempty : univ.filter (fun y : σ × ι => y.1 ∉ G) = ∅ := by
      ext y
      simp [hExc y.1]
    have hempty' : univ.filter (fun s : σ => s ∉ G) = ∅ := by
      ext s
      simp [hExc s]
    simp only [moFinalExcited, moGibbsExcited, hempty, hempty', Finset.sum_empty, zero_div]

/-- Eventual radiation time law (arXiv v4 eq. (14) form) for a translation-invariant weight in
an arbitrary (possibly pure) state. -/
theorem mo_translation_radiation_eventual_time_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  obtain ⟨hn, hrow, hcol, hcap, -⟩ :=
    mo_translation_reduction ε E G ρS ρW U (β := β) hLoewner hρW hTr hU hTI hWork
  obtain ⟨T'', hT'', hle, hEq⟩ := mo_translation_gibbs_reduction ε E G ρS ρW U hΔ hT' hlamMin
    hLoewner hρW hTr hU hTI hGne hGround hGap hWork hFinal
  exact (mo_radiation_eventual_time_bound ε E (fun _ => lamMin) G _ D hD hνD hβ hΔ hT'' hlamMin
    (fun _ => le_rfl) hn hrow hcol hGne hGround hGap hTop hcap hEq hα hJw hκ hdg hE₀ hLow hUp ht
    hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀ hGrow ht₀).trans hle

end TranslationFloor

end Coelestis.Thermodynamics
