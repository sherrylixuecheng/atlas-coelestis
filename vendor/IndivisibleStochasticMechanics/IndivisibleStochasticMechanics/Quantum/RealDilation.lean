/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Hamiltonian
public import IndivisibleStochasticMechanics.Quantum.Dilation

/-!
# Real dilations: trading `ℂ` for a hidden bit

Write a complex matrix as `U = A + iB` with `A`, `B` real. The **realification**

  `realify U = [[A, -B], [B, A]]`

is a real matrix on `n × Bool`: the extra bit says whether a coordinate is a real
(`false`) or an imaginary (`true`) part. It is a continuous ring homomorphism, so it
commutes with the exponential, and it sends `Uᴴ` to the transpose. Hence:

* a unitary `U` becomes a real **orthogonal** matrix (`realify_mem_orthogonalGroup`);
* the Hamiltonian evolution `exp(-itH)` becomes the real orthogonal one-parameter group
  `exp(tA)`, where `A = realify(-iH)` is antisymmetric (`realify_hamiltonianEvolution`);
* `‖Uᵢⱼ‖² = Aᵢⱼ² + Bᵢⱼ²`, so the process `Γ(t)` of `H` is the **marginal over the
  hidden bit** of the Born matrix of `exp(tA)`, starting from either value of the bit
  (`ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator`). In the language of `ISM.Dilation`, the bit
  is an environment of size two and the dilating unitary is real
  (`isUnitaryDilation_exp_realGenerator`).

This is the real representation of quantum theory (E. C. G. Stueckelberg, Helv. Phys. Acta
33, 727 (1960); J. Myrheim, arXiv:quant-ph/9905037), which Barandes uses in the stochastic
setting (arXiv:2507.21192 §4.2). The bit is not free structure: every realified matrix
commutes with `J = realify(i · 1)`, a **complex structure** (`J² = -1`), and a real matrix
commutes with `J` iff it is a realification (`commute_complexStructure_iff`). Barandes argues
that this `J` *is* `ℂ` in disguise (arXiv:2602.01043 §2).

## When no hidden bit is needed

If `H` is *gauge-equivalent to a purely imaginary matrix*, that is
`Hᵢⱼ = d̄ᵢ (i Sᵢⱼ) dⱼ` with `S` real and `|dᵢ| = 1`, then
`Γ(t)ᵢⱼ = (exp(tS))ᵢⱼ²` and `exp(tS)` is real orthogonal on `n` itself
(`ofHamiltonian_Γ_eq_sq_exp_of_gauge`): the process is realized by a real one-parameter
group with **no extra dimension**. Hermiticity forces `Sᵀ = -S`
(`transpose_eq_neg_of_gauge`). The qubit with `H = σₓ` is an example
(`ISM.Qubit.process_Γ_eq_sq_exp`). The observation is elementary; that edge phases of a
Hamiltonian are a gauge freedom, with the loop phases as invariants, is standard in the
theory of chiral quantum walks (Zimborás et al., Sci. Rep. 3, 2361 (2013),
arXiv:1208.4049). Whether the condition is also *necessary* is open (see `ROADMAP.md`).

## An obstruction

The bit cannot always be removed. A matrix of squared entries of a real orthogonal matrix
is *orthostochastic*; not every unistochastic matrix is, and the uniform `3 × 3` matrix is
the classic example (`not_isOrthostochastic_uniform_three`; see Bengtsson et al., Commun.
Math. Phys. 259, 307 (2005), arXiv:math/0402325). Gauge-imaginary Hamiltonians give
orthostochastic `Γ(t)` at every time (`isOrthostochastic_of_gauge`), so any Hamiltonian
whose process passes through the uniform matrix needs the hidden bit, or some other extra
structure, in dimension `n`. The triangle `ISM.Triangle` is such an example.

## References

* J. A. Barandes, *Quantum systems as indivisible stochastic processes*, arXiv:2507.21192.
* J. A. Barandes, *A Deflationary Account of Quantum Theory and its Implications for the
  Complex Numbers*, arXiv:2602.01043.
* E. C. G. Stueckelberg, *Quantum theory in real Hilbert space*, Helv. Phys. Acta 33 (1960).
-/

@[expose] public section

open Matrix Complex NormedSpace

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The realification -/

/-- The real `2 × 2` block of a complex number, `z ↦ [[re z, -im z], [im z, re z]]`, indexed
by `Bool` (`false` = real part, `true` = imaginary part). -/
def realBlock (z : ℂ) : Bool → Bool → ℝ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re

@[simp] lemma realBlock_false_false (z : ℂ) : realBlock z false false = z.re := rfl
@[simp] lemma realBlock_false_true (z : ℂ) : realBlock z false true = -z.im := rfl
@[simp] lemma realBlock_true_false (z : ℂ) : realBlock z true false = z.im := rfl
@[simp] lemma realBlock_true_true (z : ℂ) : realBlock z true true = z.re := rfl

/-- The underlying function of `realify`. -/
def realifyFun {m : Type*} (U : Matrix m m ℂ) : Matrix (m × Bool) (m × Bool) ℝ :=
  Matrix.of fun p q => realBlock (U p.1 q.1) p.2 q.2

omit [Fintype n] [DecidableEq n] in
lemma realifyFun_apply (U : Matrix n n ℂ) (i j : n) (a b : Bool) :
    realifyFun U (i, a) (j, b) = realBlock (U i j) a b := rfl

omit [Fintype n] in
lemma realifyFun_one : realifyFun (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [realifyFun_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j <;> cases a <;> cases b <;> simp [h]

omit [DecidableEq n] in
lemma realifyFun_mul (U V : Matrix n n ℂ) :
    realifyFun (U * V) = realifyFun U * realifyFun V := by
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [realifyFun_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, realifyFun_apply]
  cases a <;> cases c <;>
    simp [Complex.re_sum, Complex.im_sum, -Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The **realification** `U = A + iB ↦ [[A, -B], [B, A]]`, a ring homomorphism from complex
matrices on `n` to real matrices on `n × Bool`. -/
def realify : Matrix n n ℂ →+* Matrix (n × Bool) (n × Bool) ℝ where
  toFun := realifyFun
  map_one' := realifyFun_one
  map_mul' := realifyFun_mul
  map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; cases a <;> cases b <;> simp [realifyFun]
  map_add' U V := by ext ⟨i, a⟩ ⟨j, b⟩; cases a <;> cases b <;> simp [realifyFun]; ring

lemma realify_apply (U : Matrix n n ℂ) (i j : n) (a b : Bool) :
    realify U (i, a) (j, b) = realBlock (U i j) a b := rfl

/-- `realify Uᴴ = (realify U)ᵀ`. -/
lemma realify_conjTranspose (U : Matrix n n ℂ) : realify Uᴴ = (realify U)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  cases a <;> cases b <;> simp [realify_apply]

lemma continuous_realify : Continuous (realify : Matrix n n ℂ → _) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
  have h : Continuous fun U : Matrix n n ℂ => U i j :=
    (continuous_apply j).comp (continuous_apply i)
  cases a <;> cases b
  · exact Complex.continuous_re.comp h
  · exact (Complex.continuous_im.comp h).neg
  · exact Complex.continuous_im.comp h
  · exact Complex.continuous_re.comp h

/-- Realification commutes with the exponential. -/
lemma realify_exp (X : Matrix n n ℂ) : realify (exp X) = exp (realify X) := by
  open scoped Norms.Operator in exact map_exp realify continuous_realify X

/-- The realification of a unitary matrix is real orthogonal. -/
theorem realify_mem_orthogonalGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    realify U ∈ orthogonalGroup (n × Bool) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ← realify_conjTranspose, ← map_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU,
    map_one]

/-- `‖Uᵢⱼ‖² = (re Uᵢⱼ)² + (im Uᵢⱼ)²` is the sum over the hidden bit of the squared entries
of `realify U`, starting from either value `b` of the bit. -/
theorem norm_sq_eq_sum_sq_realify (U : Matrix n n ℂ) (i j : n) (b : Bool) :
    ‖U i j‖ ^ 2 = ∑ a, realify U (i, a) (j, b) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  cases b <;> simp [realify_apply] <;> ring

/-! ### The complex structure -/

/-- The **complex structure** `J = realify(i · 1)`: on each block, `[[0, -1], [1, 0]]`. -/
def complexStructure : Matrix (n × Bool) (n × Bool) ℝ := realify (I • (1 : Matrix n n ℂ))

/-- `J² = -1`. -/
theorem complexStructure_mul_self :
    (complexStructure : Matrix (n × Bool) (n × Bool) ℝ) * complexStructure = -1 := by
  rw [complexStructure, ← map_mul, smul_mul_smul_comm, I_mul_I, one_mul, neg_one_smul, map_neg,
    map_one]

/-- `Jᵀ = -J`, so `J` is orthogonal. -/
theorem complexStructure_transpose :
    (complexStructure : Matrix (n × Bool) (n × Bool) ℝ)ᵀ = -complexStructure := by
  rw [complexStructure, ← realify_conjTranspose, ← map_neg, conjTranspose_smul,
    conjTranspose_one, ← neg_smul]
  simp

/-- Every realification commutes with `J`. -/
theorem commute_realify_complexStructure (U : Matrix n n ℂ) :
    Commute (realify U) complexStructure := by
  rw [complexStructure, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]

/-- A real matrix on `n × Bool` commuting with `J` is a realification. -/
theorem exists_realify_of_commute {M : Matrix (n × Bool) (n × Bool) ℝ}
    (hM : Commute M complexStructure) : ∃ U : Matrix n n ℂ, realify U = M := by
  have h : ∀ i j a b, (M * complexStructure : Matrix (n × Bool) (n × Bool) ℝ) (i, a) (j, b) =
      (complexStructure * M : Matrix (n × Bool) (n × Bool) ℝ) (i, a) (j, b) :=
    fun i j a b => by rw [hM.eq]
  have hJ : ∀ i j a b, (complexStructure : Matrix (n × Bool) (n × Bool) ℝ) (i, a) (j, b) =
      if i = j then realBlock I a b else 0 := fun i j a b => by
    by_cases hij : i = j <;> cases a <;> cases b <;>
      simp [complexStructure, realify_apply, hij]
  refine ⟨Matrix.of fun i j => ⟨M (i, false) (j, false), M (i, true) (j, false)⟩, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  have h1 := h i j false true
  have h2 := h i j true true
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, hJ] at h1 h2
  simp at h1 h2
  cases a <;> cases b <;> simp [realify_apply] <;> linarith

/-- **The real matrices on `n × Bool` that commute with `J` are exactly the realified complex
matrices.** -/
theorem commute_complexStructure_iff (M : Matrix (n × Bool) (n × Bool) ℝ) :
    Commute M complexStructure ↔ ∃ U : Matrix n n ℂ, realify U = M :=
  ⟨exists_realify_of_commute, fun ⟨U, hU⟩ => hU ▸ commute_realify_complexStructure U⟩

/-! ### Hamiltonian processes as marginals of a real orthogonal group -/

/-- The real generator `A = realify(-iH)` of the realified Hamiltonian evolution. -/
noncomputable def realGenerator (H : Matrix n n ℂ) : Matrix (n × Bool) (n × Bool) ℝ :=
  realify ((-I) • H)

/-- For a Hermitian `H`, the real generator is antisymmetric. -/
theorem realGenerator_transpose {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (realGenerator H)ᵀ = -realGenerator H := by
  rw [realGenerator, ← realify_conjTranspose, conjTranspose_smul, hH.eq, ← map_neg]
  congr 1; simp

theorem commute_realGenerator_complexStructure (H : Matrix n n ℂ) :
    Commute (realGenerator H) complexStructure :=
  commute_realify_complexStructure _

/-- `realify(exp(-itH)) = exp(tA)` with `A = realify(-iH)`. -/
theorem realify_hamiltonianEvolution (H : Matrix n n ℂ) (t : ℝ) :
    realify (hamiltonianEvolution H t) = exp (t • realGenerator H) := by
  rw [hamiltonianEvolution, realify_exp, realGenerator]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  cases a <;> cases b <;> simp [realify_apply]

/-- `exp(tA)` is a real orthogonal one-parameter group. -/
theorem exp_realGenerator_mem_orthogonalGroup {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (t : ℝ) : exp (t • realGenerator H) ∈ orthogonalGroup (n × Bool) ℝ := by
  rw [← realify_hamiltonianEvolution]
  exact realify_mem_orthogonalGroup (hamiltonianEvolution_mem_unitaryGroup hH t)

/-- **Trading `ℂ` for a hidden bit.** The process of a Hermitian Hamiltonian `H` is the
marginal, over the hidden bit, of the Born matrix of the real orthogonal group `exp(tA)`,
whatever the initial value `b` of the bit:
`Γᵢⱼ(t) = ∑ₐ exp(tA)₍ᵢ,ₐ₎₍ⱼ,ᵦ₎²`. -/
theorem ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (t : ℝ) (i j : n) (b : Bool) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j =
      ∑ a, exp (t • realGenerator H) (i, a) (j, b) ^ 2 := by
  rw [GenStochasticProcess.ofHamiltonian_Γ_apply, norm_sq_eq_sum_sq_realify _ _ _ b,
    realify_hamiltonianEvolution]

/-- A real orthogonal matrix, viewed as a complex matrix, is unitary. -/
theorem map_ofReal_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {O : Matrix m m ℝ} (hO : O ∈ orthogonalGroup m ℝ) :
    O.map ((↑) : ℝ → ℂ) ∈ unitaryGroup m ℂ := by
  have h := mem_unitaryGroup_iff.mp hO
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at *
  have : (O.map ((↑) : ℝ → ℂ))ᴴ = (Oᴴ).map ((↑) : ℝ → ℂ) := by
    ext i j; simp
  rw [this]
  calc _ = (O * Oᴴ).map ((↑) : ℝ → ℂ) := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [h]; exact Matrix.map_one _ (by simp) (by simp)

/-- In the language of `ISM.Dilation`: the hidden bit is an environment of size two, and the
dilating unitary of `Γ(t)` is the *real* matrix `exp(tA)`, from a one-parameter group. -/
theorem isUnitaryDilation_exp_realGenerator {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ)
    (b : Bool) :
    IsUnitaryDilation ((GenStochasticProcess.ofHamiltonian H hH).Γ t)
      ((exp (t • realGenerator H)).map ((↑) : ℝ → ℂ)) b := by
  refine ⟨map_ofReal_mem_unitaryGroup (exp_realGenerator_mem_orthogonalGroup hH t),
    fun i j => ?_⟩
  rw [ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator hH t i j b]
  simp [Complex.norm_real, sq_abs]

/-! ### When no hidden bit is needed -/

/-- The complex exponential of a real matrix is real. -/
theorem map_ofReal_exp (S : Matrix n n ℝ) :
    (exp S).map ((↑) : ℝ → ℂ) = exp (S.map ((↑) : ℝ → ℂ)) := by
  have hc : Continuous (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  open scoped Norms.Operator in exact map_exp _ hc S

/-- The exponential of a real antisymmetric matrix is orthogonal. -/
theorem exp_mem_orthogonalGroup_of_transpose_eq_neg {S : Matrix n n ℝ} (hS : Sᵀ = -S) :
    exp S ∈ orthogonalGroup n ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.exp_transpose, hS, ← Matrix.exp_add_of_commute _ _ ((Commute.refl S).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

omit [Fintype n] [DecidableEq n] in
/-- If a Hermitian `H` is gauge-equivalent to the purely imaginary matrix `iS`, then the real
matrix `S` is antisymmetric. -/
theorem transpose_eq_neg_of_gauge {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) {S : Matrix n n ℝ}
    (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j) : Sᵀ = -S := by
  ext i j
  have h := congr_fun (congr_fun hH j) i
  rw [conjTranspose_apply, hS, hS] at h
  have hne : star (d j) * d i ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> rw [← norm_ne_zero_iff]
    · rw [norm_star, hd]; exact one_ne_zero
    · rw [hd]; exact one_ne_zero
  have h' : star (d j) * d i * ((S i j : ℂ) + S j i) = 0 := by
    have hs : star (star (d i) * (I * (S i j : ℂ)) * d j) =
        star (d j) * (-I * S i j) * d i := by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_conj]; ring
    rw [hs] at h
    linear_combination I * h + star (d j) * d i * ((S i j : ℂ) + S j i) * I_sq
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hne
  · rw [transpose_apply, Matrix.neg_apply]
    have : ((S j i + S i j : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0
    linarith [Complex.ofReal_eq_zero.mp this]

/-- **No hidden bit is needed for gauge-imaginary Hamiltonians.** If
`Hᵢⱼ = d̄ᵢ (i Sᵢⱼ) dⱼ` with `S` real and `|dᵢ| = 1`, then `Γᵢⱼ(t) = (exp(tS))ᵢⱼ²`,
and `exp(tS)` is real orthogonal on `n` itself (`exp_mem_orthogonalGroup_of_gauge`). -/
theorem ofHamiltonian_Γ_eq_sq_exp_of_gauge {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) {S : Matrix n n ℝ}
    (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j) (t : ℝ) (i j : n) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j = exp (t • S) i j ^ 2 := by
  have hdd : ∀ k, star (d k) * d k = 1 := fun k => by
    rw [Complex.star_def, Complex.conj_mul', hd]; simp
  have hDD : star (diagonal d) * diagonal d = 1 := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; exact hdd k
  have hDinv : (diagonal d)⁻¹ = star (diagonal d) := Matrix.inv_eq_left_inv hDD
  have hDu : IsUnit (diagonal d) :=
    ⟨⟨diagonal d, star (diagonal d), mul_eq_one_comm.mp hDD, hDD⟩, rfl⟩
  have hX : (-(t : ℂ) * I) • H =
      (diagonal d)⁻¹ * (t • S).map ((↑) : ℝ → ℂ) * diagonal d := by
    ext k l
    rw [hDinv, star_eq_conjTranspose, diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.smul_apply, hS, Matrix.map_apply, Matrix.smul_apply]
    simp only [Pi.star_apply, smul_eq_mul, Complex.ofReal_mul]
    ring_nf; rw [I_sq]; ring
  rw [GenStochasticProcess.ofHamiltonian_Γ_apply, hamiltonianEvolution, hX,
    Matrix.exp_conj' _ _ hDu, ← map_ofReal_exp, hDinv, star_eq_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, map_apply]
  simp [hd]

/-- Under the same hypotheses, `exp(tS)` is a real orthogonal one-parameter group on `n`. -/
theorem exp_mem_orthogonalGroup_of_gauge {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) {S : Matrix n n ℝ}
    (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j) (t : ℝ) :
    exp (t • S) ∈ orthogonalGroup n ℝ := by
  apply exp_mem_orthogonalGroup_of_transpose_eq_neg
  rw [transpose_smul, transpose_eq_neg_of_gauge hH hd hS, smul_neg]

/-! ### Orthostochastic matrices, and an obstruction -/

/-- `Γ` is *orthostochastic* if it is the matrix of squared entries of a real orthogonal
matrix. -/
def IsOrthostochastic (Γ : Matrix n n ℝ) : Prop :=
  ∃ O ∈ orthogonalGroup n ℝ, ∀ i j, Γ i j = O i j ^ 2

/-- Orthostochastic matrices are unistochastic. -/
theorem IsOrthostochastic.isUnistochastic {Γ : Matrix n n ℝ} (h : IsOrthostochastic Γ) :
    IsUnistochastic Γ := by
  obtain ⟨O, hO, hΓ⟩ := h
  refine ⟨O.map ((↑) : ℝ → ℂ), map_ofReal_mem_unitaryGroup hO, fun i j => ?_⟩
  simp [hΓ, Complex.norm_real, sq_abs]

/-- For a gauge-imaginary Hamiltonian, every `Γ(t)` is orthostochastic. -/
theorem isOrthostochastic_of_gauge {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) {S : Matrix n n ℝ}
    (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j) (t : ℝ) :
    IsOrthostochastic ((GenStochasticProcess.ofHamiltonian H hH).Γ t) :=
  ⟨exp (t • S), exp_mem_orthogonalGroup_of_gauge hH hd hS t,
    ofHamiltonian_Γ_eq_sq_exp_of_gauge hH hd hS t⟩

/-- **The uniform `3 × 3` matrix is not orthostochastic**: there is no real Hadamard matrix
of order `3`. Two orthogonal rows would give `∑ₖ O₀ₖ O₁ₖ = 0` with every term `± 1/3`, and
three terms `± 1/3` never add up to `0`. -/
theorem not_isOrthostochastic_uniform_three :
    ¬ IsOrthostochastic (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ)) := by
  rintro ⟨O, hO, hΓ⟩
  have h := congr_fun (congr_fun (mem_unitaryGroup_iff.mp hO) 0) 1
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
    transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
  have hsq : ∀ k : Fin 3, (3 * (O 0 k * O 1 k)) ^ 2 = 1 := fun k => by
    have h0 := hΓ 0 k; have h1 := hΓ 1 k
    simp only [of_apply] at h0 h1
    nlinarith [h0, h1]
  have hpm : ∀ k : Fin 3, 3 * (O 0 k * O 1 k) = 1 ∨ 3 * (O 0 k * O 1 k) = -1 := fun k => by
    have : (3 * (O 0 k * O 1 k) - 1) * (3 * (O 0 k * O 1 k) + 1) = 0 := by
      linear_combination hsq k
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  simp at h
  rcases hpm 0 with a | a <;> rcases hpm 1 with b | b <;> rcases hpm 2 with c | c <;> linarith

end ISM
