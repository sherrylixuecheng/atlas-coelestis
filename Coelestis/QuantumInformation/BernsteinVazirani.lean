import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin

/-!
# QI-21 · Bernstein–Vazirani algorithm (proof)

**Theory.** An oracle evaluates `f(x) = s · x mod 2` for an unknown `s ∈ {0,1}ⁿ`. A single
query in the circuit `H^⊗n U_f H^⊗n` applied to `|0…0⟩` produces exactly the basis state
`|s⟩`, so a computational-basis measurement returns `s` with probability `1`.

**Setting.** `n` qubits; bit strings are `Fin n → ZMod 2` and the computational basis of
`(ℂ²)^⊗n` is indexed by them, so states are vectors `(Fin n → ZMod 2) → ℂ` and gates are
matrices over that index type. The dot product is Mathlib's `dotProduct` in `ZMod 2`. The
sign `(−1)^b` of a bit is `bvSign b`. The Walsh–Hadamard gate `H^⊗n` is defined by its
entries `(−1)^{x·y}/√2ⁿ`; the phase oracle is the diagonal matrix with entries `(−1)^{f(x)}`.
The standard bit oracle `U_f |x⟩|b⟩ = |x⟩|b ⊕ f(x)⟩` on `n + 1` qubits is also modelled
(index type `(Fin n → ZMod 2) × ZMod 2`), and phase kickback with the ancilla in
`|−⟩ = (|0⟩ − |1⟩)/√2` reduces it to the phase oracle.

**Results.**
* `bv_sum_sign_dotProduct`: `∑ₓ (−1)^{t·x} = 2ⁿ [t = 0]` (character orthogonality on
  `(ZMod 2)ⁿ`).
* `bvHadamard_mul_self`, `bvHadamard_mem_unitaryGroup`: `H^⊗n` is its own inverse and unitary.
* `bernsteinVazirani_phase`: `H^⊗n O_f H^⊗n |0…0⟩ = |s⟩` for the phase oracle of `f = s · _`.
* `bernsteinVazirani_phase_prob`: the probability of outcome `y` is `1` if `y = s`, else `0`.
* `bvStandardOracle_ket`, `bvStandardOracle_kickback`: `U_f` acts as `|x,b⟩ ↦ |x,b+f x⟩`, and
  `U_f (ψ ⊗ |−⟩) = (O_f ψ) ⊗ |−⟩` for every `f` and `ψ`.
* `bernsteinVazirani_standard`, `bernsteinVazirani_standard_prob`: with the standard oracle and
  an ancilla in `|−⟩`, `(H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1) |0…0⟩|−⟩ = |s⟩|−⟩`, and measuring the first
  `n` qubits gives `s` with probability `1`.

**Not covered.** The recursive Fourier sampling problem and the quantum–classical query
separation of the same paper; classical lower bounds; noise. The ancilla is prepared in
`|−⟩` directly (the usual `X` then `H` on `|0⟩` is not modelled separately).

**Proof sketch.** For `t ≠ 0` pick `i` with `tᵢ = 1`; the translation `x ↦ x + eᵢ` flips the
sign of `(−1)^{t·x}`, so the sum equals its negative and vanishes. Then
`(H O_f H |0⟩)_y = 2⁻ⁿ ∑ₓ (−1)^{(y+s)·x} = [y = s]`. Phase kickback is the identity
`(−1)^{b + f x} = (−1)^{f x} (−1)^b` together with `U_f` being a permutation matrix.

Catalogue: QI-21.
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Kronecker

/-- The sign `(−1)^b` of a bit `b ∈ ZMod 2`. -/
def bvSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- Computational-basis vector `|x⟩`. -/
def bvKet {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ := Pi.single x 1

/-- The Walsh–Hadamard gate `H^⊗n`, with entries `(−1)^{x·y} / √2ⁿ`. -/
noncomputable def bvHadamard (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun x y => bvSign (x ⬝ᵥ y) / ((Real.sqrt 2 : ℂ)) ^ n

/-- Phase oracle `O_f |x⟩ = (−1)^{f x} |x⟩`. -/
def bvPhaseOracle {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun x => bvSign (f x)

/-- Standard bit oracle `U_f |x⟩|b⟩ = |x⟩|b + f x⟩` on `n + 1` qubits (a permutation matrix). -/
def bvStandardOracle {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix ((Fin n → ZMod 2) × ZMod 2) ((Fin n → ZMod 2) × ZMod 2) ℂ :=
  Matrix.of fun p q => if q = (p.1, p.2 + f p.1) then 1 else 0

/-- The ancilla state `|−⟩ = (|0⟩ − |1⟩)/√2`. -/
noncomputable def bvMinus : ZMod 2 → ℂ := fun b => bvSign b / (Real.sqrt 2 : ℂ)

/-- Product vector `ψ ⊗ φ`. -/
def bvTensor {α β : Type*} (ψ : α → ℂ) (φ : β → ℂ) : α × β → ℂ := fun p => ψ p.1 * φ p.2

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma bvSign_add (a b : ZMod 2) : bvSign (a + b) = bvSign a * bvSign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bvSign, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma star_bvSign (a : ZMod 2) : star (bvSign a) = bvSign a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [bvSign]

private lemma bvSign_zero : bvSign 0 = 1 := by simp [bvSign]

private lemma bvSign_one : bvSign 1 = -1 := by simp [bvSign]

private lemma sqrt2_pow_sq (n : ℕ) :
    ((Real.sqrt 2 : ℂ)) ^ n * ((Real.sqrt 2 : ℂ)) ^ n = 2 ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

private lemma sqrt2_pow_ne_zero (n : ℕ) : ((Real.sqrt 2 : ℂ)) ^ n ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- Character orthogonality on `(ZMod 2)ⁿ`: `∑ₓ (−1)^{t·x} = 2ⁿ` if `t = 0` and `0` otherwise. -/
theorem bv_sum_sign_dotProduct {n : ℕ} (t : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, bvSign (t ⬝ᵥ x) = if t = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with ht
  · subst ht
    simp [bvSign_zero]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (funext h)
    have hti : t i = 1 := (zmod2_cases (t i)).resolve_left hi
    have hEquiv := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))
      (fun x => bvSign (t ⬝ᵥ x))
    have hShift : ∑ x : Fin n → ZMod 2, bvSign (t ⬝ᵥ x)
        = -∑ x : Fin n → ZMod 2, bvSign (t ⬝ᵥ x) := by
      conv_lhs => rw [← hEquiv]
      simp only [Equiv.coe_addRight, dotProduct_add, bvSign_add, dotProduct_single, mul_one,
        hti, bvSign_one, mul_neg_one, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ x : Fin n → ZMod 2, bvSign (t ⬝ᵥ x) = 0 := by
      linear_combination hShift
    simpa using h2

private lemma bv_neg_eq_self {n : ℕ} (z : Fin n → ZMod 2) : -z = z :=
  funext fun i => ZMod.neg_eq_self_mod_two (z i)

private lemma bv_eq_of_add_eq_zero {n : ℕ} {x z : Fin n → ZMod 2} (h : x + z = 0) : x = z := by
  rw [← bv_neg_eq_self z, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

private lemma bv_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  have h := add_neg_cancel x
  rwa [bv_neg_eq_self] at h

/-- `H^⊗n` is its own inverse. -/
theorem bvHadamard_mul_self (n : ℕ) : bvHadamard n * bvHadamard n = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hEq : ∀ y : Fin n → ZMod 2,
      bvHadamard n x y * bvHadamard n y z = ((2 : ℂ) ^ n)⁻¹ * bvSign ((x + z) ⬝ᵥ y) := by
    intro y
    simp only [bvHadamard, Matrix.of_apply]
    rw [add_dotProduct, bvSign_add, dotProduct_comm y z, ← sqrt2_pow_sq n]
    have := sqrt2_pow_ne_zero n
    field_simp
  rw [Finset.sum_congr rfl (fun y _ => hEq y), ← Finset.mul_sum, bv_sum_sign_dotProduct]
  by_cases h : x = z
  · subst h
    simp only [bv_add_self x, ↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)
  · simp only [mt bv_eq_of_add_eq_zero h, h, ↓reduceIte, mul_zero]

/-- `H^⊗n` is Hermitian. -/
theorem bvHadamard_conjTranspose (n : ℕ) : (bvHadamard n)ᴴ = bvHadamard n := by
  ext x y
  simp [bvHadamard, Matrix.conjTranspose_apply, star_bvSign, dotProduct_comm, Complex.conj_ofReal]

/-- `H^⊗n` is unitary. -/
theorem bvHadamard_mem_unitaryGroup (n : ℕ) :
    bvHadamard n ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (bvHadamard n)ᴴ * bvHadamard n = 1
  rw [bvHadamard_conjTranspose, bvHadamard_mul_self]

/-- The Bernstein–Vazirani state: `H^⊗n O_f H^⊗n |0…0⟩`. -/
noncomputable def bvOutput {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  bvHadamard n *ᵥ (bvPhaseOracle f *ᵥ (bvHadamard n *ᵥ bvKet 0))

/-- **Bernstein–Vazirani (phase oracle).** For `f x = s · x`, one query gives exactly `|s⟩`. -/
theorem bernsteinVazirani_phase {n : ℕ} (s : Fin n → ZMod 2) :
    bvOutput (fun x => s ⬝ᵥ x) = bvKet s := by
  have hH0 : bvHadamard n *ᵥ bvKet 0 = fun _ => 1 / (Real.sqrt 2 : ℂ) ^ n := by
    funext x
    simp [bvKet, bvHadamard, Matrix.mulVec, dotProduct, Pi.single_apply, bvSign_zero]
  have hMid : bvPhaseOracle (fun x => s ⬝ᵥ x) *ᵥ (fun _ => 1 / (Real.sqrt 2 : ℂ) ^ n)
      = fun x => bvSign (s ⬝ᵥ x) / (Real.sqrt 2 : ℂ) ^ n := by
    funext x
    simp [bvPhaseOracle, Matrix.mulVec_diagonal, div_eq_mul_inv]
  have hMul := congrFun (congrFun (bvHadamard_mul_self n) s) 0
  funext y
  rw [bvOutput, hH0, hMid]
  have hRow : (bvHadamard n *ᵥ fun x => bvSign (s ⬝ᵥ x) / (Real.sqrt 2 : ℂ) ^ n) y
      = (bvHadamard n * bvHadamard n) y s := by
    rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [bvHadamard, Matrix.of_apply, dotProduct_comm x s]
  rw [hRow, bvHadamard_mul_self, Matrix.one_apply]
  simp [bvKet, Pi.single_apply]

/-- Measurement statistics: outcome `y` has probability `1` if `y = s` and `0` otherwise. -/
theorem bernsteinVazirani_phase_prob {n : ℕ} (s y : Fin n → ZMod 2) :
    Complex.normSq (bvOutput (fun x => s ⬝ᵥ x) y) = if y = s then 1 else 0 := by
  rw [bernsteinVazirani_phase]
  by_cases h : y = s <;> simp [bvKet, h]

/-- The standard oracle acts on basis states by `|x, b⟩ ↦ |x, b + f x⟩`. -/
theorem bvStandardOracle_ket {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) (b : ZMod 2) :
    bvStandardOracle f *ᵥ bvKet (x, b) = bvKet (x, b + f x) := by
  funext p
  simp only [bvStandardOracle, bvKet, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨p1, p2⟩ := p
  dsimp only
  have hb : ∀ c : ZMod 2, c + c = 0 := by decide
  have hiff : (x, b) = (p1, p2 + f p1) ↔ (p1, p2) = (x, b + f x) := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by rw [add_assoc, hb, add_zero]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by rw [add_assoc, hb, add_zero]⟩
  simp only [hiff]

/-- **Phase kickback.** With the ancilla in `|−⟩`, `U_f (ψ ⊗ |−⟩) = (O_f ψ) ⊗ |−⟩`. -/
theorem bvStandardOracle_kickback {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ψ : (Fin n → ZMod 2) → ℂ) :
    bvStandardOracle f *ᵥ bvTensor ψ bvMinus = bvTensor (bvPhaseOracle f *ᵥ ψ) bvMinus := by
  funext p
  simp only [bvStandardOracle, bvTensor, bvMinus, bvPhaseOracle, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.diagonal_apply, Finset.sum_ite_eq, bvSign_add]
  ring

/-- `(A ⊗ 1)(ψ ⊗ φ) = (A ψ) ⊗ φ`. -/
private lemma bv_kronecker_one_mulVec_tensor {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (ψ : α → ℂ) (φ : β → ℂ) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ bvTensor ψ φ = bvTensor (A *ᵥ ψ) φ := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, bvTensor,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq, mul_assoc]

/-- The full standard circuit `(H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1)` applied to `|0…0⟩|−⟩`. -/
noncomputable def bvStandardOutput {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 → ℂ :=
  (bvHadamard n ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ (bvStandardOracle f *ᵥ
    ((bvHadamard n ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ bvTensor (bvKet 0) bvMinus))

/-- **Bernstein–Vazirani (standard oracle with `|−⟩` ancilla).** The output is `|s⟩ ⊗ |−⟩`. -/
theorem bernsteinVazirani_standard {n : ℕ} (s : Fin n → ZMod 2) :
    bvStandardOutput (fun x => s ⬝ᵥ x) = bvTensor (bvKet s) bvMinus := by
  rw [bvStandardOutput, bv_kronecker_one_mulVec_tensor, bvStandardOracle_kickback,
    bv_kronecker_one_mulVec_tensor, ← bernsteinVazirani_phase s, bvOutput]

/-- Measuring the first `n` qubits of the standard circuit gives `y` with probability
`[y = s]` (marginal over the ancilla). -/
theorem bernsteinVazirani_standard_prob {n : ℕ} (s y : Fin n → ZMod 2) :
    ∑ b : ZMod 2, Complex.normSq (bvStandardOutput (fun x => s ⬝ᵥ x) (y, b))
      = if y = s then 1 else 0 := by
  rw [bernsteinVazirani_standard]
  have hMinus : ∑ b : ZMod 2, Complex.normSq (bvMinus b) = 1 := by
    have h2 : Complex.normSq ((Real.sqrt 2 : ℂ)) = 2 := by
      rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    simp only [bvMinus, Complex.normSq_div, h2]
    change ∑ b : Fin 2, Complex.normSq (bvSign b) / 2 = 1
    rw [Fin.sum_univ_two]
    change Complex.normSq (bvSign 0) / 2 + Complex.normSq (bvSign 1) / 2 = 1
    rw [bvSign_zero, bvSign_one]
    simp
    norm_num
  by_cases h : y = s
  · subst h
    simp only [bvTensor, bvKet, Pi.single_eq_same, one_mul]
    exact hMinus
  · simp [bvTensor, bvKet, h]

end Coelestis.QuantumInformation
