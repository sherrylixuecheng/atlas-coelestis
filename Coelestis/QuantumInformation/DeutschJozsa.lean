import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QI-20 · Deutsch–Jozsa algorithm (proof)

**Theory.** Deutsch and Jozsa: a function `f : {0,1}ⁿ → {0,1}` is promised to be either constant
or balanced (exactly half of the `2ⁿ` inputs give `1`). Prepare `n + 1` qubits in `|0…0⟩|1⟩`,
apply a Hadamard gate to every qubit, query the oracle `U_f |x, b⟩ = |x, b ⊕ f x⟩` once, apply
Hadamard gates to the first `n` qubits and measure them. Because the ancilla is in
`|−⟩ = (|0⟩ − |1⟩)/√2`, the oracle acts as the phase oracle `|x⟩ ↦ (−1)^{f x} |x⟩` (phase
kickback), and the final state is `∑_y A(y) |y⟩ ⊗ |−⟩` with
`A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}`. The amplitude of `|0…0⟩` is `2⁻ⁿ ∑_x (−1)^{f x}`, of modulus `1`
for constant `f` and `0` for balanced `f`. So the outcome is all zeros with probability `1` if
`f` is constant and with probability `0` if `f` is balanced: one query decides with certainty.

**Setting and conventions.** Version: the standard circuit
`(H^{⊗n} ⊗ I) · U_f · (H^{⊗n} ⊗ H)` on `|0…0⟩|1⟩`, ideal gates, ideal projective measurement in
the computational basis. Bit strings are `DJBits n = Fin n → Fin 2`; `x·y = ∑ᵢ xᵢ yᵢ` (only its
parity enters). States of the `n + 1` qubits are vectors `DJBits n × Fin 2 → ℂ`, the first
component being the `n`-qubit register and the second the ancilla; gates are matrices acting by
`mulVec`, and `A ⊗ B` is Mathlib's Kronecker product `A ⊗ₖ B`. The single-qubit Hadamard has
entries `H a b = (−1)^{ab}/√2`; `H^{⊗n}` is defined by its entries `(−1)^{x·y}/√2ⁿ`, and it is
proved to equal the entrywise `n`-fold product of single-qubit Hadamards and to be unitary. The
oracle `U_f` is the permutation matrix of `(x, b) ↦ (x, b + f x)` (addition in `Fin 2` is XOR);
it is queried exactly once in the circuit. The probability that the register reads `0…0` is the
Born marginal `∑_b |ψ(0…0, b)|²`; the final state is shown to be normalized. Constant means
`∃ c, ∀ x, f x = c`; balanced means `2 · #{x | f x = 1} = 2ⁿ`. Physical assumptions (the promise)
are explicit hypotheses.

**Not covered here.** Classical lower bounds (a deterministic classical algorithm needs
`2^{n−1} + 1` queries in the worst case) and bounded-error classical algorithms; noisy gates; the
original 1992 two-query version of the circuit; functions violating the promise (for those
`djProbZeros_eq` still gives the all-zeros probability `|2⁻ⁿ ∑_x (−1)^{f x}|²`, but nothing is
decided).

**Proof sketch.** `H^{⊗n}` factorizes entrywise, so `H^{⊗n} H^{⊗n} = 1` reduces to the single-qubit
`H H = 1` through `∏ᵢ ∑_b = ∑_y ∏ᵢ`; it is real symmetric, hence unitary. `U_f` is a real symmetric
involution, hence unitary. Computing the three layers on `|0…0⟩|1⟩` gives
`2^{−n/2} ∑_x |x⟩|−⟩`, then `2^{−n/2} ∑_x (−1)^{f x}|x⟩|−⟩` (kickback, since
`|−⟩` at `b + a` is `(−1)^a |−⟩` at `b`), then `∑_y A(y)|y⟩|−⟩`. With `|−⟩` normalized the all-zeros
probability is `|A(0)|²`; writing `(−1)^{f x} = 1 − 2[f x = 1]` gives
`∑_x (−1)^{f x} = 2ⁿ − 2#{f = 1}`.

Catalogue id QI-20 (propositions QI-20.1–QI-20.11).
-/

namespace Coelestis.QuantumInformation

open Matrix Complex
open scoped Kronecker ComplexConjugate

/-- Bit strings of length `n`: computational-basis labels of `n` qubits. -/
abbrev DJBits (n : ℕ) := Fin n → Fin 2

/-- The bitwise dot product `x·y = ∑ᵢ xᵢ yᵢ` (as a natural number; only its parity is used). -/
def djDot {n : ℕ} (x y : DJBits n) : ℕ := ∑ i, (x i : ℕ) * (y i : ℕ)

/-- The single-qubit Hadamard gate `H = [[1, 1], [1, −1]]/√2`, entries `(−1)^{ab}/√2`. -/
noncomputable def djH : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (-1) ^ ((a : ℕ) * (b : ℕ)) / (Real.sqrt 2 : ℂ)

/-- The `n`-qubit Hadamard transform `H^{⊗n}`, entries `(−1)^{x·y}/√2ⁿ`. -/
noncomputable def djHadamard (n : ℕ) : Matrix (DJBits n) (DJBits n) ℂ :=
  fun x y => (-1) ^ djDot x y / (Real.sqrt 2 : ℂ) ^ n

/-- The oracle `U_f |x, b⟩ = |x, b ⊕ f x⟩` on `n + 1` qubits, as a permutation matrix: the entry
`⟨p|U_f|q⟩` is `1` iff `q = (p.1, p.2 + f p.1)`, equivalently `p = (q.1, q.2 + f q.1)`. -/
def djOracle {n : ℕ} (f : DJBits n → Fin 2) :
    Matrix (DJBits n × Fin 2) (DJBits n × Fin 2) ℂ :=
  fun p q => if q.1 = p.1 ∧ q.2 = p.2 + f p.1 then 1 else 0

/-- The initial state `|0…0⟩|1⟩`. -/
def djInit (n : ℕ) : DJBits n × Fin 2 → ℂ :=
  fun p => if p.1 = 0 ∧ p.2 = 1 then 1 else 0

/-- The output state of the Deutsch–Jozsa circuit `(H^{⊗n} ⊗ I) U_f (H^{⊗n} ⊗ H) |0…0⟩|1⟩`,
with a single oracle query. -/
noncomputable def djFinalState {n : ℕ} (f : DJBits n → Fin 2) : DJBits n × Fin 2 → ℂ :=
  (djHadamard n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
    (djOracle f *ᵥ ((djHadamard n ⊗ₖ djH) *ᵥ djInit n))

/-- The ancilla state `|−⟩ = (|0⟩ − |1⟩)/√2 = H|1⟩`. -/
noncomputable def djMinus : Fin 2 → ℂ := fun b => (-1) ^ (b : ℕ) / (Real.sqrt 2 : ℂ)

/-- The register amplitude `A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}` of the output state. -/
noncomputable def djAmp {n : ℕ} (f : DJBits n → Fin 2) (y : DJBits n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x, (-1) ^ ((f x : ℕ) + djDot x y)

/-- Born probability that measuring the first `n` qubits of the output gives `0…0`
(marginal over the ancilla). -/
noncomputable def djProbZeros {n : ℕ} (f : DJBits n → Fin 2) : ℝ :=
  ∑ b : Fin 2, ‖djFinalState f (0, b)‖ ^ 2

/-- `f` is constant. -/
def djConstant {n : ℕ} (f : DJBits n → Fin 2) : Prop := ∃ c, ∀ x, f x = c

/-- `f` is balanced: exactly half of the `2ⁿ` inputs give `1`. -/
def djBalanced {n : ℕ} (f : DJBits n → Fin 2) : Prop :=
  2 * (Finset.univ.filter fun x => f x = 1).card = 2 ^ n

private lemma dj_sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- QI-20.1. `H^{⊗n}` is the `n`-fold tensor power of the single-qubit Hadamard:
`⟨x|H^{⊗n}|y⟩ = ∏ᵢ ⟨xᵢ|H|yᵢ⟩`. -/
theorem djHadamard_apply_eq_prod {n : ℕ} (x y : DJBits n) :
    djHadamard n x y = ∏ i, djH (x i) (y i) := by
  simp only [djHadamard, djH, djDot, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- `H H = 1`. -/
theorem djH_mul_self : djH * djH = 1 := by
  ext a b
  have h := dj_sqrt2_sq
  fin_cases a <;> fin_cases b <;>
    simp [djH, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    field_simp <;> norm_num [h]

/-- `H^{⊗n} H^{⊗n} = 1`. -/
theorem djHadamard_mul_self (n : ℕ) : djHadamard n * djHadamard n = 1 := by
  ext x z
  rw [Matrix.mul_apply]
  simp_rw [djHadamard_apply_eq_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => djH (x i) b * djH b (z i))]
  simp_rw [← Matrix.mul_apply, djH_mul_self, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxz
    simp only [hxz, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma djH_conjTranspose : djHᴴ = djH := by
  ext a b
  have hc : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := conj_ofReal _
  simp [djH, Matrix.conjTranspose_apply, mul_comm, hc]

lemma djHadamard_conjTranspose (n : ℕ) : (djHadamard n)ᴴ = djHadamard n := by
  ext x y
  have hc : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := conj_ofReal _
  simp [djHadamard, djDot, Matrix.conjTranspose_apply, mul_comm, hc]

/-- QI-20.2. `H^{⊗n}` is unitary. -/
theorem djHadamard_mem_unitaryGroup (n : ℕ) :
    djHadamard n ∈ Matrix.unitaryGroup (DJBits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, djHadamard_conjTranspose,
    djHadamard_mul_self]


private lemma dj_fin2_eq_add_iff (a b c : Fin 2) : b = c + a ↔ c = b + a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- QI-20.3. The oracle acts on basis states as `U_f |x, b⟩ = |x, b ⊕ f x⟩`. -/
theorem djOracle_mulVec_basis {n : ℕ} (f : DJBits n → Fin 2) (x : DJBits n) (b : Fin 2) :
    djOracle f *ᵥ Pi.single (x, b) 1 = Pi.single (x, b + f x) 1 := by
  funext p
  obtain ⟨y, c⟩ := p
  simp only [Matrix.mulVec, dotProduct, djOracle, Pi.single_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hxy : x = y
  · subst hxy
    simp [dj_fin2_eq_add_iff]
  · simp [hxy, Ne.symm hxy]

private lemma dj_fin2_add_self (a : Fin 2) : a + a = 0 := by fin_cases a <;> decide

/-- `U_f` is an involution. -/
theorem djOracle_mul_self {n : ℕ} (f : DJBits n → Fin 2) : djOracle f * djOracle f = 1 := by
  ext p q
  obtain ⟨x, b⟩ := p
  obtain ⟨y, c⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x, b + f x)]
  · simp only [djOracle, Matrix.one_apply, Prod.mk.injEq, add_assoc, dj_fin2_add_self, add_zero,
      true_and, ite_true, one_mul]
    by_cases hxy : y = x
    · subst hxy; simp [eq_comm]
    · simp [hxy, Ne.symm hxy]
  · rintro ⟨r, d⟩ hr
    simp only [djOracle, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (Prod.ext h2.1 h2.2) hr


/-- `(U_f v)(x, b) = v(x, b ⊕ f x)`. -/
theorem djOracle_mulVec_apply {n : ℕ} (f : DJBits n → Fin 2) (v : DJBits n × Fin 2 → ℂ)
    (x : DJBits n) (b : Fin 2) : (djOracle f *ᵥ v) (x, b) = v (x, b + f x) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (x, b + f x)]
  · simp [djOracle]
  · rintro ⟨y, c⟩ hyc
    simp only [djOracle, ite_mul, one_mul, zero_mul]
    rw [ite_eq_right_iff]
    intro h; exact absurd (Prod.ext h.1 h.2) hyc

lemma djOracle_conjTranspose {n : ℕ} (f : DJBits n → Fin 2) : (djOracle f)ᴴ = djOracle f := by
  ext p q
  obtain ⟨x, b⟩ := p
  obtain ⟨y, c⟩ := q
  simp only [Matrix.conjTranspose_apply, djOracle]
  by_cases hxy : x = y
  · subst hxy; simp [dj_fin2_eq_add_iff]
  · simp [hxy, Ne.symm hxy]

/-- QI-20.4. The oracle `U_f` is unitary. -/
theorem djOracle_mem_unitaryGroup {n : ℕ} (f : DJBits n → Fin 2) :
    djOracle f ∈ Matrix.unitaryGroup (DJBits n × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, djOracle_conjTranspose,
    djOracle_mul_self]

lemma djMinus_add (a b : Fin 2) : djMinus (b + a) = (-1) ^ (a : ℕ) * djMinus b := by
  fin_cases a <;> fin_cases b <;> simp [djMinus, neg_div]

/-- QI-20.5. Phase kickback: on states `φ ⊗ |−⟩` the oracle acts as the phase oracle
`|x⟩ ↦ (−1)^{f x} |x⟩` on the register, leaving the ancilla in `|−⟩`. -/
theorem djOracle_phaseKickback {n : ℕ} (f : DJBits n → Fin 2) (φ : DJBits n → ℂ) :
    djOracle f *ᵥ (fun p => φ p.1 * djMinus p.2) =
      fun p => (-1) ^ (f p.1 : ℕ) * (φ p.1 * djMinus p.2) := by
  funext p
  obtain ⟨x, b⟩ := p
  rw [djOracle_mulVec_apply, djMinus_add]
  ring

lemma djDot_comm {n : ℕ} (x y : DJBits n) : djDot x y = djDot y x := by
  simp [djDot, mul_comm]

@[simp] lemma djDot_zero_right {n : ℕ} (x : DJBits n) : djDot x 0 = 0 := by simp [djDot]

/-- QI-20.6. The output state of the circuit is `∑_y A(y) |y⟩ ⊗ |−⟩` with
`A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}`. -/
theorem djFinalState_eq {n : ℕ} (f : DJBits n → Fin 2) :
    djFinalState f = fun p => djAmp f p.1 * djMinus p.2 := by
  have h1 : (djHadamard n ⊗ₖ djH) *ᵥ djInit n =
      fun p => ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * djMinus p.2 := by
    funext p
    obtain ⟨x, b⟩ := p
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single ((0 : DJBits n), (1 : Fin 2))]
    · simp [djInit, djHadamard, djH, djMinus, div_eq_mul_inv]
    · rintro ⟨y, c⟩ hyc
      have : ¬ (y = 0 ∧ c = 1) := fun h => hyc (Prod.ext h.1 h.2)
      simp [djInit, this]
  have h2 := djOracle_phaseKickback f (fun _ => ((Real.sqrt 2 : ℂ) ^ n)⁻¹)
  rw [djFinalState, h1, h2]
  funext p
  obtain ⟨y, b⟩ := p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [djAmp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← mul_pow, ← sq, dj_sqrt2_sq]
  rw [djHadamard, djDot_comm y x, pow_add, ← hs]
  ring


lemma dj_sum_norm_sq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ p, ‖(U *ᵥ v) p‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
  have key : ∀ w : ι → ℂ, ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    rw [dotProduct, ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ofReal_pow]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.one_mulVec]

lemma dj_kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (hB : B ∈ Matrix.unitaryGroup κ ℂ) : A ⊗ₖ B ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA hB ⊢
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hA, hB, one_kronecker_one]

lemma djH_mem_unitaryGroup : djH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, djH_conjTranspose, djH_mul_self]

/-- QI-20.7. The output state is normalized: `∑_p |ψ(p)|² = 1`. -/
theorem djFinalState_norm {n : ℕ} (f : DJBits n → Fin 2) :
    ∑ p, ‖djFinalState f p‖ ^ 2 = 1 := by
  rw [djFinalState,
    dj_sum_norm_sq_mulVec _ (dj_kronecker_mem_unitaryGroup (djHadamard_mem_unitaryGroup n)
      (Submonoid.one_mem _)),
    dj_sum_norm_sq_mulVec _ (djOracle_mem_unitaryGroup f),
    dj_sum_norm_sq_mulVec _ (dj_kronecker_mem_unitaryGroup (djHadamard_mem_unitaryGroup n)
      djH_mem_unitaryGroup),
    Fintype.sum_eq_single ((0 : DJBits n), (1 : Fin 2))]
  · simp [djInit]
  · rintro ⟨y, c⟩ hyc
    have : ¬ (y = 0 ∧ c = 1) := fun h => hyc (Prod.ext h.1 h.2)
    simp [djInit, this]

/-- QI-20.8. The probability of reading `0…0` on the register is
`|2⁻ⁿ ∑_x (−1)^{f x}|²` (for any `f`). -/
theorem djProbZeros_eq {n : ℕ} (f : DJBits n → Fin 2) :
    djProbZeros f = ‖((2 : ℂ) ^ n)⁻¹ * ∑ x, (-1 : ℂ) ^ (f x : ℕ)‖ ^ 2 := by
  have hm : ∀ b : Fin 2, ‖djMinus b‖ ^ 2 = 1 / 2 := by
    intro b
    rw [djMinus, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [djProbZeros, djFinalState_eq]
  simp only [norm_mul, mul_pow, hm, Fin.sum_univ_two, djAmp, djDot_zero_right, add_zero]
  ring

/-- QI-20.9. If `f` is constant, the register reads `0…0` with probability `1`. -/
theorem djProbZeros_of_constant {n : ℕ} (f : DJBits n → Fin 2) (hConst : djConstant f) :
    djProbZeros f = 1 := by
  obtain ⟨c, hc⟩ := hConst
  rw [djProbZeros_eq]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_pow]

/-- QI-20.10. If `f` is balanced, the register reads `0…0` with probability `0`. -/
theorem djProbZeros_of_balanced {n : ℕ} (f : DJBits n → Fin 2) (hBal : djBalanced f) :
    djProbZeros f = 0 := by
  have hterm : ∀ x, (-1 : ℂ) ^ (f x : ℕ) = 1 - 2 * (if f x = 1 then 1 else 0) := by
    intro x
    rcases Fin.exists_fin_two.1 ⟨f x, rfl⟩ with h | h <;> simp [h]; norm_num
  have hsum : ∑ x, (-1 : ℂ) ^ (f x : ℕ) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hc : (2 : ℂ) * ((Finset.univ.filter fun x => f x = 1).card : ℂ) = 2 ^ n := by
      exact_mod_cast hBal
    rw [hc]; push_cast; ring
  rw [djProbZeros_eq, hsum]
  simp

/-- No `f` is both constant and balanced. -/
theorem dj_not_constant_and_balanced {n : ℕ} (f : DJBits n → Fin 2) :
    ¬ (djConstant f ∧ djBalanced f) := by
  rintro ⟨⟨c, hc⟩, hBal⟩
  have hpos : 0 < 2 ^ n := pow_pos two_pos n
  unfold djBalanced at hBal
  simp only [hc] at hBal
  fin_cases c
  · simp at hBal; omega
  · simp at hBal

/-- QI-20.11. Deutsch–Jozsa: under the promise that `f` is constant or balanced, one query
decides which: the all-zeros probability is `1` iff `f` is constant and `0` iff `f` is
balanced. -/
theorem deutschJozsa_decides {n : ℕ} (f : DJBits n → Fin 2)
    (hPromise : djConstant f ∨ djBalanced f) :
    (djProbZeros f = 1 ↔ djConstant f) ∧ (djProbZeros f = 0 ↔ djBalanced f) := by
  rcases hPromise with hConst | hBal
  · have hNot : ¬ djBalanced f := fun hBal => dj_not_constant_and_balanced f ⟨hConst, hBal⟩
    rw [djProbZeros_of_constant f hConst]
    exact ⟨iff_of_true rfl hConst, iff_of_false one_ne_zero hNot⟩
  · have hNot : ¬ djConstant f := fun hConst => dj_not_constant_and_balanced f ⟨hConst, hBal⟩
    rw [djProbZeros_of_balanced f hBal]
    exact ⟨iff_of_false zero_ne_one hNot, iff_of_true rfl hBal⟩

end Coelestis.QuantumInformation
