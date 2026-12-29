import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoelestisShared.QuantumBits

/-!
# QI-22 · Simon's algorithm (proof)

**Theory.** Simon's problem: an oracle computes `f : {0,1}ⁿ → β` with the promise that
`f x = f x'` iff `x' = x` or `x' = x ⊕ s` for an unknown `s`. One round of Simon's circuit (a
single oracle query) outputs a string `y`; for `s ≠ 0` the output is uniformly distributed over
the `2^{n−1}` strings with `s · y = 0`. Classical post-processing then recovers `s`: once
`n − 1` linearly independent outcomes have been collected, `s` is the unique nonzero solution of
the linear system `yᵢ · t = 0` over `GF(2)`.

**Setting.** Bit strings are `Fin n → ZMod 2` (so `⊕` is `+`), with Mathlib's `dotProduct`.
The input register has basis `Fin n → ZMod 2`; the output register has basis a finite additive
group `β` (the standard choice is `β = Fin m → ZMod 2`, with `+` the bitwise XOR). States are
vectors `(Fin n → ZMod 2) × β → ℂ` and gates are matrices over that index type. The
Walsh–Hadamard gate `H^⊗n` is defined by its entries `(−1)^{x·y}/√2ⁿ`; the oracle is the
permutation matrix `U_f |x⟩|b⟩ = |x⟩|b + f x⟩`. One round is
`ψ = (H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1) |0…0⟩|0⟩`, and the probability of reading `y` on the input
register is the marginal `∑_b |ψ(y, b)|²` (ideal projective measurement). The promise
`f x = f x' ↔ x' = x ∨ x' = x + s` and `s ≠ 0` are explicit hypotheses.

**Results.**
* `simon_sum_sign_dotProduct`: `∑ₓ (−1)^{t·x} = 2ⁿ [t = 0]`.
* `simonHadamard_mul_self`, `simonHadamard_mem_unitaryGroup`, `simonOracle_ket`,
  `simonOracle_mem_unitaryGroup`: the gates are unitary and `U_f` acts as stated on basis states.
* `simonOutput_apply`: for any `f`, `ψ(y, b) = 2⁻ⁿ ∑_{x : f x = b} (−1)^{y·x}`.
* `simonProb_eq`: for any `f`, `Prob(y) = 4⁻ⁿ ∑_{x,x'} [f x = f x'] (−1)^{y·(x+x')}`.
* `simonProb_of_promise`: under the promise with `s ≠ 0`,
  `Prob(y) = 2^{−(n−1)}` if `s · y = 0` and `0` otherwise.
* `simonProb_of_injective`: for injective `f` (the case `s = 0`), `Prob(y) = 2⁻ⁿ` for all `y`.
* `simon_card_orthogonal`, `simonProb_sum_of_promise`: for `s ≠ 0` exactly `2^{n−1}` strings
  satisfy `s · y = 0`, so the distribution is the uniform one on them and sums to `1`.
* `simon_recovery`: if `y₁, …, y_{n−1}` are linearly independent over `ZMod 2` and orthogonal to
  `s ≠ 0`, then `(∀ i, yᵢ · t = 0) ↔ t = 0 ∨ t = s`.

**Not covered.** The classical exponential query lower bound; the probabilistic bound on the
number of rounds needed to collect `n − 1` independent outcomes (the "O(n) queries" estimate,
including independence of repeated rounds); the Gaussian-elimination algorithm itself (only the
uniqueness of the solution is proved); noise and non-ideal measurement.

**Proof sketch.** Tracking basis states, `(H ⊗ 1)|0,0⟩ = 2^{−n/2} ∑ₓ |x, 0⟩`, the oracle maps it
to `2^{−n/2} ∑ₓ |x, f x⟩`, and the final `H ⊗ 1` gives the amplitude formula. Expanding
`∑_b |ψ(y,b)|²` gives the double sum over pairs `x, x'` with `f x = f x'`. Under the promise
these pairs are `x' = x` and `x' = x + s` (distinct as `s ≠ 0`), so the sum is
`2ⁿ (1 + (−1)^{s·y})`. The count of orthogonal strings follows from character orthogonality.
For recovery, the matrix with rows `yᵢ` has rank `n − 1`; by rank–nullity its kernel, which is
the set of strings orthogonal to every `yᵢ`, is one-dimensional over `ZMod 2` and contains
`s ≠ 0`, so it is `{0, s}`.

Catalogue: QI-22.
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Kronecker

/-- The sign `(−1)^b` of a bit `b ∈ ZMod 2`. -/
def simonSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- The same sign `(−1)^b` as a real number, used to state outcome probabilities. -/
def simonRSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

/-- Computational-basis vector `|p⟩`. -/
def simonKet {ι : Type*} [DecidableEq ι] (p : ι) : ι → ℂ := Pi.single p 1

/-- The Walsh–Hadamard gate `H^⊗n` on the input register, with entries `(−1)^{x·y} / √2ⁿ`. -/
noncomputable def simonHadamard (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun x y => simonSign (x ⬝ᵥ y) / ((Real.sqrt 2 : ℂ)) ^ n

/-- The oracle `U_f |x⟩|b⟩ = |x⟩|b + f x⟩` on the input register `(ZMod 2)ⁿ` and an output
register with basis indexed by a finite additive group `β` (for example `Fin m → ZMod 2`, where
`+` is bitwise XOR). It is the permutation matrix of `(x, b) ↦ (x, b + f x)`. -/
def simonOracle {n : ℕ} {β : Type*} [AddCommGroup β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) :
    Matrix ((Fin n → ZMod 2) × β) ((Fin n → ZMod 2) × β) ℂ :=
  Matrix.of fun p q => if p = (q.1, q.2 + f q.1) then 1 else 0

/-- One round of Simon's circuit: `(H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1) |0…0⟩|0⟩`. -/
noncomputable def simonOutput {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) : (Fin n → ZMod 2) × β → ℂ :=
  (simonHadamard n ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ (simonOracle f *ᵥ
    ((simonHadamard n ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ simonKet ((0 : Fin n → ZMod 2), (0 : β))))

/-- Probability that measuring the input register after one round gives `y`
(marginal over the output register): `∑_b |⟨y, b|ψ⟩|²`. -/
noncomputable def simonProb {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) : ℝ :=
  ∑ b : β, Complex.normSq (simonOutput f (y, b))

/-! ### Elementary facts about bits -/

private lemma simonSign_eq_ofReal (b : ZMod 2) : simonSign b = (simonRSign b : ℂ) := by
  unfold simonSign simonRSign; split_ifs <;> simp

private lemma simonSign_add (a b : ZMod 2) : simonSign (a + b) = simonSign a * simonSign b := by
  rcases CoelestisShared.QuantumBits.zmod2_cases a with rfl | rfl <;> rcases CoelestisShared.QuantumBits.zmod2_cases b with rfl | rfl <;>
    simp [simonSign, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma simonRSign_add (a b : ZMod 2) :
    simonRSign (a + b) = simonRSign a * simonRSign b := by
  rcases CoelestisShared.QuantumBits.zmod2_cases a with rfl | rfl <;> rcases CoelestisShared.QuantumBits.zmod2_cases b with rfl | rfl <;>
    simp [simonRSign, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma star_simonSign (a : ZMod 2) : star (simonSign a) = simonSign a := by
  rcases CoelestisShared.QuantumBits.zmod2_cases a with rfl | rfl <;> simp [simonSign]

private lemma simonSign_zero : simonSign 0 = 1 := by simp [simonSign]

private lemma simonSign_one : simonSign 1 = -1 := by simp [simonSign]

/-- Character orthogonality on `(ZMod 2)ⁿ`: `∑ₓ (−1)^{t·x} = 2ⁿ` if `t = 0` and `0` otherwise. -/
theorem simon_sum_sign_dotProduct {n : ℕ} (t : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, simonSign (t ⬝ᵥ x) = if t = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with ht
  · subst ht
    simp [simonSign_zero]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (funext h)
    have hti : t i = 1 := (CoelestisShared.QuantumBits.zmod2_cases (t i)).resolve_left hi
    have hEquiv := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))
      (fun x => simonSign (t ⬝ᵥ x))
    have hShift : ∑ x : Fin n → ZMod 2, simonSign (t ⬝ᵥ x)
        = -∑ x : Fin n → ZMod 2, simonSign (t ⬝ᵥ x) := by
      conv_lhs => rw [← hEquiv]
      simp only [Equiv.coe_addRight, dotProduct_add, simonSign_add, dotProduct_single, mul_one,
        hti, simonSign_one, mul_neg_one, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ x : Fin n → ZMod 2, simonSign (t ⬝ᵥ x) = 0 := by
      linear_combination hShift
    simpa using h2

/-! ### The gates are unitary -/

/-- `H^⊗n` is its own inverse. -/
theorem simonHadamard_mul_self (n : ℕ) : simonHadamard n * simonHadamard n = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hEq : ∀ y : Fin n → ZMod 2,
      simonHadamard n x y * simonHadamard n y z
        = ((2 : ℂ) ^ n)⁻¹ * simonSign ((x + z) ⬝ᵥ y) := by
    intro y
    simp only [simonHadamard, Matrix.of_apply]
    rw [add_dotProduct, simonSign_add, dotProduct_comm y z, ← CoelestisShared.QuantumBits.sqrt2_pow_sq n]
    have := CoelestisShared.QuantumBits.sqrt2_pow_ne_zero n
    field_simp
  rw [Finset.sum_congr rfl (fun y _ => hEq y), ← Finset.mul_sum, simon_sum_sign_dotProduct]
  by_cases h : x = z
  · subst h
    simp only [CoelestisShared.QuantumBits.bv_add_self x, ↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)
  · simp only [mt CoelestisShared.QuantumBits.bv_eq_of_add_eq_zero h, h, ↓reduceIte, mul_zero]

/-- `H^⊗n` is unitary. -/
theorem simonHadamard_mem_unitaryGroup (n : ℕ) :
    simonHadamard n ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hHerm : (simonHadamard n)ᴴ = simonHadamard n := by
    ext x y
    simp [simonHadamard, Matrix.conjTranspose_apply, star_simonSign, dotProduct_comm,
      Complex.conj_ofReal]
  change (simonHadamard n)ᴴ * simonHadamard n = 1
  rw [hHerm, simonHadamard_mul_self]

/-- The oracle acts on basis states by `|x, b⟩ ↦ |x, b + f x⟩`. -/
theorem simonOracle_ket {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (x : Fin n → ZMod 2) (b : β) :
    simonOracle f *ᵥ simonKet (x, b) = simonKet (x, b + f x) := by
  funext p
  simp only [simonOracle, simonKet, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The oracle `U_f` is unitary. -/
theorem simonOracle_mem_unitaryGroup {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) :
    simonOracle f ∈ Matrix.unitaryGroup ((Fin n → ZMod 2) × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (simonOracle f)ᴴ * simonOracle f = 1
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, simonOracle, Matrix.of_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk.injEq]
  by_cases h1 : p1 = q1
  · subst h1
    simp
  · simp [h1]

/-! ### The output amplitudes -/

private lemma simon_kron_one_mulVec_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (v : α × β → ℂ) (x : α) (b : β) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v) (x, b) = ∑ x', A x x' * v (x', b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [Finset.sum_ite_eq]

private lemma simonOracle_mulVec_apply {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (v : (Fin n → ZMod 2) × β → ℂ)
    (x : Fin n → ZMod 2) (b : β) :
    (simonOracle f *ᵥ v) (x, b) = v (x, b - f x) := by
  simp only [Matrix.mulVec, dotProduct, simonOracle, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (x, b - f x)]
  · simp
  · rintro ⟨q1, q2⟩ _ hq
    have hne : ¬((x, b) = (q1, q2 + f q1)) := by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hq (by simp)
    simp [hne]
  · simp

/-- **One round of Simon's circuit.** For any `f`, the output amplitude is
`⟨y, b|ψ⟩ = 2⁻ⁿ ∑_{x : f x = b} (−1)^{y·x}`. -/
theorem simonOutput_apply {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) (b : β) :
    simonOutput f (y, b)
      = ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, if f x = b then simonSign (y ⬝ᵥ x) else 0 := by
  rw [simonOutput, simon_kron_one_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [simonOracle_mulVec_apply, simon_kron_one_mulVec_apply]
  rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
  · have hfx : (b - f x = 0) ↔ f x = b := by rw [sub_eq_zero, eq_comm]
    simp only [simonKet, simonHadamard, Matrix.of_apply, dotProduct_zero, simonSign_zero,
      Pi.single_apply, Prod.mk.injEq, true_and, hfx]
    have h2 := CoelestisShared.QuantumBits.sqrt2_pow_sq n
    have hne := CoelestisShared.QuantumBits.sqrt2_pow_ne_zero n
    split_ifs
    · rw [← h2]; field_simp
    · simp
  · intro x' _ hx'
    simp [simonKet, hx']
  · simp

/-- Real form of the amplitude. -/
private lemma simonOutput_eq_ofReal {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) (b : β) :
    simonOutput f (y, b) = (((2 : ℝ) ^ n)⁻¹ *
      ∑ x : Fin n → ZMod 2, if f x = b then simonRSign (y ⬝ᵥ x) else 0 : ℝ) := by
  rw [simonOutput_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [simonSign_eq_ofReal]

/-- **Outcome probabilities for an arbitrary `f`.**
`Prob(y) = 4⁻ⁿ ∑_{x, x'} [f x = f x'] (−1)^{y·(x + x')}`. -/
theorem simonProb_eq {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) :
    simonProb f y = ((2 : ℝ) ^ n)⁻¹ ^ 2 * ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
      if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
  unfold simonProb
  simp_rw [simonOutput_eq_ofReal, Complex.normSq_ofReal]
  set c : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hS : ∀ b : β, (∑ x : Fin n → ZMod 2, if f x = b then simonRSign (y ⬝ᵥ x) else 0) *
      (∑ x' : Fin n → ZMod 2, if f x' = b then simonRSign (y ⬝ᵥ x') else 0)
      = ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
          if f x = b ∧ f x' = b then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
    intro b
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [dotProduct_add, simonRSign_add]
    by_cases hx : f x = b <;> by_cases hx' : f x' = b <;> simp [hx, hx']
  have hB : ∀ x x' : Fin n → ZMod 2, (∑ b : β,
      if f x = b ∧ f x' = b then simonRSign (y ⬝ᵥ (x + x')) else 0)
      = if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
    intro x x'
    by_cases h : f x = f x'
    · have hiff : ∀ b, (f x = b ∧ f x' = b) ↔ f x = b := fun b => by
        constructor
        · exact fun hb => hb.1
        · intro hb; exact ⟨hb, h ▸ hb⟩
      rw [Finset.sum_congr rfl fun b _ => by rw [if_congr (hiff b) rfl rfl], h]
      simp
    · have hfalse : ∀ b, ¬(f x = b ∧ f x' = b) := fun b hb => h (hb.1.trans hb.2.symm)
      simp [hfalse, h]
  calc ∑ b : β, (c * ∑ x : Fin n → ZMod 2, if f x = b then simonRSign (y ⬝ᵥ x) else 0) *
        (c * ∑ x : Fin n → ZMod 2, if f x = b then simonRSign (y ⬝ᵥ x) else 0)
      = c ^ 2 * ∑ b : β, ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
          if f x = b ∧ f x' = b then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hS b]; ring
    _ = c ^ 2 * ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2, ∑ b : β,
          if f x = b ∧ f x' = b then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by simp_rw [hB]

private lemma simon_card_univ (n : ℕ) :
    ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = 2 ^ n := by
  simp [Finset.card_univ, ZMod.card]

private lemma simon_succ_of_ne_zero {n : ℕ} {s : Fin n → ZMod 2} (hs : s ≠ 0) :
    ∃ m, n = m + 1 := by
  cases n with
  | zero => exact absurd (Subsingleton.elim s 0) hs
  | succ m => exact ⟨m, rfl⟩

/-- **Simon's promise, `s ≠ 0`.** If `f x = f x' ↔ x' = x ∨ x' = x + s` with `s ≠ 0`, one round
outputs `y` with probability `2^{−(n−1)}` when `s · y = 0` and `0` otherwise: the uniform
distribution on the orthogonal complement of `s`. -/
theorem simonProb_of_promise {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (hPromise : ∀ x x', f x = f x' ↔ x' = x ∨ x' = x + s) (y : Fin n → ZMod 2) :
    simonProb f y = if s ⬝ᵥ y = 0 then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
  rw [simonProb_eq]
  have hInner : ∀ x : Fin n → ZMod 2, (∑ x' : Fin n → ZMod 2,
      if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0) = 1 + simonRSign (s ⬝ᵥ y) := by
    intro x
    have hne : x ≠ x + s := by
      intro h
      apply hs
      have := congrArg (fun z => x + z) h
      simpa [← add_assoc, CoelestisShared.QuantumBits.bv_add_self] using this.symm
    have hsplit : ∀ x' : Fin n → ZMod 2,
        (if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0)
          = (if x' = x then simonRSign (y ⬝ᵥ (x + x')) else 0)
            + (if x' = x + s then simonRSign (y ⬝ᵥ (x + x')) else 0) := by
      intro x'
      simp only [hPromise]
      by_cases h1 : x' = x
      · subst h1
        simp only [hne, or_false, ↓reduceIte, add_zero]
      · by_cases h2 : x' = x + s
        · simp only [h1, false_or, ↓reduceIte, zero_add]
        · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun x' _ => hsplit x', Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, CoelestisShared.QuantumBits.bv_add_self, dotProduct_zero, ← add_assoc,
      zero_add, dotProduct_comm y s]
    simp [simonRSign]
  rw [Finset.sum_congr rfl fun x _ => hInner x, Finset.sum_const, nsmul_eq_mul,
    simon_card_univ]
  obtain ⟨m, rfl⟩ := simon_succ_of_ne_zero hs
  simp only [Nat.add_sub_cancel]
  by_cases hsy : s ⬝ᵥ y = 0
  · simp only [hsy, ite_true, simonRSign]
    field_simp
    ring
  · have h1 : s ⬝ᵥ y = 1 := (CoelestisShared.QuantumBits.zmod2_cases _).resolve_left hsy
    simp [h1, simonRSign]

/-- **Injective `f` (the case `s = 0`).** Every outcome has probability `2⁻ⁿ`. -/
theorem simonProb_of_injective {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (hInj : Function.Injective f)
    (y : Fin n → ZMod 2) :
    simonProb f y = ((2 : ℝ) ^ n)⁻¹ := by
  rw [simonProb_eq]
  have hInner : ∀ x : Fin n → ZMod 2, (∑ x' : Fin n → ZMod 2,
      if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0) = 1 := by
    intro x
    have hiff : ∀ x', f x = f x' ↔ x = x' := fun x' => hInj.eq_iff
    simp only [hiff]
    rw [Finset.sum_ite_eq]
    simp [CoelestisShared.QuantumBits.bv_add_self, simonRSign]
  rw [Finset.sum_congr rfl fun x _ => hInner x, Finset.sum_const, nsmul_eq_mul,
    simon_card_univ]
  field_simp

/-- For `s ≠ 0` exactly `2^{n−1}` strings `y` satisfy `s · y = 0`. -/
theorem simon_card_orthogonal {n : ℕ} (s : Fin n → ZMod 2) (hs : s ≠ 0) :
    (Finset.univ.filter fun y : Fin n → ZMod 2 => s ⬝ᵥ y = 0).card = 2 ^ (n - 1) := by
  have hChar := simon_sum_sign_dotProduct s
  simp only [hs, ↓reduceIte] at hChar
  have hSum : ∑ y : Fin n → ZMod 2, (1 + simonSign (s ⬝ᵥ y))
      = ∑ y : Fin n → ZMod 2, if s ⬝ᵥ y = 0 then (2 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : s ⬝ᵥ y = 0
    · simp [h, simonSign_zero]; norm_num
    · have h1 : s ⬝ᵥ y = 1 := (CoelestisShared.QuantumBits.zmod2_cases _).resolve_left h
      simp [h1, simonSign_one]
  rw [Finset.sum_add_distrib, hChar, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at hSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one, add_zero] at hSum
  obtain ⟨m, rfl⟩ := simon_succ_of_ne_zero hs
  simp only [Nat.add_sub_cancel]
  have h2 : ((Finset.univ.filter fun y : Fin (m + 1) → ZMod 2 => s ⬝ᵥ y = 0).card : ℂ)
      = ((2 ^ m : ℕ) : ℂ) := by
    push_cast at hSum ⊢
    have : (2 : ℂ) ≠ 0 := two_ne_zero
    linear_combination (-1 / 2 : ℂ) * hSum
  exact_mod_cast h2

/-- Under Simon's promise with `s ≠ 0` the outcome probabilities sum to `1`. -/
theorem simonProb_sum_of_promise {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (hPromise : ∀ x x', f x = f x' ↔ x' = x ∨ x' = x + s) :
    ∑ y : Fin n → ZMod 2, simonProb f y = 1 := by
  simp only [simonProb_of_promise f s hs hPromise]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    simon_card_orthogonal s hs]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-! ### Classical post-processing -/

/-- **Recovery of `s`.** If `y₁, …, y_{n−1}` are linearly independent over `ZMod 2` and all
orthogonal to `s ≠ 0`, then the strings orthogonal to every `yᵢ` are exactly `0` and `s`; so
`s` is the unique nonzero solution of the linear system `yᵢ · t = 0`. -/
theorem simon_recovery {n : ℕ} (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (ys : Fin (n - 1) → Fin n → ZMod 2) (hInd : LinearIndependent (ZMod 2) ys)
    (hOrth : ∀ i, ys i ⬝ᵥ s = 0) (t : Fin n → ZMod 2) :
    (∀ i, ys i ⬝ᵥ t = 0) ↔ t = 0 ∨ t = s := by
  set M : Matrix (Fin (n - 1)) (Fin n) (ZMod 2) := Matrix.of ys
  have hker : ∀ v : Fin n → ZMod 2, v ∈ LinearMap.ker M.mulVecLin ↔ ∀ i, ys i ⬝ᵥ v = 0 := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    rfl
  have hRank : M.rank = n - 1 := by
    rw [← Matrix.finrank_span_range_row]
    have : Set.range M.row = Set.range ys := rfl
    rw [this, finrank_span_eq_card hInd, Fintype.card_fin]
  have hDim : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 1 := by
    have hRN := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hr : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = n - 1 := by
      rw [Matrix.finrank_range_mulVecLin, hRank]
    rw [hr, Module.finrank_fin_fun] at hRN
    obtain ⟨m, rfl⟩ := simon_succ_of_ne_zero hs
    omega
  have hsKer : s ∈ LinearMap.ker M.mulVecLin := (hker s).mpr hOrth
  have hsne : (⟨s, hsKer⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := by
    intro h; exact hs (congrArg Subtype.val h)
  constructor
  · intro ht
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hsne).mp hDim ⟨t, (hker t).mpr ht⟩
    have hc' : c • s = t := congrArg Subtype.val hc
    rcases CoelestisShared.QuantumBits.zmod2_cases c with rfl | rfl
    · left; rw [← hc', zero_smul]
    · right; rw [← hc', one_smul]
  · rintro (rfl | rfl)
    · intro i; simp
    · exact hOrth

-- BEGIN QI-22 restore (Claude Opus 5.5 medium, 2026-12-25): round-count bound
/-- For `s, t` nonzero and distinct, `4 · #{y | s·y = 0 ∧ t·y = 0} = 2ⁿ`. -/
private lemma simon_card_two_orthogonal {n : ℕ} (s t : Fin n → ZMod 2) (hs : s ≠ 0)
    (ht : t ≠ 0) (hst : t ≠ s) :
    4 * ((Finset.univ.filter fun y : Fin n → ZMod 2 => s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0).card : ℂ)
      = 2 ^ n := by
  have hPt : ∀ y : Fin n → ZMod 2, (1 + simonSign (s ⬝ᵥ y)) * (1 + simonSign (t ⬝ᵥ y))
      = if s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0 then (4 : ℂ) else 0 := by
    intro y
    rcases CoelestisShared.QuantumBits.zmod2_cases (s ⬝ᵥ y) with h1 | h1 <;>
      rcases CoelestisShared.QuantumBits.zmod2_cases (t ⬝ᵥ y) with h2 | h2 <;>
      simp [h1, h2, simonSign_zero, simonSign_one] <;> norm_num
  have hExp : ∀ y : Fin n → ZMod 2, (1 + simonSign (s ⬝ᵥ y)) * (1 + simonSign (t ⬝ᵥ y))
      = 1 + simonSign (s ⬝ᵥ y) + simonSign (t ⬝ᵥ y) + simonSign ((s + t) ⬝ᵥ y) := by
    intro y
    rw [add_dotProduct, simonSign_add]
    ring
  have hst' : s + t ≠ 0 := by
    intro h
    apply hst
    have h' := congrArg (· + t) h
    simp only [add_assoc, CoelestisShared.QuantumBits.bv_add_self, add_zero, zero_add] at h'
    exact h'.symm
  calc 4 * ((Finset.univ.filter fun y : Fin n → ZMod 2 => s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0).card : ℂ)
      = ∑ y : Fin n → ZMod 2, if s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0 then (4 : ℂ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = ∑ y : Fin n → ZMod 2, (1 + simonSign (s ⬝ᵥ y) + simonSign (t ⬝ᵥ y)
          + simonSign ((s + t) ⬝ᵥ y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hPt y, hExp y]
    _ = 2 ^ n := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          simon_sum_sign_dotProduct s, simon_sum_sign_dotProduct t,
          simon_sum_sign_dotProduct (s + t)]
        simp [hs, ht, hst', Finset.card_univ, ZMod.card]

/-- **Round count (the `O(n)` query bound).** Under Simon's promise with `s ≠ 0`, run
`n − 1 + k` independent rounds (product distribution of one-round outcomes). With probability
at least `1 − 2^{−k}` the outcomes `y₁, …` determine `s`: the strings `t` with `yᵢ · t = 0`
for every `i` are exactly `0` and `s`. -/
theorem simon_rounds_success {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (hPromise : ∀ x x', f x = f x' ↔ x' = x ∨ x' = x + s) (k : ℕ) :
    1 - ((2 : ℝ) ^ k)⁻¹ ≤ ∑ ys : Fin (n - 1 + k) → Fin n → ZMod 2,
      if (∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s))
      then ∏ i, simonProb f (ys i) else 0 := by
  classical
  set m := n - 1 + k with hm
  set N : ℝ := (2 : ℝ) ^ (n - 1) with hNdef
  have hN : 0 < N := by positivity
  have hp : ∀ y, simonProb f y = if s ⬝ᵥ y = 0 then N⁻¹ else 0 :=
    simonProb_of_promise f s hs hPromise
  have hpNonneg : ∀ y, 0 ≤ simonProb f y := by
    intro y; rw [hp]; split_ifs <;> positivity
  have hPNonneg : ∀ ys : Fin m → Fin n → ZMod 2, 0 ≤ ∏ i, simonProb f (ys i) :=
    fun ys => Finset.prod_nonneg fun i _ => hpNonneg _
  have hTotal : ∑ ys : Fin m → Fin n → ZMod 2, ∏ i, simonProb f (ys i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (y : Fin n → ZMod 2) => simonProb f y),
      simonProb_sum_of_promise f s hs hPromise, Finset.prod_const_one]
  -- A coordinate where `s` is `1`.
  obtain ⟨j₀, hj₀⟩ : ∃ j, s j = 1 := by
    by_contra hNo
    push_neg at hNo
    apply hs
    funext j
    exact (CoelestisShared.QuantumBits.zmod2_cases (s j)).resolve_right (hNo j)
  set T := Finset.univ.filter fun t : Fin n → ZMod 2 => t j₀ = 0 ∧ t ≠ 0 with hT
  have hTcard : (T.card : ℝ) ≤ N := by
    have hsub : T ⊆ Finset.univ.filter fun t : Fin n → ZMod 2 =>
        (Pi.single j₀ (1 : ZMod 2) : Fin n → ZMod 2) ⬝ᵥ t = 0 := by
      intro t ht
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [single_dotProduct, one_mul, ht.1]
    have hne : (Pi.single j₀ (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := by
      intro h
      have := congrFun h j₀
      simp at this
    have h := Finset.card_le_card hsub
    rw [simon_card_orthogonal _ hne] at h
    rw [hNdef]
    exact_mod_cast h
  have hInner : ∀ t ∈ T, ∑ y : Fin n → ZMod 2,
      (if y ⬝ᵥ t = 0 then simonProb f y else 0) = 1 / 2 := by
    intro t htT
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at htT
    have hts : t ≠ s := by
      intro h; rw [h, hj₀] at htT; exact one_ne_zero htT.1
    have hCard := simon_card_two_orthogonal s t hs htT.2 hts
    have hCardR : 4 * ((Finset.univ.filter fun y : Fin n → ZMod 2 =>
        s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0).card : ℝ) = 2 ^ n := by exact_mod_cast hCard
    have hRw : ∀ y : Fin n → ZMod 2, (if y ⬝ᵥ t = 0 then simonProb f y else 0)
        = if s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0 then N⁻¹ else 0 := by
      intro y
      rw [hp, dotProduct_comm y t]
      by_cases h1 : s ⬝ᵥ y = 0 <;> by_cases h2 : t ⬝ᵥ y = 0 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun y _ => hRw y, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => exact absurd (Subsingleton.elim s 0) hs
      | succ n' => exact ⟨n', rfl⟩
    rw [hNdef, Nat.add_sub_cancel]
    rw [pow_succ] at hCardR
    field_simp
    linarith
  have hEach : ∀ t ∈ T, ∑ ys : Fin m → Fin n → ZMod 2,
      (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0) = (1 / 2 : ℝ) ^ m := by
    intro t htT
    have hRow : ∀ ys : Fin m → Fin n → ZMod 2,
        (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0)
          = ∏ i, (if ys i ⬝ᵥ t = 0 then simonProb f (ys i) else 0) := by
      intro ys
      by_cases h : ∀ i, ys i ⬝ᵥ t = 0
      · rw [if_pos h]
        exact Finset.prod_congr rfl fun i _ => (if_pos (h i)).symm
      · rw [if_neg h]
        push_neg at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    rw [Finset.sum_congr rfl fun ys _ => hRow ys,
      ← Fintype.prod_sum (fun (_ : Fin m) (y : Fin n → ZMod 2) =>
        if y ⬝ᵥ t = 0 then simonProb f y else 0),
      hInner t htT, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hCover : ∀ ys : Fin m → Fin n → ZMod 2,
      (if (∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s)) then 0
        else ∏ i, simonProb f (ys i))
      ≤ ∑ t ∈ T, (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0) := by
    intro ys
    have hTermNonneg : ∀ t ∈ T,
        0 ≤ (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0) := by
      intro t _; split_ifs
      · exact hPNonneg ys
      · exact le_rfl
    by_cases hG : ∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s)
    · rw [if_pos hG]; exact Finset.sum_nonneg hTermNonneg
    rw [if_neg hG]
    by_cases hP0 : ∏ i, simonProb f (ys i) = 0
    · exact hP0.le.trans (Finset.sum_nonneg hTermNonneg)
    have hOrth : ∀ i, ys i ⬝ᵥ s = 0 := by
      intro i
      have hpi : simonProb f (ys i) ≠ 0 := fun h => hP0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
      rw [hp] at hpi
      by_contra hc
      rw [dotProduct_comm] at hc
      exact hpi (if_neg hc)
    obtain ⟨t, hA, ht0, hts⟩ : ∃ t, (∀ i, ys i ⬝ᵥ t = 0) ∧ t ≠ 0 ∧ t ≠ s := by
      by_contra hNo
      push_neg at hNo
      apply hG
      intro t
      constructor
      · intro hA
        by_contra hc
        push_neg at hc
        exact hc.2 (hNo t hA hc.1)
      · rintro (rfl | rfl)
        · intro i; simp
        · exact hOrth
    obtain ⟨t', ht'T, hA'⟩ : ∃ t' ∈ T, ∀ i, ys i ⬝ᵥ t' = 0 := by
      rcases CoelestisShared.QuantumBits.zmod2_cases (t j₀) with h | h
      · exact ⟨t, by simp [hT, h, ht0], hA⟩
      · refine ⟨t + s, ?_, ?_⟩
        · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [Pi.add_apply, h, hj₀]; rfl
          · intro h0
            apply hts
            have h' := congrArg (· + s) h0
            simp only [add_assoc, CoelestisShared.QuantumBits.bv_add_self, add_zero,
              zero_add] at h'
            exact h'
        · intro i; rw [dotProduct_add, hA i, hOrth i, add_zero]
    calc ∏ i, simonProb f (ys i)
        = (if (∀ i, ys i ⬝ᵥ t' = 0) then ∏ i, simonProb f (ys i) else 0) := by rw [if_pos hA']
      _ ≤ _ := Finset.single_le_sum
          (f := fun t => if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0)
          hTermNonneg ht'T
  have hBad : ∑ ys : Fin m → Fin n → ZMod 2,
      (if (∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s)) then 0
        else ∏ i, simonProb f (ys i)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
    calc _ ≤ ∑ ys : Fin m → Fin n → ZMod 2, ∑ t ∈ T,
          (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0) :=
          Finset.sum_le_sum fun ys _ => hCover ys
      _ = ∑ t ∈ T, ∑ ys : Fin m → Fin n → ZMod 2,
          (if (∀ i, ys i ⬝ᵥ t = 0) then ∏ i, simonProb f (ys i) else 0) := Finset.sum_comm
      _ = (T.card : ℝ) * (1 / 2 : ℝ) ^ m := by
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (1 / 2 : ℝ) ^ m := by gcongr
      _ = ((2 : ℝ) ^ k)⁻¹ := by
          rw [hNdef, hm, one_div, inv_pow, pow_add]
          field_simp
  have hSplit : ∑ ys : Fin m → Fin n → ZMod 2,
      (if (∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s))
        then ∏ i, simonProb f (ys i) else 0)
      + ∑ ys : Fin m → Fin n → ZMod 2,
      (if (∀ t : Fin n → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s)) then 0
        else ∏ i, simonProb f (ys i)) = 1 := by
    rw [← Finset.sum_add_distrib, ← hTotal]
    refine Finset.sum_congr rfl fun ys _ => ?_
    split_ifs <;> simp
  linarith

-- END QI-22 restore

end Coelestis.QuantumInformation
