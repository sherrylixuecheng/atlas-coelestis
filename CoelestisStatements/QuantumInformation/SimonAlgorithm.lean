import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# QI-22 · Simon's algorithm (statement)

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

/-- Character orthogonality on `(ZMod 2)ⁿ`: `∑ₓ (−1)^{t·x} = 2ⁿ` if `t = 0` and `0` otherwise. -/
theorem simon_sum_sign_dotProduct {n : ℕ} (t : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, simonSign (t ⬝ᵥ x) = if t = 0 then (2 : ℂ) ^ n else 0 := by
  sorry

/-! ### The gates are unitary -/

/-- `H^⊗n` is its own inverse. -/
theorem simonHadamard_mul_self (n : ℕ) : simonHadamard n * simonHadamard n = 1 := by
  sorry

/-- `H^⊗n` is unitary. -/
theorem simonHadamard_mem_unitaryGroup (n : ℕ) :
    simonHadamard n ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  sorry

/-- The oracle acts on basis states by `|x, b⟩ ↦ |x, b + f x⟩`. -/
theorem simonOracle_ket {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (x : Fin n → ZMod 2) (b : β) :
    simonOracle f *ᵥ simonKet (x, b) = simonKet (x, b + f x) := by
  sorry

/-- The oracle `U_f` is unitary. -/
theorem simonOracle_mem_unitaryGroup {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) :
    simonOracle f ∈ Matrix.unitaryGroup ((Fin n → ZMod 2) × β) ℂ := by
  sorry

/-! ### The output amplitudes -/

/-- **One round of Simon's circuit.** For any `f`, the output amplitude is
`⟨y, b|ψ⟩ = 2⁻ⁿ ∑_{x : f x = b} (−1)^{y·x}`. -/
theorem simonOutput_apply {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) (b : β) :
    simonOutput f (y, b)
      = ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, if f x = b then simonSign (y ⬝ᵥ x) else 0 := by
  sorry

/-- **Outcome probabilities for an arbitrary `f`.**
`Prob(y) = 4⁻ⁿ ∑_{x, x'} [f x = f x'] (−1)^{y·(x + x')}`. -/
theorem simonProb_eq {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (y : Fin n → ZMod 2) :
    simonProb f y = ((2 : ℝ) ^ n)⁻¹ ^ 2 * ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
      if f x = f x' then simonRSign (y ⬝ᵥ (x + x')) else 0 := by
  sorry

/-- **Simon's promise, `s ≠ 0`.** If `f x = f x' ↔ x' = x ∨ x' = x + s` with `s ≠ 0`, one round
outputs `y` with probability `2^{−(n−1)}` when `s · y = 0` and `0` otherwise: the uniform
distribution on the orthogonal complement of `s`. -/
theorem simonProb_of_promise {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]
    (f : (Fin n → ZMod 2) → β) (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (hPromise : ∀ x x', f x = f x' ↔ x' = x ∨ x' = x + s) (y : Fin n → ZMod 2) :
    simonProb f y = if s ⬝ᵥ y = 0 then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
  sorry

/-- **Injective `f` (the case `s = 0`).** Every outcome has probability `2⁻ⁿ`. -/
theorem simonProb_of_injective {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (hInj : Function.Injective f)
    (y : Fin n → ZMod 2) :
    simonProb f y = ((2 : ℝ) ^ n)⁻¹ := by
  sorry

/-- For `s ≠ 0` exactly `2^{n−1}` strings `y` satisfy `s · y = 0`. -/
theorem simon_card_orthogonal {n : ℕ} (s : Fin n → ZMod 2) (hs : s ≠ 0) :
    (Finset.univ.filter fun y : Fin n → ZMod 2 => s ⬝ᵥ y = 0).card = 2 ^ (n - 1) := by
  sorry

/-- Under Simon's promise with `s ≠ 0` the outcome probabilities sum to `1`. -/
theorem simonProb_sum_of_promise {n : ℕ} {β : Type*} [AddCommGroup β] [Fintype β]
    [DecidableEq β] (f : (Fin n → ZMod 2) → β) (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (hPromise : ∀ x x', f x = f x' ↔ x' = x ∨ x' = x + s) :
    ∑ y : Fin n → ZMod 2, simonProb f y = 1 := by
  sorry

/-! ### Classical post-processing -/

/-- **Recovery of `s`.** If `y₁, …, y_{n−1}` are linearly independent over `ZMod 2` and all
orthogonal to `s ≠ 0`, then the strings orthogonal to every `yᵢ` are exactly `0` and `s`; so
`s` is the unique nonzero solution of the linear system `yᵢ · t = 0`. -/
theorem simon_recovery {n : ℕ} (s : Fin n → ZMod 2) (hs : s ≠ 0)
    (ys : Fin (n - 1) → Fin n → ZMod 2) (hInd : LinearIndependent (ZMod 2) ys)
    (hOrth : ∀ i, ys i ⬝ᵥ s = 0) (t : Fin n → ZMod 2) :
    (∀ i, ys i ⬝ᵥ t = 0) ↔ t = 0 ∨ t = s := by
  sorry

-- BEGIN QI-22 restore (Claude Opus 5.5 medium, 2026-12-25): round-count bound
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
  sorry

-- END QI-22 restore

end Coelestis.QuantumInformation
