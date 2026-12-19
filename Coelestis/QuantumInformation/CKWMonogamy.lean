import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QI-28 · Coffman–Kundu–Wootters monogamy for pure three-qubit states

**Theory.** For a pure state of three qubits A, B, C, the squared Wootters concurrences of the
two-qubit marginals obey `C²(ρ_AB) + C²(ρ_AC) ≤ 4 det ρ_A`. The right-hand side is the tangle of
the cut A|BC. The deficit is the residual three-tangle `τ_ABC = 4 |Det ψ|`, where `Det` is
Cayley's hyperdeterminant written as `d₁ − 2d₂ + 4d₃` in the amplitudes.

**Setting.** A three-qubit vector is a function `ψ : Fin 2 × Fin 2 × Fin 2 → ℂ`, with
`ψ (a, b, c)` the amplitude of `|abc⟩`. The marginals are the partial traces of `|ψ⟩⟨ψ|`:
`ρ_AB = V Vᴴ`, where `V ((a,b), c) = ψ (a,b,c)`, so that
`ρ_AB ((a,b),(a',b')) = ∑_c ψ(a,b,c) conj ψ(a',b',c)`. Likewise
`ρ_AC = W Wᴴ` with `W ((a,c), b) = ψ (a,b,c)`, and `ρ_A = M Mᴴ` with `M (a,(b,c)) = ψ (a,b,c)`.

**Wootters concurrence.** It is defined for every 4 × 4 complex matrix ρ on `ℂ² ⊗ ℂ²`, not only
for these marginals. The spin flip is `ρ̃ = (σ_y ⊗ σ_y) ρ* (σ_y ⊗ σ_y)`, where `ρ*` is the
entrywise complex conjugate. Let `λ₁ ≥ … ≥ λ₄` be the square roots of the eigenvalues of `ρ ρ̃`,
counted with algebraic multiplicity as the roots of its characteristic polynomial. Then
`C(ρ) = max(0, λ₁ − λ₂ − λ₃ − λ₄)`. This is Wootters' formula written as
`max(0, 2 λ_max − ∑ λᵢ)`, which avoids sorting. For a density matrix the eigenvalues of `ρ ρ̃`
are real and non-negative. The definition takes `√(max(Re z, 0))` of each root `z`, so the real
part and truncation only matter outside that case. They do not matter for the marginals here:
the proof shows that the roots for `ρ_AB` are `0, 0, e₀, e₁` with `eᵢ ≥ 0`.

**Assumptions.** None beyond the setting. Both sides are homogeneous of degree four in `ψ`, so
the identities and the inequality hold for every vector. For a unit vector, `4 det ρ_A` is the
A|BC tangle `2(1 − tr ρ_A²)`. Unit vectors are used in the tests.

**Statements.**
* `ckw_trace_identity`: `tr(ρ_AB ρ̃_AB) + tr(ρ_AC ρ̃_AC) = 4 det ρ_A`.
* `ckw_concurrence_sq_AB`, `ckw_concurrence_sq_AC`: `C²(ρ_AB) = Re tr(ρ_AB ρ̃_AB) − 2 |Det ψ|`,
  and the same for AC.
* `ckw_residual_tangle`: `4 Re det ρ_A − C²(ρ_AB) − C²(ρ_AC) = 4 |Det ψ|`.
* `ckw_monogamy`: `C²(ρ_AB) + C²(ρ_AC) ≤ 4 Re det ρ_A`.

**Proof sketch.** Let `S = σ_y ⊗ σ_y` and `τ = Vᵀ S V`, a 2 × 2 complex symmetric matrix.
Then `ρ_AB ρ̃_AB = V (Vᴴ S V̄ Vᵀ S)`. The rectangular rule `charpoly_mul_comm'` gives
`charpoly(ρ_AB ρ̃_AB) = X² · charpoly(τᴴ τ)`. Thus the λ's are `0, 0, √e₀, √e₁`, where `eᵢ ≥ 0`
are the eigenvalues of the positive semidefinite matrix `τᴴ τ`. Hence `C = |√e₀ − √e₁|` and
`C² = (e₀ + e₁) − 2 √(e₀ e₁) = tr(τᴴ τ) − 2 |det τ|`. Also `tr(ρ_AB ρ̃_AB) = tr(τᴴ τ)` by
cyclicity, and `det τ_AB = det τ_AC = −Det ψ` as polynomials. The trace identity is a
polynomial identity in the amplitudes and their conjugates.

**Not covered.** Mixed three-qubit states, whose tangles are defined by convex roofs; the
n-qubit extension (Osborne–Verstraete); and the general fact that `ρ ρ̃` has a real
non-negative spectrum for every density matrix.

Reference: Coffman, Kundu, Wootters, Phys. Rev. A 61, 052306 (2000) (`coffman2000distributed`).
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Kronecker NNReal

noncomputable section

/-- The Pauli matrix `σ_y = [[0, −i], [i, 0]]`. -/
def ckwPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The two-qubit spin-flip operator `σ_y ⊗ σ_y` on `ℂ² ⊗ ℂ²`, with basis `(a, b)`. -/
def ckwSpinFlipOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ckwPauliY ⊗ₖ ckwPauliY

/-- Wootters' spin-flipped matrix `ρ̃ = (σ_y ⊗ σ_y) ρ* (σ_y ⊗ σ_y)`, where `ρ*` is the
entrywise complex conjugate. -/
def ckwSpinFlip (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwSpinFlipOp * ρ.map (starRingEnd ℂ) * ckwSpinFlipOp

/-- The four Wootters numbers `λᵢ`: the square roots of the eigenvalues of `ρ ρ̃`, counted with
algebraic multiplicity (the roots of the characteristic polynomial over `ℂ`). Each root `z`
contributes `√(max(Re z, 0))`. -/
def ckwWoottersLambdas (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Multiset ℝ≥0 :=
  (ρ * ckwSpinFlip ρ).charpoly.roots.map fun z => NNReal.sqrt (Real.toNNReal z.re)

/-- Wootters concurrence `C(ρ) = max(0, λ₁ − λ₂ − λ₃ − λ₄)`, where `λ₁` is the largest Wootters
number. It is written as `max(0, 2 λ_max − ∑ λᵢ)`. -/
def ckwWoottersConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  max 0 (2 * ((ckwWoottersLambdas ρ).sup : ℝ) - ((ckwWoottersLambdas ρ).sum : ℝ))

/-- The amplitudes arranged as a `(AB) × C` matrix: `V ((a, b), c) = ψ (a, b, c)`. -/
def ckwVecAB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ab c => ψ (ab.1, ab.2, c)

/-- The amplitudes arranged as an `(AC) × B` matrix: `W ((a, c), b) = ψ (a, b, c)`. -/
def ckwVecAC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ac b => ψ (ac.1, b, ac.2)

/-- The amplitudes arranged as an `A × (BC)` matrix: `M (a, (b, c)) = ψ (a, b, c)`. -/
def ckwVecA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a bc => ψ (a, bc.1, bc.2)

/-- The marginal `ρ_AB = Tr_C |ψ⟩⟨ψ|`, with entries `∑_c ψ(a,b,c) conj ψ(a',b',c)`. -/
def ckwRhoAB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwVecAB ψ * (ckwVecAB ψ)ᴴ

/-- The marginal `ρ_AC = Tr_B |ψ⟩⟨ψ|`, with entries `∑_b ψ(a,b,c) conj ψ(a',b,c')`. -/
def ckwRhoAC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwVecAC ψ * (ckwVecAC ψ)ᴴ

/-- The marginal `ρ_A = Tr_BC |ψ⟩⟨ψ|`, with entries `∑_{b,c} ψ(a,b,c) conj ψ(a',b,c)`. -/
def ckwRhoA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ckwVecA ψ * (ckwVecA ψ)ᴴ

/-- The A|BC tangle `4 det ρ_A`. `det ρ_A` is real, and its real part is taken. -/
def ckwTangleA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : ℝ :=
  4 * (ckwRhoA ψ).det.re

/-- Cayley's hyperdeterminant of the `2 × 2 × 2` amplitude array, in the form
`d₁ − 2 d₂ + 4 d₃` used by Coffman, Kundu and Wootters. The residual three-tangle is
`4 |Det ψ|`. -/
def ckwHyperdet (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : ℂ :=
  (ψ (0, 0, 0) ^ 2 * ψ (1, 1, 1) ^ 2 + ψ (0, 0, 1) ^ 2 * ψ (1, 1, 0) ^ 2
      + ψ (0, 1, 0) ^ 2 * ψ (1, 0, 1) ^ 2 + ψ (1, 0, 0) ^ 2 * ψ (0, 1, 1) ^ 2)
    - 2 * (ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (0, 1, 1) * ψ (1, 0, 0)
      + ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (1, 0, 1) * ψ (0, 1, 0)
      + ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (1, 1, 0) * ψ (0, 0, 1)
      + ψ (0, 1, 1) * ψ (1, 0, 0) * ψ (1, 0, 1) * ψ (0, 1, 0)
      + ψ (0, 1, 1) * ψ (1, 0, 0) * ψ (1, 1, 0) * ψ (0, 0, 1)
      + ψ (1, 0, 1) * ψ (0, 1, 0) * ψ (1, 1, 0) * ψ (0, 0, 1))
    + 4 * (ψ (0, 0, 0) * ψ (1, 1, 0) * ψ (1, 0, 1) * ψ (0, 1, 1)
      + ψ (1, 1, 1) * ψ (0, 0, 1) * ψ (0, 1, 0) * ψ (1, 0, 0))

/-! ### Entries of the building blocks -/

/-- The antisymmetric symbol `ε = [[0, 1], [−1, 0]]`, with `σ_y = −i ε`. -/
def ckwEps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private lemma ckwEps_zero_zero : ckwEps 0 0 = 0 := by simp [ckwEps]
private lemma ckwEps_zero_one : ckwEps 0 1 = 1 := by simp [ckwEps]
private lemma ckwEps_one_zero : ckwEps 1 0 = -1 := by simp [ckwEps]
private lemma ckwEps_one_one : ckwEps 1 1 = 0 := by simp [ckwEps]

/-- `σ_y ⊗ σ_y = −ε ⊗ ε`, entrywise. -/
lemma ckwSpinFlipOp_apply (a b c d : Fin 2) :
    ckwSpinFlipOp (a, b) (c, d) = -(ckwEps a c * ckwEps b d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ckwSpinFlipOp, ckwPauliY, ckwEps, Matrix.kroneckerMap_apply]

lemma ckwPauliY_conjTranspose : ckwPauliYᴴ = ckwPauliY := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ckwPauliY, hI]

lemma ckwSpinFlipOp_conjTranspose : ckwSpinFlipOpᴴ = ckwSpinFlipOp := by
  rw [ckwSpinFlipOp, Matrix.conjTranspose_kronecker, ckwPauliY_conjTranspose]

lemma ckwVecAB_apply (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) (a b c : Fin 2) :
    ckwVecAB ψ (a, b) c = ψ (a, b, c) := rfl

lemma ckwVecAC_apply (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) (a b c : Fin 2) :
    ckwVecAC ψ (a, c) b = ψ (a, b, c) := rfl

lemma ckwVecA_apply (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) (a b c : Fin 2) :
    ckwVecA ψ a (b, c) = ψ (a, b, c) := rfl

/-- Entries of the `2 × 2` complex symmetric matrix `τ = Vᵀ (σ_y ⊗ σ_y) V`. -/
lemma ckwTau_apply (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) (c c' : Fin 2) :
    (Vᵀ * ckwSpinFlipOp * V) c c'
      = -(V (0, 0) c * V (1, 1) c') + V (0, 1) c * V (1, 0) c'
        + V (1, 0) c * V (0, 1) c' - V (1, 1) c * V (0, 0) c' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    ckwSpinFlipOp_apply, ckwEps_zero_zero, ckwEps_zero_one, ckwEps_one_zero, ckwEps_one_one]
  ring

/-- `tr(Mᴴ M)` for a `2 × 2` matrix, written out. -/
lemma ckw_trace_conjTranspose_mul_self (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Mᴴ * M).trace = star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0
      + star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring

/-! ### The rank-two factorisation of `ρ ρ̃` -/

private lemma ckw_map_conj (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    (V * Vᴴ).map (starRingEnd ℂ) = Vᵀᴴ * Vᵀ := by
  rw [Matrix.map_mul]
  congr 1
  · ext i j
    simp [Matrix.conjTranspose_apply]

/-- `ρ ρ̃ = V B` with `B = Vᴴ S V̄ Vᵀ S`, for `ρ = V Vᴴ`. -/
private lemma ckw_spinFlip_factor (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    V * Vᴴ * ckwSpinFlip (V * Vᴴ)
      = V * (Vᴴ * ckwSpinFlipOp * Vᵀᴴ * Vᵀ * ckwSpinFlipOp) := by
  rw [ckwSpinFlip, ckw_map_conj]
  simp only [Matrix.mul_assoc]

/-- `B V = τᴴ τ` with `τ = Vᵀ S V`. -/
private lemma ckw_factor_swap (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    Vᴴ * ckwSpinFlipOp * Vᵀᴴ * Vᵀ * ckwSpinFlipOp * V
      = (Vᵀ * ckwSpinFlipOp * V)ᴴ * (Vᵀ * ckwSpinFlipOp * V) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ckwSpinFlipOp_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- `tr(ρ ρ̃) = tr(τᴴ τ)` for `ρ = V Vᴴ`. -/
lemma ckw_trace_spinFlip_eq (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).trace
      = ((Vᵀ * ckwSpinFlipOp * V)ᴴ * (Vᵀ * ckwSpinFlipOp * V)).trace := by
  rw [ckw_spinFlip_factor, Matrix.trace_mul_comm, ckw_factor_swap]

/-- `charpoly(ρ ρ̃) = X² · charpoly(τᴴ τ)` for `ρ = V Vᴴ`. -/
lemma ckw_charpoly_factor (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).charpoly
      = Polynomial.X ^ 2 * ((Vᵀ * ckwSpinFlipOp * V)ᴴ * (Vᵀ * ckwSpinFlipOp * V)).charpoly := by
  have key := Matrix.charpoly_mul_comm' V (Vᴴ * ckwSpinFlipOp * Vᵀᴴ * Vᵀ * ckwSpinFlipOp)
  rw [ckw_factor_swap] at key
  simp only [Fintype.card_fin, Fintype.card_prod] at key
  rw [ckw_spinFlip_factor]
  apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0))
  rw [key]
  ring

/-! ### Concurrence from the Wootters numbers -/

/-- If the Wootters numbers are `0, 0, s₀, s₁`, the concurrence is `|s₀ − s₁|`. -/
lemma ckw_concurrence_eq_of_lambdas {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {s : Fin 2 → ℝ≥0}
    (hΛ : ckwWoottersLambdas ρ = 2 • ({0} : Multiset ℝ≥0) + Multiset.map s Finset.univ.val) :
    ckwWoottersConcurrence ρ = |(s 0 : ℝ) - s 1| := by
  have hsum : (ckwWoottersLambdas ρ).sum = s 0 + s 1 := by
    rw [hΛ, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero, zero_add,
      Finset.sum_map_val, Fin.sum_univ_two]
  have hmem : ∀ i, s i ∈ ckwWoottersLambdas ρ := fun i => by
    rw [hΛ]
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem s (Finset.mem_univ_val i)))
  have hsup : (ckwWoottersLambdas ρ).sup = max (s 0) (s 1) := by
    apply le_antisymm
    · refine Multiset.sup_le.2 fun b hb => ?_
      rw [hΛ, Multiset.mem_add] at hb
      rcases hb with hb | hb
      · rw [Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hb).2]
        exact zero_le
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
        fin_cases i <;> simp
    · exact max_le (Multiset.le_sup (hmem 0)) (Multiset.le_sup (hmem 1))
  rw [ckwWoottersConcurrence, hsup, hsum, NNReal.coe_max, NNReal.coe_add]
  rcases le_total (s 0 : ℝ) (s 1) with h | h
  · have h' : (0 : ℝ) ≤ 2 * (s 1 : ℝ) - ((s 0 : ℝ) + s 1) := by linarith
    rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h), max_eq_right h']
    ring
  · have h' : (0 : ℝ) ≤ 2 * (s 0 : ℝ) - ((s 0 : ℝ) + s 1) := by linarith
    rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h), max_eq_right h']
    ring

/-- For `ρ = V Vᴴ` with `V` of size `4 × 2` (rank at most two),
`C²(ρ) = Re tr(ρ ρ̃) − 2 |det τ|` with `τ = Vᵀ (σ_y ⊗ σ_y) V`. -/
theorem ckw_concurrence_sq_of_factor (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    ckwWoottersConcurrence (V * Vᴴ) ^ 2
      = (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).trace.re
          - 2 * ‖(Vᵀ * ckwSpinFlipOp * V).det‖ := by
  have hT : ((Vᵀ * ckwSpinFlipOp * V)ᴴ * (Vᵀ * ckwSpinFlipOp * V)).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self _
  have he : ∀ i, 0 ≤ hT.eigenvalues i := fun i =>
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ i
  have hre : ∀ r : ℝ, (RCLike.ofReal r : ℂ).re = r := fun r => rfl
  -- The spectrum of `ρ ρ̃`: two zeros and the eigenvalues of `τᴴ τ`.
  have hroots : (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).charpoly.roots
      = 2 • ({0} : Multiset ℂ) + Multiset.map (RCLike.ofReal ∘ hT.eigenvalues) Finset.univ.val := by
    have hne : (Polynomial.X ^ 2 * ((Vᵀ * ckwSpinFlipOp * V)ᴴ * (Vᵀ * ckwSpinFlipOp * V)).charpoly
        : Polynomial ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
    rw [ckw_charpoly_factor, Polynomial.roots_mul hne, Polynomial.roots_X_pow,
      hT.roots_charpoly_eq_eigenvalues]
  have hΛ : ckwWoottersLambdas (V * Vᴴ) = 2 • ({0} : Multiset ℝ≥0)
      + Multiset.map (fun i => NNReal.sqrt (Real.toNNReal (hT.eigenvalues i))) Finset.univ.val := by
    rw [ckwWoottersLambdas, hroots, Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.map_map]
    congr 1
    all_goals first
      | simp
      | rfl
  have hs : ∀ i, ((NNReal.sqrt (Real.toNNReal (hT.eigenvalues i)) : ℝ≥0) : ℝ)
      = Real.sqrt (hT.eigenvalues i) := fun i => by
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (he i)]
  -- Trace and determinant of `τᴴ τ` in terms of its eigenvalues.
  have htr : (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).trace.re = hT.eigenvalues 0 + hT.eigenvalues 1 := by
    rw [ckw_trace_spinFlip_eq, hT.trace_eq_sum_eigenvalues, Fin.sum_univ_two, Complex.add_re,
      hre, hre]
  have hdet : hT.eigenvalues 0 * hT.eigenvalues 1 = ‖(Vᵀ * ckwSpinFlipOp * V).det‖ ^ 2 := by
    have h1 := hT.det_eq_prod_eigenvalues
    have hconj : star (Vᵀ * ckwSpinFlipOp * V).det * (Vᵀ * ckwSpinFlipOp * V).det
        = (‖(Vᵀ * ckwSpinFlipOp * V).det‖ : ℂ) ^ 2 :=
      Complex.conj_mul' _
    rw [Fin.prod_univ_two, Matrix.det_mul, Matrix.det_conjTranspose, hconj] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    exact h1.symm
  have hprod : Real.sqrt (hT.eigenvalues 0) * Real.sqrt (hT.eigenvalues 1)
      = ‖(Vᵀ * ckwSpinFlipOp * V).det‖ := by
    rw [← Real.sqrt_mul (he 0), hdet, Real.sqrt_sq (norm_nonneg _)]
  rw [ckw_concurrence_eq_of_lambdas hΛ]
  simp only [hs]
  rw [sq_abs, htr]
  linear_combination Real.sq_sqrt (he 0) + Real.sq_sqrt (he 1) - 2 * hprod

/-! ### Polynomial identities in the amplitudes -/

/-- `det τ_AB = −Det ψ`. -/
lemma ckw_det_tauAB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ((ckwVecAB ψ)ᵀ * ckwSpinFlipOp * ckwVecAB ψ).det = -ckwHyperdet ψ := by
  rw [Matrix.det_fin_two]
  simp only [ckwTau_apply]
  simp only [ckwVecAB_apply, ckwHyperdet]
  ring

/-- `det τ_AC = −Det ψ`. -/
lemma ckw_det_tauAC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ((ckwVecAC ψ)ᵀ * ckwSpinFlipOp * ckwVecAC ψ).det = -ckwHyperdet ψ := by
  rw [Matrix.det_fin_two]
  simp only [ckwTau_apply]
  simp only [ckwVecAC_apply, ckwHyperdet]
  ring

/-! ### Main results -/

/-- **CKW trace identity.** `tr(ρ_AB ρ̃_AB) + tr(ρ_AC ρ̃_AC) = 4 det ρ_A` for every three-qubit
vector. -/
theorem ckw_trace_identity (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    (ckwRhoAB ψ * ckwSpinFlip (ckwRhoAB ψ)).trace
        + (ckwRhoAC ψ * ckwSpinFlip (ckwRhoAC ψ)).trace = 4 * (ckwRhoA ψ).det := by
  rw [ckwRhoAB, ckwRhoAC, ckwRhoA, Matrix.det_fin_two, ckw_trace_spinFlip_eq,
    ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self, ckw_trace_conjTranspose_mul_self]
  simp only [ckwTau_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [ckwVecAB_apply, ckwVecAC_apply, ckwVecA_apply, star_add, star_sub, star_neg,
    star_mul']
  ring

/-- The squared Wootters concurrence of `ρ_AB` for a pure three-qubit state:
`C²(ρ_AB) = Re tr(ρ_AB ρ̃_AB) − 2 |Det ψ|`. -/
theorem ckw_concurrence_sq_AB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2
      = (ckwRhoAB ψ * ckwSpinFlip (ckwRhoAB ψ)).trace.re - 2 * ‖ckwHyperdet ψ‖ := by
  rw [ckwRhoAB, ckw_concurrence_sq_of_factor, ckw_det_tauAB, norm_neg]

/-- The squared Wootters concurrence of `ρ_AC` for a pure three-qubit state:
`C²(ρ_AC) = Re tr(ρ_AC ρ̃_AC) − 2 |Det ψ|`. -/
theorem ckw_concurrence_sq_AC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2
      = (ckwRhoAC ψ * ckwSpinFlip (ckwRhoAC ψ)).trace.re - 2 * ‖ckwHyperdet ψ‖ := by
  rw [ckwRhoAC, ckw_concurrence_sq_of_factor, ckw_det_tauAC, norm_neg]

/-- **Residual three-tangle.** `4 det ρ_A − C²(ρ_AB) − C²(ρ_AC) = 4 |Det ψ|`. -/
theorem ckw_residual_tangle (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwTangleA ψ - ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2
        - ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2 = 4 * ‖ckwHyperdet ψ‖ := by
  have h := congrArg Complex.re (ckw_trace_identity ψ)
  have h4 : ((4 : ℂ) * (ckwRhoA ψ).det).re = 4 * (ckwRhoA ψ).det.re := by simp
  rw [Complex.add_re, h4] at h
  rw [ckw_concurrence_sq_AB, ckw_concurrence_sq_AC, ckwTangleA]
  linarith

/-- **Coffman–Kundu–Wootters monogamy.** For a pure three-qubit state,
`C²(ρ_AB) + C²(ρ_AC) ≤ 4 det ρ_A`. -/
theorem ckw_monogamy (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2 + ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2
      ≤ ckwTangleA ψ := by
  have h := ckw_residual_tangle ψ
  have hn := norm_nonneg (ckwHyperdet ψ)
  linarith

end

end Coelestis.QuantumInformation
