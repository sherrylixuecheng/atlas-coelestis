import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# CD-13 · AKLT model: exact valence-bond ground state (proof)

Proofs of the statements in `CoelestisStatements/CondensedMatter/AKLT.lean`, under the same names.
Catalogue id CD-13.

**Proof sketch.** *Two-site algebra.* The entries of `S·S`, `P₂` and `(S₁ + S₂)²` are evaluated
on the 81 index pairs of `ℂ³ ⊗ ℂ³` (the `√2` and `√6` normalisations cancel in pairs), and the
identity `P₂ = ½ S·S + (1/6)(S·S)² + 1/3`, `P₂ᴴ = P₂`, `P₂² = P₂` and `(S₁ + S₂)² P₂ = 6 P₂` are
checked entrywise. With `Σ_a (S^a)² = 2` one has `(S₁ + S₂)² = 4 + 2 S·S`, so `(S₁ + S₂)² v = 6 v`
forces `S·S v = v` and then `P₂ v = (½ + 1/6 + 1/3) v = v`.
*Positivity.* For `i ≠ j` the map `O ↦ O_{ij}` is multiplicative and sends `Oᴴ` to the adjoint of
`O_{ij}` for `⟨φ, ψ⟩ = Σ_s conj(φ s) ψ(s)`; the adjoint identity is a change of variables by the
involution `(s, b, c) ↦ (s[i ↦ b, j ↦ c], s_i, s_j)`. Hence
`⟨ψ, P₂(i, j) ψ⟩ = ⟨P₂(i, j) ψ, P₂(i, j) ψ⟩ ≥ 0`, and `i ≠ i + 1 (mod L)` when `L ≥ 2`.
*Annihilation.* For every pair of physical indices, `Σ_{b,c} (P₂)_{(x,y),(b,c)} A^b A^c = 0`
(36 entries). Rotating the list `0, …, L − 1` by `i` (the trace is cyclic) puts the bond
`(i, i + 1)` in front of the matrix product, and the update at `i, i + 1` does not touch the
remaining factors, so `P₂(i, i + 1) ψ = Tr((Σ P₂ A A) · R) = 0`.
*Non-vanishing.* At `s = (+1, −1, 0, …, 0)`, `A^{+1} A^{−1} = −(2/3) diag(1, 0)` and
`diag(1, 0) σᶻⁿ = diag(1, 0)`, so `ψ(s) = −(2/3)(−√(1/3))^{L−2} ≠ 0`.
-/

namespace Coelestis.CondensedMatter
open Matrix Finset Function
open scoped Kronecker ComplexOrder

/-- Spin-1 matrices `S^x, S^y, S^z` (indices `0, 1, 2`, `ħ = 1`) in the basis `|m = +1⟩, |0⟩, |−1⟩`
(basis indices `0, 1, 2`). -/
noncomputable def spinOne : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![((Real.sqrt 2 : ℂ))⁻¹ • !![0, 1, 0; 1, 0, 1; 0, 1, 0],
    ((Real.sqrt 2 : ℂ))⁻¹ • !![0, -Complex.I, 0; Complex.I, 0, -Complex.I; 0, Complex.I, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, -1]]

/-- The two-site coupling `S₁ · S₂ = Σ_a S^a ⊗ S^a` on `ℂ³ ⊗ ℂ³`, indexed by `Fin 3 × Fin 3`. -/
noncomputable def spinOneDot : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a, spinOne a ⊗ₖ spinOne a

/-- The Clebsch–Gordan basis `|2, M⟩`, `M = 2, 1, 0, −1, −2` (indices `0, …, 4`), of total spin 2 in
`ℂ³ ⊗ ℂ³`. -/
noncomputable def spinTwoVec : Fin 5 → (Fin 3 × Fin 3 → ℂ) :=
  ![Pi.single (0, 0) 1,
    ((Real.sqrt 2 : ℂ))⁻¹ • (Pi.single (0, 1) 1 + Pi.single (1, 0) 1),
    ((Real.sqrt 6 : ℂ))⁻¹ • (Pi.single (0, 2) 1 + (2 : ℂ) • Pi.single (1, 1) 1 + Pi.single (2, 0) 1),
    ((Real.sqrt 2 : ℂ))⁻¹ • (Pi.single (1, 2) 1 + Pi.single (2, 1) 1),
    Pi.single (2, 2) 1]

/-- `P₂ = Σ_M |2, M⟩⟨2, M|`, the projector onto total spin 2 of two spin-1 sites. -/
noncomputable def spinTwoProj : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ m, vecMulVec (spinTwoVec m) (star (spinTwoVec m))

/-- Total spin squared `(S₁ + S₂)² = Σ_a (S^a ⊗ 1 + 1 ⊗ S^a)²` of two spin-1 sites. -/
noncomputable def spinOnePairSq : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a, (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a) *
    (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a)

/-- Basis configurations of `L` spin-1 sites: `s i = 0, 1, 2` means `m_i = +1, 0, −1`. -/
abbrev SpinOneConfig (L : ℕ) := Fin L → Fin 3

/-- A two-site operator `O` on `ℂ³ ⊗ ℂ³` acting on sites `i` and `j` of the `3^L`-dimensional space:
`(O_{ij} ψ)(s) = Σ_{b,c} O_{(s_i, s_j), (b, c)} ψ(s with s_i := b, s_j := c)`. -/
noncomputable def akltBondOp {L : ℕ} (i j : Fin L) (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Module.End ℂ (SpinOneConfig L → ℂ) where
  toFun ψ s := ∑ b, ∑ c, O (s i, s j) (b, c) * ψ (update (update s i b) j c)
  map_add' ψ φ := by funext s; simp [mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The AKLT Hamiltonian on the periodic ring `H = Σ_i P₂(i, i + 1)`, with `i + 1` taken mod `L`. -/
noncomputable def akltHam (L : ℕ) : Module.End ℂ (SpinOneConfig L → ℂ) :=
  ∑ i, akltBondOp i (finRotate L i) spinTwoProj

/-- The AKLT matrix-product tensors `A^{+1} = √(2/3) σ⁺`, `A^0 = −√(1/3) σᶻ`, `A^{−1} = −√(2/3) σ⁻`. -/
noncomputable def akltA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(Real.sqrt (2 / 3) : ℂ) • !![0, 1; 0, 0], -(Real.sqrt (1 / 3) : ℂ) • !![1, 0; 0, -1],
    -(Real.sqrt (2 / 3) : ℂ) • !![0, 0; 1, 0]]

/-- The valence-bond-solid state on the ring as a periodic matrix-product state:
`ψ(s) = Tr(A^{s_0} A^{s_1} ⋯ A^{s_{L−1}})`. -/
noncomputable def akltState (L : ℕ) : SpinOneConfig L → ℂ :=
  fun s => trace (List.ofFn fun i => akltA (s i)).prod

private def mz : Fin 3 → ℂ := ![1, 0, -1]

private def dotT (a b c d : Fin 3) : ℂ :=
  (if a = c ∧ b = d then mz a * mz b else 0) + (if (a : ℕ) + 1 = c ∧ (d : ℕ) + 1 = b then 1 else 0)
    + (if (c : ℕ) + 1 = a ∧ (b : ℕ) + 1 = d then 1 else 0)

private lemma sqrt2_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma spinOneDot_apply (a b c d : Fin 3) : spinOneDot (a, b) (c, d) = dotT a b c d := by
  simp only [spinOneDot, Matrix.sum_apply, Fin.sum_univ_three, kronecker_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [spinOne, dotT, mz, sqrt2_sq, ← mul_assoc, mul_comm _ Complex.I, mul_left_comm _ Complex.I] <;>
    ring_nf

private noncomputable def p2T (a b c d : Fin 3) : ℂ :=
  if (a : ℕ) + b = c + d then
    (if a = 1 ∧ b = 1 then 2 else 1) * (if c = 1 ∧ d = 1 then 2 else 1) /
      (if (a : ℕ) + b = 2 then 6 else if (a : ℕ) + b = 1 ∨ (a : ℕ) + b = 3 then 2 else 1)
  else 0

private lemma sqrt6_sq : ((Real.sqrt 6 : ℂ))⁻¹ * ((Real.sqrt 6 : ℂ))⁻¹ = 1 / 6 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt6_pow : ((Real.sqrt 6 : ℂ))⁻¹ ^ 2 = 1 / 6 := by rw [sq, sqrt6_sq]

private lemma sqrt2_pow : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by rw [sq, sqrt2_sq]

private lemma spinTwoProj_apply (a b c d : Fin 3) : spinTwoProj (a, b) (c, d) = p2T a b c d := by
  simp only [spinTwoProj, Matrix.sum_apply, Fin.sum_univ_five, vecMulVec_apply, Pi.star_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [spinTwoVec, p2T, sqrt2_sq, sqrt6_sq] <;> ring_nf <;>
    simp only [sqrt6_pow] <;> norm_num

/-- **Two-site AKLT identity.** On `ℂ³ ⊗ ℂ³`, `P₂ = ½ S·S + (1/6)(S·S)² + 1/3` as 9 × 9 matrices. -/
theorem spinTwoProj_eq : spinTwoProj =
    (1 / 2 : ℂ) • spinOneDot + (1 / 6 : ℂ) • (spinOneDot * spinOneDot) + (1 / 3 : ℂ) • 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [spinTwoProj_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, spinOneDot_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [dotT, p2T, mz] <;> norm_num

private lemma spinOne_sq_sum : ∑ a, spinOne a * spinOne a = (2 : ℂ) • 1 := by
  ext i j
  simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [spinOne, sqrt2_sq] <;> ring_nf <;> simp only [sqrt2_pow, Complex.I_sq] <;> norm_num

private lemma spinOnePairSq_eq : spinOnePairSq = (4 : ℂ) • 1 + (2 : ℂ) • spinOneDot := by
  have h1 : ∀ a, (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a) *
      (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a) =
      (spinOne a * spinOne a) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (spinOne a * spinOne a) +
        (2 : ℂ) • (spinOne a ⊗ₖ spinOne a) := by
    intro a
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, two_smul]
    abel
  simp only [spinOnePairSq, h1, Finset.sum_add_distrib, ← Finset.smul_sum, spinOneDot]
  have hs1 : ∑ x, (spinOne x * spinOne x) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (∑ x, spinOne x * spinOne x) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext; simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hs2 : ∑ x, (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (spinOne x * spinOne x) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (∑ x, spinOne x * spinOne x) := by
    ext; simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hs1, hs2, spinOne_sq_sum, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

private lemma spinTwoProj_conjTranspose : spinTwoProjᴴ = spinTwoProj := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [conjTranspose_apply, spinTwoProj_apply, spinTwoProj_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [p2T]

private lemma spinTwoProj_mul_self : spinTwoProj * spinTwoProj = spinTwoProj := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, spinTwoProj_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [p2T] <;> norm_num

private lemma spinOnePairSq_mul_spinTwoProj : spinOnePairSq * spinTwoProj = (6 : ℂ) • spinTwoProj := by
  rw [spinOnePairSq_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, spinTwoProj_apply,
    spinOneDot_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [p2T, dotT, mz] <;> norm_num

/-- `P₂` is an orthogonal projector: Hermitian and idempotent. -/
theorem spinTwoProj_isOrthProj :
    spinTwoProjᴴ = spinTwoProj ∧ spinTwoProj * spinTwoProj = spinTwoProj :=
  ⟨spinTwoProj_conjTranspose, spinTwoProj_mul_self⟩

/-- `P₂` fixes exactly the total-spin-2 states: `(S₁ + S₂)² v = 6 v ↔ P₂ v = v`, where `6 = S(S + 1)` at `S = 2`. -/
theorem spinTwoProj_mulVec_eq_iff (v : Fin 3 × Fin 3 → ℂ) :
    spinOnePairSq *ᵥ v = (6 : ℂ) • v ↔ spinTwoProj *ᵥ v = v := by
  constructor
  · intro h
    have hD : spinOneDot *ᵥ v = v := by
      rw [spinOnePairSq_eq, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at h
      have h' : (2 : ℂ) • (spinOneDot *ᵥ v) = (2 : ℂ) • v := by
        rw [show (6 : ℂ) • v = (4 : ℂ) • v + (2 : ℂ) • v by module] at h
        exact add_left_cancel h
      exact smul_right_injective _ (two_ne_zero) h'
    rw [spinTwoProj_eq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      smul_mulVec, ← mulVec_mulVec, hD, hD, one_mulVec]
    module
  · intro h
    rw [← h, mulVec_mulVec, spinOnePairSq_mul_spinTwoProj, smul_mulVec, h]

private lemma akltBondOp_apply {L : ℕ} (i j : Fin L) (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (ψ : SpinOneConfig L → ℂ) (s : SpinOneConfig L) :
    akltBondOp i j O ψ s = ∑ b, ∑ c, O (s i, s j) (b, c) * ψ (update (update s i b) j c) := rfl

private lemma update4 {L : ℕ} {i j : Fin L} (hij : i ≠ j) (s : SpinOneConfig L) (b c b' c' : Fin 3) :
    update (update (update (update s i b) j c) i b') j c' = update (update s i b') j c' := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  by_cases hki : k = i
  · subst hki; simp [hkj]
  · simp [hki, hkj]

private lemma upd_i {L : ℕ} {i j : Fin L} (hij : i ≠ j) (s : SpinOneConfig L) (b c : Fin 3) :
    update (update s i b) j c i = b := by
  rw [update_of_ne hij, update_self]

private lemma upd_j {L : ℕ} (i j : Fin L) (s : SpinOneConfig L) (b c : Fin 3) :
    update (update s i b) j c j = c := update_self _ _ _

private lemma sum4 (F : Fin 3 × Fin 3 → Fin 3 → Fin 3 → ℂ) :
    ∑ x, ∑ y, ∑ p, F p x y = ∑ b, ∑ c, ∑ x, ∑ y, F (b, c) x y := by
  calc ∑ x, ∑ y, ∑ p, F p x y = ∑ x, ∑ p, ∑ y, F p x y := sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ p, ∑ x, ∑ y, F p x y := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ x, ∑ y, F (b, c) x y := Fintype.sum_prod_type _

private lemma akltBondOp_mul {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    akltBondOp i j (A * B) = akltBondOp i j A * akltBondOp i j B := by
  apply LinearMap.ext; intro ψ; funext s
  simp only [mul_apply_eq_comp, akltBondOp_apply, upd_i hij, upd_j, update4 hij,
    Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
  exact sum4 fun p x y => A (s i, s j) p * (B p (x, y) * ψ (update (update s i x) j y))

private lemma akltBondOp_one {L : ℕ} (i j : Fin L) : akltBondOp i j 1 = 1 := by
  apply LinearMap.ext; intro ψ; funext s
  simp only [akltBondOp_apply, Matrix.one_apply, Prod.mk.injEq, one_apply_eq_self]
  rw [Finset.sum_eq_single (s i), Finset.sum_eq_single (s j)]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

private lemma akltBondOp_add {L : ℕ} (i j : Fin L) (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    akltBondOp i j (A + B) = akltBondOp i j A + akltBondOp i j B := by
  apply LinearMap.ext; intro ψ; funext s
  simp [akltBondOp_apply, add_mul, sum_add_distrib]

private lemma akltBondOp_smul {L : ℕ} (i j : Fin L) (z : ℂ) (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    akltBondOp i j (z • A) = z • akltBondOp i j A := by
  apply LinearMap.ext; intro ψ; funext s
  simp only [akltBondOp_apply, Matrix.smul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The involution `(s, b, c) ↦ (s[i ↦ b, j ↦ c], s i, s j)`. -/
private def bondSwap {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Equiv.Perm (SpinOneConfig L × Fin 3 × Fin 3) :=
  Function.Involutive.toPerm (fun t => (update (update t.1 i t.2.1) j t.2.2, t.1 i, t.1 j)) (by
    rintro ⟨s, b, c⟩
    simp only [upd_i hij, upd_j, update4 hij, update_eq_self])

private lemma akltBondOp_adjoint {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (φ ψ : SpinOneConfig L → ℂ) :
    ∑ s, star (φ s) * akltBondOp i j A ψ s = ∑ s, star (akltBondOp i j Aᴴ φ s) * ψ s := by
  simp only [akltBondOp_apply, mul_sum, star_sum, sum_mul, star_mul', conjTranspose_apply,
    star_star]
  have hL : ∑ s : SpinOneConfig L, ∑ b, ∑ c,
      star (φ s) * (A (s i, s j) (b, c) * ψ (update (update s i b) j c)) =
      ∑ t : SpinOneConfig L × Fin 3 × Fin 3,
        star (φ t.1) * (A (t.1 i, t.1 j) (t.2.1, t.2.2) * ψ (update (update t.1 i t.2.1) j t.2.2)) := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  have hR : ∑ s : SpinOneConfig L, ∑ b, ∑ c,
      A (b, c) (s i, s j) * star (φ (update (update s i b) j c)) * ψ s =
      ∑ t : SpinOneConfig L × Fin 3 × Fin 3,
        A (t.2.1, t.2.2) (t.1 i, t.1 j) * star (φ (update (update t.1 i t.2.1) j t.2.2)) * ψ t.1 := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  rw [hL, hR, ← Equiv.sum_comp (bondSwap hij)]
  refine sum_congr rfl fun ⟨s, b, c⟩ _ => ?_
  have he : bondSwap hij (s, b, c) = (update (update s i b) j c, s i, s j) := rfl
  rw [he]
  simp only [upd_i hij, upd_j, update4 hij, update_eq_self]
  ring

private lemma bond_expect_nonneg {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    {P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hH : Pᴴ = P) (hI : P * P = P)
    (ψ : SpinOneConfig L → ℂ) : 0 ≤ ∑ s, star (ψ s) * akltBondOp i j P ψ s := by
  have h : akltBondOp i j P = akltBondOp i j Pᴴ * akltBondOp i j P := by
    rw [← akltBondOp_mul hij, hH, hI]
  rw [h, mul_apply_eq_comp, akltBondOp_adjoint hij, conjTranspose_conjTranspose]
  exact sum_nonneg fun s _ => star_mul_self_nonneg _

private lemma finRotate_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : i ≠ finRotate L i := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  intro h
  have := congrArg Fin.val h
  rw [coe_finRotate] at this
  split_ifs at this with hl
  · subst hl; simp at this
  · omega

/-- **Positivity.** For `L ≥ 2`, `⟨ψ, H ψ⟩ ≥ 0` for every state (in particular it is real). -/
theorem akltHam_expect_nonneg {L : ℕ} (hL : 2 ≤ L) (ψ : SpinOneConfig L → ℂ) :
    0 ≤ ∑ s, star (ψ s) * akltHam L ψ s := by
  simp only [akltHam, LinearMap.sum_apply, Finset.sum_apply, mul_sum]
  rw [Finset.sum_comm]
  exact sum_nonneg fun i _ =>
    bond_expect_nonneg (finRotate_ne hL i) spinTwoProj_conjTranspose spinTwoProj_mul_self ψ

/-- **Spin form of the Hamiltonian.** For `L ≥ 2`,
`H = Σ_i [½ S_i·S_{i+1} + (1/6)(S_i·S_{i+1})²] + L/3`. -/
theorem akltHam_eq_spinDot {L : ℕ} (hL : 2 ≤ L) :
    akltHam L = ∑ i, ((1 / 2 : ℂ) • akltBondOp i (finRotate L i) spinOneDot +
      (1 / 6 : ℂ) • (akltBondOp i (finRotate L i) spinOneDot *
        akltBondOp i (finRotate L i) spinOneDot)) + ((L : ℂ) / 3) • 1 := by
  simp only [akltHam, spinTwoProj_eq, akltBondOp_add, akltBondOp_smul, akltBondOp_one,
    ← akltBondOp_mul (finRotate_ne hL _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  ring

private lemma sqrt23 : (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) = 2 / 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

private lemma sqrt13 : (Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ) = 1 / 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

private lemma sqrt23_pow : (Real.sqrt (2 / 3) : ℂ) ^ 2 = 2 / 3 := by rw [sq, sqrt23]

private lemma sqrt13_pow : (Real.sqrt (1 / 3) : ℂ) ^ 2 = 1 / 3 := by rw [sq, sqrt13]

private lemma local_zero_aux (a c : ℂ) (ha : a ^ 2 = 2 / 3) (hc : c ^ 2 = 1 / 3) (x y : Fin 3) :
    ∑ b, ∑ d, spinTwoProj (x, y) (b, d) •
      ((![a • !![0, 1; 0, 0], -c • !![1, 0; 0, -1], -a • !![0, 0; 1, 0]] :
          Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) b *
        (![a • !![0, 1; 0, 0], -c • !![1, 0; 0, -1], -a • !![0, 0; 1, 0]] :
          Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) d) = 0 := by
  ext p q
  simp only [Matrix.sum_apply, spinTwoProj_apply, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases x <;> fin_cases y <;> fin_cases p <;> fin_cases q <;>
    simp [p2T] <;> ring_nf <;> simp only [ha, hc] <;> norm_num

/-- The two-site AKLT tensor has no spin-2 component. -/
private lemma local_zero (x y : Fin 3) :
    ∑ b, ∑ c, spinTwoProj (x, y) (b, c) • (akltA b * akltA c) = 0 :=
  local_zero_aux _ _ sqrt23_pow sqrt13_pow x y

private lemma bond_trace_zero {L : ℕ} {i j : Fin L} (hij : i ≠ j) (rest : List (Fin L))
    (hi : i ∉ rest) (hj : j ∉ rest) :
    akltBondOp i j spinTwoProj
      (fun s => trace (((i :: j :: rest).map fun k => akltA (s k)).prod)) = 0 := by
  funext s
  simp only [akltBondOp_apply, List.map_cons, List.prod_cons, upd_i hij, upd_j, Pi.zero_apply]
  have hrest : ∀ b c, (rest.map fun k => akltA (update (update s i b) j c k)) =
      rest.map fun k => akltA (s k) := by
    intro b c; apply List.map_congr_left; intro k hk
    rw [update_of_ne (ne_of_mem_of_not_mem hk hj), update_of_ne (ne_of_mem_of_not_mem hk hi)]
  simp only [hrest]
  set R := (rest.map fun k => akltA (s k)).prod
  have h : ∑ b, ∑ c, spinTwoProj (s i, s j) (b, c) * trace (akltA b * (akltA c * R)) =
      trace ((∑ b, ∑ c, spinTwoProj (s i, s j) (b, c) • (akltA b * akltA c)) * R) := by
    simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Matrix.mul_assoc,
      smul_eq_mul]
  rw [h, local_zero, Matrix.zero_mul, trace_zero]

private lemma trace_prod_rotate (l : List (Matrix (Fin 2) (Fin 2) ℂ)) (n : ℕ) :
    trace (l.rotate n).prod = trace l.prod := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, trace_mul_comm, ← List.prod_append,
    List.take_append_drop]

/-- **Local annihilation.** For `L ≥ 2`, every bond projector `P₂(i, i + 1)` annihilates the
valence-bond-solid state. -/
theorem akltBondOp_akltState {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    akltBondOp i (finRotate L i) spinTwoProj (akltState L) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  set r := (List.finRange (n + 2)).rotate i.val with hr_def
  have hlen : r.length = n + 2 := by simp [r]
  have h0 : r[0]'(by omega) = i := by
    simp only [r, List.getElem_rotate, List.getElem_finRange, List.length_finRange]
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  have h1 : r[1]'(by omega) = finRotate (n + 2) i := by
    simp only [r, List.getElem_rotate, List.getElem_finRange, List.length_finRange]
    ext; rw [coe_finRotate]; split_ifs with hl
    · subst hl; simp; rw [show 1 + (n + 1) = n + 2 by omega, Nat.mod_self]
    · have := Fin.val_lt_last hl; simp; rw [Nat.mod_eq_of_lt (by omega)]; ring
  obtain ⟨rest, hr⟩ : ∃ rest, r = i :: finRotate (n + 2) i :: rest := by
    rcases hrr : r with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hrr] at hlen
    · simp [hrr] at hlen
    · refine ⟨rest, ?_⟩
      simp only [hrr, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      rw [h0, h1]
  have hnd : r.Nodup := List.nodup_rotate.mpr (List.nodup_finRange _)
  have hstate : akltState (n + 2) = fun s => trace ((r.map fun k => akltA (s k)).prod) := by
    funext s
    simp only [akltState, List.ofFn_eq_map, r, List.map_rotate, trace_prod_rotate]
  rw [hstate]
  rw [hr] at hnd ⊢
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact bond_trace_zero (finRotate_ne (by omega) i) rest hnd.1.2 hnd.2.1

/-- For `L ≥ 2`, the valence-bond-solid state has `H ψ = 0`. -/
theorem akltHam_akltState {L : ℕ} (hL : 2 ≤ L) : akltHam L (akltState L) = 0 := by
  simp only [akltHam, LinearMap.sum_apply, akltBondOp_akltState hL, Finset.sum_const_zero]

private lemma projE_mul_pow (n : ℕ) :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
      !![1, 0; 0, 0] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih]
    ext p q; fin_cases p <;> fin_cases q <;> simp

/-- For `L ≥ 2`, the valence-bond-solid state is not the zero vector. -/
theorem akltState_ne_zero {L : ℕ} (hL : 2 ≤ L) : akltState L ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  intro h
  have hs := congrFun h (Fin.cons 0 (Fin.cons 2 fun _ => 1))
  simp only [akltState, List.ofFn_succ, List.prod_cons, Pi.zero_apply, Fin.cons_zero,
    Fin.cons_succ, List.ofFn_const, List.prod_replicate] at hs
  have hA02 : akltA 0 * akltA 2 = (-(2 / 3) : ℂ) • !![1, 0; 0, 0] := by
    show ((Real.sqrt (2 / 3) : ℂ) • !![0, 1; 0, 0]) * ((-(Real.sqrt (2 / 3) : ℂ)) • !![0, 0; 1, 0]) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg, sqrt23]
    congr 1; ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply]
  have hA1 : akltA 1 = (-(Real.sqrt (1 / 3) : ℂ)) • !![1, 0; 0, -1] := rfl
  rw [← Matrix.mul_assoc, hA02, hA1, smul_pow, Matrix.smul_mul, Matrix.mul_smul, projE_mul_pow,
    trace_smul, trace_smul] at hs
  simp [Matrix.trace_fin_two] at hs

/-- **Exact ground state.** For `L ≥ 2`, the valence-bond-solid state is a nonzero zero-energy
eigenvector of `H`, and `0` is the minimum of the quadratic form of `H`. -/
theorem akltState_groundState {L : ℕ} (hL : 2 ≤ L) :
    akltState L ≠ 0 ∧ akltHam L (akltState L) = 0 ∧
      ∀ ψ : SpinOneConfig L → ℂ, 0 ≤ ∑ s, star (ψ s) * akltHam L ψ s :=
  ⟨akltState_ne_zero hL, akltHam_akltState hL, akltHam_expect_nonneg hL⟩


-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-13 restore: uniqueness of the AKLT ground state on the ring

For `L ≥ 3` every zero-energy vector of the periodic AKLT Hamiltonian, equivalently every vector
with `⟨ψ, H ψ⟩ = 0` (the minimum), is a multiple of the valence-bond-solid state. At `L = 2` the
two bonds coincide and the statement fails (the kernel of one `P₂` is four-dimensional; not formalized), so
`L ≥ 3` is needed. The spectral gap above the ground state, uniform in `L`, is not covered.

*Proof.* `⟨ψ, H ψ⟩ = Σ_i ‖P₂(i, i + 1) ψ‖²`, so every bond projector annihilates `ψ`. A two-site
amplitude `φ` with `P₂ φ = 0` has vanishing overlaps with the five vectors `|2, M⟩`
(`NoSpinTwo`), and then `φ(p, q) = Σ_ij C_ij (A^p A^q)_ij` for an explicit `C`
(`two_site_rep`). Induction along the open chain `0, 1, …, L − 1` (`PrefixRep`): if
`ψ(s) = Σ_ij X(s)_ij (A^{s_0} ⋯ A^{s_{k−1}})_ij` with `X` depending only on the sites `≥ k`, the
bond `(k − 1, k)` evaluated on configurations whose first `k − 1` sites read `0, …, 0, ±1`
(prefix products `∝ A^{+1}` and `∝ A^{−1}`) forces `X(s)` to be `Y (A^{s_k})ᵀ` with
`Y = Σ_y X(s[k ↦ y]) A^y` (`step_local`), so the representation extends to `k + 1`. At `k = L`
the boundary matrix `X` is constant, and the closing bond `(L − 1, 0)` on configurations whose
middle sites read `0, …, 0, +1` forces `X` to be a multiple of the identity (`close_local`), so
`ψ(s) = X₀₀ Tr(A^{s_0} ⋯ A^{s_{L−1}})`. The three local statements are finite linear algebra in
`a = √(2/3)`, `c = √(1/3)`, closed by explicit linear combinations of the `NoSpinTwo`
equations and of `a² = 2/3`, `c² = 1/3`.
-/

/-- The five Clebsch–Gordan overlaps `⟨2, M|φ⟩` of a two-site amplitude vanish. -/
private def NoSpinTwo (φ : Fin 3 → Fin 3 → ℂ) : Prop :=
  φ 0 0 = 0 ∧ φ 0 1 + φ 1 0 = 0 ∧ φ 0 2 + 2 * φ 1 1 + φ 2 0 = 0 ∧ φ 1 2 + φ 2 1 = 0 ∧ φ 2 2 = 0

/-- The AKLT tensors with the two normalisations `a = √(2/3)`, `c = √(1/3)` kept abstract. -/
private noncomputable def mpsA (a c : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![a • !![0, 1; 0, 0], -c • !![1, 0; 0, -1], -a • !![0, 0; 1, 0]]

private lemma akltA_eq_mpsA : akltA = mpsA (Real.sqrt (2 / 3) : ℂ) (Real.sqrt (1 / 3) : ℂ) := rfl

private noncomputable def twoSiteCoef (a c : ℂ) (φ : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(3 / 2) * φ 0 2, 9 / 2 * a * c * φ 0 1; -(9 / 2) * a * c * φ 1 2, -(3 / 2) * φ 2 0]

private lemma two_site_rep (a c : ℂ) (ha : a ^ 2 = 2 / 3) (hc : c ^ 2 = 1 / 3)
    (φ : Fin 3 → Fin 3 → ℂ) (hφ : NoSpinTwo φ) (p q : Fin 3) :
    φ p q = ∑ i, ∑ j, twoSiteCoef a c φ i j * (mpsA a c p * mpsA a c q) i j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hφ
  fin_cases p <;> fin_cases q <;>
    simp only [twoSiteCoef, Fin.sum_univ_two, Matrix.mul_apply, mpsA, Matrix.smul_apply,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (1) * h1
  · linear_combination (-9*c^2*φ 0 1/2) * ha + (-3*φ 0 1) * hc
  · linear_combination (-3*φ 0 2/2) * ha
  · linear_combination (1) * h2 + (9*c^2*φ 0 1/2) * ha + (3*φ 0 1) * hc
  · linear_combination (1/2) * h3 + (3*φ 0 2/2 + 3*φ 2 0/2) * hc
  · linear_combination (-9*c^2*φ 1 2/2) * ha + (-3*φ 1 2) * hc
  · linear_combination (-3*φ 2 0/2) * ha
  · linear_combination (1) * h4 + (9*c^2*φ 1 2/2) * ha + (3*φ 1 2) * hc
  · linear_combination (1) * h5

/-- `(p, x) ↦ Σ_ij X(x)_ij (W A^p)_ij`. -/
private noncomputable def stepAmp (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) (p x : Fin 3) : ℂ :=
  ∑ i, ∑ j, X x i j * (W * A p) i j

private lemma step_local (a c : ℂ) (ha : a ^ 2 = 2 / 3) (hc : c ^ 2 = 1 / 3)
    (X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : NoSpinTwo (stepAmp (mpsA a c) X (mpsA a c 0)))
    (hm : NoSpinTwo (stepAmp (mpsA a c) X (mpsA a c 2))) (x : Fin 3) :
    X x = (∑ y, X y * mpsA a c y) * (mpsA a c x)ᵀ := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := hm
  simp only [stepAmp, Fin.sum_univ_two, Matrix.mul_apply, mpsA, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul,
    Fin.isValue] at hp1 hp2 hp3 hp4 hp5 hm1 hm2 hm3 hm4 hm5
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, mpsA, Matrix.smul_apply,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul, Matrix.transpose_apply,
    Matrix.add_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-1/2) * hp3 + (-3*X 0 0 0/2) * ha
  · linear_combination (9*a*c/2) * hp2 + (-9*X 0 0 1*c^2/2) * ha + (-3*X 0 0 1) * hc
  · linear_combination (3*a*c/2) * hm2 + (-3*X 0 1 0*c^2/2 - X 0 1 0 + 3*X 1 1 1*a*c/2) * ha + (-X 0 1 0) * hc
  · linear_combination (-3/2) * hm1 + (-3*X 0 1 1/2) * ha
  · linear_combination (-1) * hp4 + (-X 1 0 0) * ha + (-X 1 0 0) * hc
  · linear_combination (3*a*c/2) * hp3 + (3*X 0 0 0*a*c/2 - 3*X 1 0 1*c^2) * ha + (-3*X 1 0 1) * hc
  · linear_combination (3*a*c/2) * hm3 + (-3*X 1 1 0*c^2 + 3*X 2 1 1*a*c/2) * ha + (-3*X 1 1 0) * hc
  · linear_combination (-1) * hm2 + (-X 1 1 1) * ha + (-X 1 1 1) * hc
  · linear_combination (-3/2) * hp5 + (-3*X 2 0 0/2) * ha
  · linear_combination (3*a*c/2) * hp4 + (3*X 1 0 0*a*c/2 - 3*X 2 0 1*c^2/2 - X 2 0 1) * ha + (-X 2 0 1) * hc
  · linear_combination (9*a*c/2) * hm4 + (-9*X 2 1 0*c^2/2) * ha + (-3*X 2 1 0) * hc
  · linear_combination (-1/2) * hm3 + (-3*X 2 1 1/2) * ha

/-- `(x, p) ↦ Σ_ij X_ij (A^p M A^x)_ij`. -/
private noncomputable def closeAmp (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (X M : Matrix (Fin 2) (Fin 2) ℂ) (x p : Fin 3) : ℂ :=
  ∑ i, ∑ j, X i j * (A p * M * A x) i j

private lemma close_local (a c : ℂ) (ha : a ^ 2 = 2 / 3) (hc : c ^ 2 = 1 / 3)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hp : NoSpinTwo (closeAmp (mpsA a c) X (mpsA a c 0))) :
    X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 = X 1 1 := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  simp only [closeAmp, Fin.sum_univ_two, Matrix.mul_apply, mpsA, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul,
    Fin.isValue] at hp1 hp2 hp3 hp4 hp5
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-9*a/4) * hp3 + (-9*X 0 1*c^2/2) * ha + (-3*X 0 1) * hc
  · linear_combination (9*a/4) * hp5 + (-9*X 1 0*a^2/4 - 3*X 1 0/2) * ha
  · linear_combination (9*c/2) * hp4 + (-9*X 0 0*c^2/2 + 9*X 1 1*c^2/2) * ha + (-3*X 0 0 + 3*X 1 1) * hc

private lemma noSpinTwo_of_smul {φ : Fin 3 → Fin 3 → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : NoSpinTwo fun p x => z * φ p x) : NoSpinTwo φ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  have k : ∀ w : ℂ, z * w = 0 → w = 0 := fun w hw => (mul_eq_zero.mp hw).resolve_left hz
  exact ⟨k _ h1, k _ (by linear_combination h2), k _ (by linear_combination h3),
    k _ (by linear_combination h4), k _ h5⟩

private lemma stepAmp_smul (A X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℂ) : stepAmp A X (z • W) = fun p x => z * stepAmp A X W p x := by
  funext p x
  simp only [stepAmp, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma closeAmp_smul (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (X M : Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℂ) : closeAmp A X (z • M) = fun x p => z * closeAmp A X M x p := by
  funext x p
  simp only [closeAmp, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma mpsA_one_pow_zero (a c : ℂ) (n : ℕ) :
    mpsA a c 1 ^ n * mpsA a c 0 = (-c) ^ n • mpsA a c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : mpsA a c 1 * mpsA a c 0 = (-c) • mpsA a c 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mpsA, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ, Matrix.mul_assoc, h1, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm]

private lemma mpsA_one_pow_two (a c : ℂ) (n : ℕ) :
    mpsA a c 1 ^ n * mpsA a c 2 = c ^ n • mpsA a c 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : mpsA a c 1 * mpsA a c 2 = c • mpsA a c 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mpsA, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ, Matrix.mul_assoc, h1, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm]

private lemma sum_mul_transpose (Y M P : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ∑ j, (Y * Mᵀ) i j * P i j = ∑ i, ∑ j, Y i j * (P * M) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

private lemma sqrt13_ne : (Real.sqrt (1 / 3) : ℂ) ≠ 0 := by
  intro h
  have := sqrt13_pow
  rw [h] at this
  norm_num at this

/-- A bond projector with `P₂(i, j) ψ = 0` leaves no spin-2 component on any two-site slice. -/
private lemma noSpinTwo_of_bond {L : ℕ} {i j : Fin L} (hij : i ≠ j) {ψ : SpinOneConfig L → ℂ}
    (h : akltBondOp i j spinTwoProj ψ = 0) (s : SpinOneConfig L) :
    NoSpinTwo fun b c => ψ (update (update s i b) j c) := by
  have key : ∀ x y : Fin 3, ∑ b, ∑ c, p2T x y b c * ψ (update (update s i b) j c) = 0 := by
    intro x y
    have hxy := congrFun h (update (update s i x) j y)
    simp only [akltBondOp_apply, upd_i hij, upd_j, update4 hij, spinTwoProj_apply,
      Pi.zero_apply] at hxy
    exact hxy
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k12 := key 1 2
  have k22 := key 2 2
  simp only [Fin.sum_univ_three, p2T] at k00 k01 k02 k12 k22
  norm_num at k00 k01 k02 k12 k22
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · linear_combination k00
  · linear_combination 2 * k01
  · linear_combination 6 * k02
  · linear_combination 2 * k12
  · linear_combination k22

/-- `⟨ψ, P₂(i, j) ψ⟩ = 0` forces `P₂(i, j) ψ = 0`. -/
private lemma bond_eq_zero_of_expect {L : ℕ} {i j : Fin L} (hij : i ≠ j) (ψ : SpinOneConfig L → ℂ)
    (h : ∑ s, star (ψ s) * akltBondOp i j spinTwoProj ψ s = 0) :
    akltBondOp i j spinTwoProj ψ = 0 := by
  have hsq : akltBondOp i j spinTwoProj =
      akltBondOp i j spinTwoProjᴴ * akltBondOp i j spinTwoProj := by
    rw [← akltBondOp_mul hij, spinTwoProj_conjTranspose, spinTwoProj_mul_self]
  rw [hsq, mul_apply_eq_comp, akltBondOp_adjoint hij, conjTranspose_conjTranspose] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => star_mul_self_nonneg
    (akltBondOp i j spinTwoProj ψ s)).mp h
  funext s
  rcases mul_eq_zero.mp (hz s (Finset.mem_univ _)) with h0 | h0
  · exact star_eq_zero.mp h0
  · exact h0

/-- The ordered product `A^{s_0} ⋯ A^{s_{k−1}}` of the first `k` site tensors. -/
private noncomputable def prefixProd {L : ℕ} (s : SpinOneConfig L) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => prefixProd s k * if h : k < L then akltA (s ⟨k, h⟩) else 1

private lemma prefixProd_succ {L : ℕ} (s : SpinOneConfig L) {k : ℕ} (hk : k < L) :
    prefixProd s (k + 1) = prefixProd s k * akltA (s ⟨k, hk⟩) := by
  simp only [prefixProd, hk, ↓reduceDIte]

private lemma prefixProd_congr {L : ℕ} {s s' : SpinOneConfig L} {k : ℕ}
    (h : ∀ i : Fin L, i.val < k → s i = s' i) : prefixProd s k = prefixProd s' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixProd, prefixProd, ih fun i hi => h i (by omega)]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (by simp)]
    · rfl

private lemma prefixProd_ones {L : ℕ} (s : SpinOneConfig L) (lo n : ℕ) (hn : lo + n ≤ L)
    (h1 : ∀ i : Fin L, lo ≤ i.val → i.val < lo + n → s i = 1) :
    prefixProd s (lo + n) = prefixProd s lo * akltA 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, prefixProd_succ s (by omega), ih (by omega) fun i h1' h2' => h1 i h1' (by omega),
      h1 ⟨lo + n, by omega⟩ (by simp) (by simp), pow_succ, Matrix.mul_assoc]

private lemma prefixProd_full {L : ℕ} (s : SpinOneConfig L) :
    prefixProd s L = (List.ofFn fun i => akltA (s i)).prod := by
  have key : ∀ k (hk : k ≤ L),
      prefixProd s k = (List.ofFn fun i : Fin k => akltA (s (Fin.castLE hk i))).prod := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [prefixProd_succ s hk, ih (by omega), List.ofFn_succ', List.prod_concat]
      rfl
  exact key L le_rfl

/-- `ψ(s) = Σ_ij X(s)_ij (A^{s_0} ⋯ A^{s_{k−1}})_ij` with `X(s)` depending only on sites `≥ k`. -/
private def PrefixRep {L : ℕ} (ψ : SpinOneConfig L → ℂ) (k : ℕ) : Prop :=
  ∃ X : SpinOneConfig L → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ s s', (∀ i : Fin L, k ≤ i.val → s i = s' i) → X s = X s') ∧
    ∀ s, ψ s = ∑ i, ∑ j, X s i j * prefixProd s k i j

private lemma update_update_agree {L : ℕ} {s s' : SpinOneConfig L} {i j : Fin L} {k : ℕ}
    (hcov : ∀ l : Fin L, l.val < k → l = i ∨ l = j) (h : ∀ l : Fin L, k ≤ l.val → s l = s' l)
    (b c : Fin 3) : update (update s i b) j c = update (update s' i b) j c := by
  funext l
  by_cases hlj : l = j
  · subst hlj; simp
  by_cases hli : l = i
  · subst hli; simp [hlj]
  rw [update_of_ne hlj, update_of_ne hli, update_of_ne hlj, update_of_ne hli]
  refine h l ?_
  by_contra hl
  rcases hcov l (by omega) with e | e
  · exact hli e
  · exact hlj e

private lemma prefixRep_two {L : ℕ} (hL : 2 ≤ L) {ψ : SpinOneConfig L → ℂ}
    (h01 : akltBondOp (⟨0, by omega⟩ : Fin L) ⟨1, by omega⟩ spinTwoProj ψ = 0) :
    PrefixRep ψ 2 := by
  set i0 : Fin L := ⟨0, by omega⟩
  set i1 : Fin L := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨fun s => twoSiteCoef (Real.sqrt (2 / 3) : ℂ) (Real.sqrt (1 / 3) : ℂ)
    (fun b d => ψ (update (update s i0 b) i1 d)), ?_, ?_⟩
  · intro s s' h
    have hcov : ∀ l : Fin L, l.val < 2 → l = i0 ∨ l = i1 := fun l hl => by
      by_cases h0 : l.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by simp only [i1]; omega))
    have hu := update_update_agree hcov h
    simp only [hu]
  · intro s
    have hrep := two_site_rep _ _ sqrt23_pow sqrt13_pow _ (noSpinTwo_of_bond hne h01 s) (s i0) (s i1)
    simp only [update_eq_self] at hrep
    rw [hrep, prefixProd_succ s (k := 1) (by omega), prefixProd_succ s (k := 0) (by omega)]
    simp only [prefixProd, Matrix.one_mul, akltA_eq_mpsA]
    rfl

private lemma prefixRep_succ {L n : ℕ} (hk : n + 2 < L) {ψ : SpinOneConfig L → ℂ}
    (hbond : akltBondOp (⟨n + 1, by omega⟩ : Fin L) ⟨n + 2, hk⟩ spinTwoProj ψ = 0)
    (hrep : PrefixRep ψ (n + 2)) : PrefixRep ψ (n + 3) := by
  obtain ⟨X, hXdep, hψ⟩ := hrep
  set ik : Fin L := ⟨n + 2, hk⟩
  set im : Fin L := ⟨n + 1, by omega⟩
  have hne : im ≠ ik := by simp [im, ik, Fin.ext_iff]
  refine ⟨fun s => ∑ y, X (update s ik y) * akltA y, ?_, ?_⟩
  · intro s s' h
    have hX : ∀ y, X (update s ik y) = X (update s' ik y) := fun y => hXdep _ _ fun i hi => by
      by_cases hik : i = ik
      · subst hik; simp
      · rw [update_of_ne hik, update_of_ne hik]
        exact h i (by have : i.val ≠ n + 2 := fun e => hik (Fin.ext e); omega)
    simp only [hX]
  · intro s
    set Xf : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun y => X (update s ik y)
    -- the slice of bond `(n + 1, n + 2)` at a configuration with prefix `1, …, 1, w`
    have hslice : ∀ w : Fin 3,
        NoSpinTwo (stepAmp akltA Xf (akltA 1 ^ n * akltA w)) := by
      intro w
      set r : SpinOneConfig L := fun i => if i.val < n then 1 else if i.val = n then w else s i
      have h := noSpinTwo_of_bond hne hbond r
      convert h using 1
      funext p x
      rw [hψ]
      have hX : X (update (update r im p) ik x) = Xf x := hXdep _ _ fun i hi => by
        by_cases hik : i = ik
        · subst hik; simp
        · have him : i ≠ im := fun e => by subst e; simp [im] at hi
          rw [update_of_ne hik, update_of_ne him, update_of_ne hik]
          have : ¬ i.val < n := by omega
          have : i.val ≠ n := by omega
          simp [r, *]
      have hP : prefixProd (update (update r im p) ik x) (n + 2) =
          akltA 1 ^ n * akltA w * akltA p := by
        rw [prefixProd_succ _ (k := n + 1) (by omega)]
        have hm : update (update r im p) ik x ⟨n + 1, by omega⟩ = p := by
          rw [update_of_ne (by simp [ik, Fin.ext_iff]), show (⟨n + 1, _⟩ : Fin L) = im from rfl,
            update_self]
        rw [hm, prefixProd_succ _ (k := n) (by omega)]
        have hw : update (update r im p) ik x ⟨n, by omega⟩ = w := by
          rw [update_of_ne (by simp [ik, Fin.ext_iff]), update_of_ne (by simp [im, Fin.ext_iff])]
          simp [r]
        rw [hw]
        have hones := prefixProd_ones (update (update r im p) ik x) 0 n (by omega) fun i _ hi => by
          rw [update_of_ne (by simp [ik, Fin.ext_iff]; omega),
            update_of_ne (by simp [im, Fin.ext_iff]; omega)]
          simp [r, show i.val < n by omega]
        rw [zero_add] at hones
        rw [hones]
        simp only [prefixProd, Matrix.one_mul]
      rw [hX, hP]
      rfl
    have hp : NoSpinTwo (stepAmp akltA Xf (akltA 0)) := by
      have h := hslice 0
      rw [akltA_eq_mpsA, mpsA_one_pow_zero, stepAmp_smul] at h
      exact noSpinTwo_of_smul (pow_ne_zero _ (neg_ne_zero.mpr sqrt13_ne)) h
    have hm : NoSpinTwo (stepAmp akltA Xf (akltA 2)) := by
      have h := hslice 2
      rw [akltA_eq_mpsA, mpsA_one_pow_two, stepAmp_smul] at h
      exact noSpinTwo_of_smul (pow_ne_zero _ sqrt13_ne) h
    have hloc := step_local _ _ sqrt23_pow sqrt13_pow Xf hp hm (s ik)
    have hXs : X s = Xf (s ik) := by simp [Xf]
    rw [hψ s, hXs, hloc, sum_mul_transpose, prefixProd_succ s hk]
    rfl

private lemma prefixRep_close {m : ℕ} {ψ : SpinOneConfig (m + 3) → ℂ}
    (hbond : akltBondOp (⟨m + 2, by omega⟩ : Fin (m + 3)) 0 spinTwoProj ψ = 0)
    (hrep : PrefixRep ψ (m + 3)) : ∃ c : ℂ, ψ = c • akltState (m + 3) := by
  obtain ⟨X, hXdep, hψ⟩ := hrep
  set X0 := X fun _ => 0
  have hconst : ∀ s, X s = X0 := fun s => hXdep _ _ fun i hi => absurd i.isLt (by omega)
  set il : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hne : il ≠ 0 := by simp [il, Fin.ext_iff]
  have hslice : NoSpinTwo (closeAmp akltA X0 (akltA 1 ^ m * akltA 0)) := by
    set r : SpinOneConfig (m + 3) := fun i => if i.val = m + 1 then 0 else 1
    have h := noSpinTwo_of_bond hne hbond r
    convert h using 1
    funext x p
    rw [hψ, hconst]
    have hP : prefixProd (update (update r il x) 0 p) (m + 3) =
        akltA p * (akltA 1 ^ m * akltA 0) * akltA x := by
      rw [prefixProd_succ _ (k := m + 2) (by omega), prefixProd_succ _ (k := m + 1) (by omega)]
      have hx : update (update r il x) 0 p ⟨m + 2, by omega⟩ = x := by
        rw [update_of_ne (by simp [Fin.ext_iff]), show (⟨m + 2, _⟩ : Fin (m + 3)) = il from rfl,
          update_self]
      have h0 : update (update r il x) 0 p ⟨m + 1, by omega⟩ = 0 := by
        rw [update_of_ne (by simp [Fin.ext_iff]), update_of_ne (by simp [il, Fin.ext_iff])]
        simp [r]
      rw [hx, h0]
      have hones := prefixProd_ones (update (update r il x) 0 p) 1 m (by omega) fun i h1 h2 => by
        have hi0 : i ≠ 0 := fun e => by rw [e] at h1; simp at h1
        have hil : i ≠ il := fun e => by rw [e] at h2; simp only [il] at h2; omega
        rw [update_of_ne hi0, update_of_ne hil]
        simp [r, show i.val ≠ m + 1 by omega]
      rw [add_comm m 1, hones, prefixProd_succ _ (k := 0) (by omega)]
      simp only [prefixProd, Matrix.one_mul, Matrix.mul_assoc]
      rfl
    rw [hP]
    rfl
  have hp : NoSpinTwo (closeAmp akltA X0 (akltA 0)) := by
    rw [akltA_eq_mpsA, mpsA_one_pow_zero, closeAmp_smul] at hslice
    exact noSpinTwo_of_smul (pow_ne_zero _ (neg_ne_zero.mpr sqrt13_ne)) hslice
  obtain ⟨h01, h10, hdiag⟩ := close_local _ _ sqrt23_pow sqrt13_pow X0 hp
  refine ⟨X0 0 0, ?_⟩
  funext s
  rw [hψ, hconst, prefixProd_full]
  simp only [Pi.smul_apply, smul_eq_mul, akltState, Matrix.trace_fin_two, Fin.sum_univ_two, h01, h10,
    ← hdiag]
  ring

/-- **Uniqueness of the AKLT ground state.** On the periodic ring of `L ≥ 3` spin-1 sites, every
vector with zero energy expectation `⟨ψ, H ψ⟩ = 0` (the minimum, by `akltHam_expect_nonneg`) is a
multiple of the valence-bond-solid state. -/
theorem akltState_unique {L : ℕ} (hL : 3 ≤ L) (ψ : SpinOneConfig L → ℂ)
    (hψ : ∑ s, star (ψ s) * akltHam L ψ s = 0) : ∃ c : ℂ, ψ = c • akltState L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
  have hbond : ∀ i : Fin (m + 3), akltBondOp i (finRotate (m + 3) i) spinTwoProj ψ = 0 := by
    have hsplit : ∑ s, star (ψ s) * akltHam (m + 3) ψ s =
        ∑ i, ∑ s, star (ψ s) * akltBondOp i (finRotate (m + 3) i) spinTwoProj ψ s := by
      simp only [akltHam, LinearMap.sum_apply, Finset.sum_apply, mul_sum]
      rw [Finset.sum_comm]
    rw [hsplit] at hψ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      bond_expect_nonneg (finRotate_ne (by omega) i) spinTwoProj_conjTranspose
        spinTwoProj_mul_self ψ).mp hψ
    exact fun i => bond_eq_zero_of_expect (finRotate_ne (by omega) i) ψ (hz i (Finset.mem_univ _))
  have hrot : ∀ (k : ℕ) (hk : k + 1 < m + 3),
      finRotate (m + 3) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
    intro k hk
    ext
    rw [coe_finRotate_of_ne_last]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hopen : ∀ (k : ℕ) (hk : k + 1 < m + 3),
      akltBondOp (⟨k, by omega⟩ : Fin (m + 3)) ⟨k + 1, hk⟩ spinTwoProj ψ = 0 := by
    intro k hk
    rw [← hrot k hk]
    exact hbond _
  have hreps : ∀ n, n ≤ m + 1 → PrefixRep ψ (n + 2) := by
    intro n
    induction n with
    | zero => intro _; exact prefixRep_two (by omega) (hopen 0 (by omega))
    | succ n ih =>
      intro hn
      exact prefixRep_succ (by omega) (hopen (n + 1) (by omega)) (ih (by omega))
  have hlast : finRotate (m + 3) ⟨m + 2, by omega⟩ = 0 := by
    have : (⟨m + 2, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
    rw [this, finRotate_last]
  have hclose := hbond ⟨m + 2, by omega⟩
  rw [hlast] at hclose
  exact prefixRep_close hclose (hreps (m + 1) le_rfl)

/-- **Kernel of the AKLT Hamiltonian.** For `L ≥ 3`, `H ψ = 0` if and only if `ψ` is a multiple of
the valence-bond-solid state: the zero-energy ground state of the ring is unique. -/
theorem akltHam_eq_zero_iff {L : ℕ} (hL : 3 ≤ L) (ψ : SpinOneConfig L → ℂ) :
    akltHam L ψ = 0 ↔ ∃ c : ℂ, ψ = c • akltState L := by
  constructor
  · intro h
    refine akltState_unique hL ψ ?_
    simp [h]
  · rintro ⟨c, rfl⟩
    rw [map_smul, akltHam_akltState (by omega), smul_zero]

end Coelestis.CondensedMatter
