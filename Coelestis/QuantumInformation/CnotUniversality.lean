import Coelestis.QuantumInformation.TwoLevelUniversality
import Coelestis.QuantumInformation.GottesmanKnill

/-!
# QI-132 · Exact universality of CNOT and single-qubit gates (proof)

Proofs of the statements in `CoelestisStatements/QuantumInformation/CnotUniversality.lean`,
under the same names.

**Theory.** Every unitary on `n ≥ 1` qubits is an exact finite product of CNOT gates and
single-qubit unitaries (Barenco et al. 1995). QI-124 writes any `U ∈ U(2ⁿ)` as a product of
two-level unitaries; here each two-level unitary on `n` qubits is shown to be a product of CNOTs
and single-qubit gates.

**Setting.** As in the statement file: computational basis `Fin n → Fin 2`, `gkSingle` and
`gkCnot` from QI-116, the gate set `cnotSingleGates n` (all single-qubit unitaries and all CNOTs
with distinct control and target), products as `Submonoid.closure`, and two-level unitaries
from QI-124 transported by `toQubitBasis`.

**Proof sketch.**
* Calculus: `gkSingle j A * diagonal f * gkSingle j B` has entry `(k, l)` equal to
  `(A * diagonal (f (k with bit j := ·)) * B) (k j) (l j)` when `k, l` agree off `j`, else `0`;
  CNOT and `X` are permutation matrices, and conjugating a diagonal matrix by an involutive
  permutation matrix permutes its entries.
* Multiply controlled phases: the diagonal matrix with phase `z` (`|z| = 1`) on the states that
  agree with a pattern `c` on a nonempty set `S` of qubits, and `1` elsewhere, is generated.
  For `|S| = 1` it is a single-qubit gate. For `S = {x, t}` take `w² = z`; then
  `[x][t] = ([x] + [t] - [x ⊕ t]) / 2`, with the parity obtained by conjugation with a CNOT
  (and an `X` for a control value `0`). For `|S| ≥ 3`, `S = T ∪ {x, t}`, Barenco's identity
  `[T][x][t] = ([T][t] + [x][t] - ([T] ⊕ [x])[t]) / 2` uses the permutation flipping `x`
  when `T` matches, which is `H_x` times a controlled phase `-1` on `T ∪ {x}` times `H_x`;
  every factor acts on fewer qubits.
* A `2 × 2` unitary is `W diag(d) W*` (an eigenvector completed to a unitary `W`). A two-level
  unitary on basis states differing only in bit `j` is then `W_j D W*_j` with `D` a product of
  two controlled phases on all qubits.
* Two-level unitaries on states `a, b` differing in more bits: pick `j` with `a j ≠ b j`; the
  CNOT with control `j` and target `k` (another differing bit) maps the pair to one differing
  in one bit fewer, and conjugation by it maps two-level unitaries to two-level unitaries.
* With QI-124 every unitary is a product of two-level unitaries, hence of gates.

**Not covered.** Gate counts, approximate universality, ancilla constructions and qudits.

References: Barenco et al., Phys. Rev. A 52, 3457 (1995), doi:10.1103/PhysRevA.52.3457,
arXiv:quant-ph/9503016. Catalogue id: not yet assigned (completes QI-124).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

/-- The gate set: all single-qubit unitaries on any qubit and all CNOTs with distinct control
and target. -/
def cnotSingleGates (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {M | (∃ j : Fin n, ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ, M = gkSingle j G) ∨
    ∃ j t : Fin n, j ≠ t ∧ M = gkCnot j t}

/-- A `2ⁿ × 2ⁿ` matrix indexed by `Fin (2 ^ n)`, read on the qubit basis `Fin n → Fin 2`. -/
def toQubitBasis (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ≃ Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm

/-! ### Single-qubit gate calculus -/

section Calculus

variable {n : ℕ}

private lemma gkSingle_apply (j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (k l : Fin n → Fin 2) :
    gkSingle j A k l = if (∀ i, i ≠ j → k i = l i) then A (k j) (l j) else 0 := by
  classical
  unfold gkSingle gkTensor
  rw [Matrix.of_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have hrest : ∀ i ∈ Finset.univ.erase j,
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A i (k i) (l i) =
        if k i = l i then 1 else 0 := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.one_apply]
  rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
  by_cases h : ∀ i, i ≠ j → k i = l i
  · rw [ite_eq_left h, ite_eq_left (fun i hi => h i (Finset.ne_of_mem_erase hi)), mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun i hi => h' i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)),
      mul_zero]

private lemma eq_update_iff_of_agree {j : Fin n} {k l : Fin n → Fin 2}
    (hkl : ∀ i, i ≠ j → k i = l i) (v : Fin 2) :
    l = Function.update k j v ↔ l j = v := by
  rw [Function.eq_update_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => (hkl i hi).symm⟩⟩

private lemma agree_update (j : Fin n) (k : Fin n → Fin 2) (y : Fin 2) :
    ∀ i, i ≠ j → Function.update k j y i = k i :=
  fun _ hi => Function.update_of_ne hi _ _

private lemma sum_eq_sum_update (k : Fin n → Fin 2) (j : Fin n)
    (F : (Fin n → Fin 2) → ℂ) (hF : ∀ m, ¬ (∀ i, i ≠ j → k i = m i) → F m = 0) :
    ∑ m, F m = ∑ y : Fin 2, F (Function.update k j y) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := Function.update k j)
    (fun y _ y' _ h => Function.update_injective k j h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro m _ hm
  apply hF
  intro hmk
  apply hm
  rw [Finset.mem_image]
  refine ⟨m j, Finset.mem_univ _, ?_⟩
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · rw [Function.update_of_ne hi, hmk i hi]

/-- Sandwich formula: a diagonal matrix between two gates on qubit `j`. -/
private lemma gkSingle_sandwich_apply (j : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (Fin n → Fin 2) → ℂ) (k l : Fin n → Fin 2) :
    (gkSingle j A * diagonal f * gkSingle j B) k l =
      if (∀ i, i ≠ j → k i = l i) then
        (A * diagonal (fun y => f (Function.update k j y)) * B) (k j) (l j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [sum_eq_sum_update k j]
  · have hB : ∀ y, gkSingle j B (Function.update k j y) l =
        if (∀ i, i ≠ j → k i = l i) then B y (l j) else 0 := by
      intro y
      rw [gkSingle_apply, Function.update_self]
      congr 1
      apply propext
      constructor
      · intro h i hi; rw [← h i hi, Function.update_of_ne hi]
      · intro h i hi; rw [Function.update_of_ne hi, h i hi]
    have hA : ∀ y, gkSingle j A k (Function.update k j y) = A (k j) y := by
      intro y
      rw [gkSingle_apply, ite_eq_left (fun i hi => (agree_update j k y i hi).symm),
        Function.update_self]
    simp only [hA, hB]
    by_cases h : ∀ i, i ≠ j → k i = l i
    · rw [ite_eq_left h, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, eq_true h, ite_true]
    · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
  · intro m hm
    rw [gkSingle_apply, ite_eq_right hm, zero_mul, zero_mul]

private lemma gkSingle_diagonal (j : Fin n) (d : Fin 2 → ℂ) :
    gkSingle j (diagonal d) = diagonal (fun k => d (k j)) := by
  classical
  ext k l
  rw [gkSingle_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : ∀ i, i ≠ j → k i = l i
  · rw [ite_eq_left h]
    have hiff : k = l ↔ k j = l j := by
      constructor
      · rintro rfl; rfl
      · intro hj; funext i; by_cases hi : i = j
        · subst hi; exact hj
        · exact h i hi
    by_cases hj : k j = l j
    · rw [ite_eq_left hj, ite_eq_left (hiff.2 hj)]
    · rw [ite_eq_right hj, ite_eq_right (fun e => hj (hiff.1 e))]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (fun i _ => by rw [e]))]

/-! ### Permutation matrices -/

/-- Permutation matrix of a map on basis labels: row `a` has its `1` in column `σ a`. -/
private def pm (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => if b = σ a then 1 else 0

private lemma pm_mul_apply (σ : (Fin n → Fin 2) → (Fin n → Fin 2))
    (N : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (k l : Fin n → Fin 2) :
    (pm σ * N) k l = N (σ k) l := by
  classical
  simp [pm, Matrix.mul_apply]

private lemma mul_pm_apply {σ : (Fin n → Fin 2) → (Fin n → Fin 2)} (hσ : ∀ k, σ (σ k) = k)
    (N : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (k l : Fin n → Fin 2) :
    (N * pm σ) k l = N k (σ l) := by
  classical
  have hiff : ∀ m, (l = σ m) ↔ (m = σ l) := fun m => by
    constructor
    · rintro rfl; rw [hσ]
    · rintro rfl; rw [hσ]
  simp [pm, Matrix.mul_apply, hiff]

private lemma pm_mul_pm (σ τ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    pm σ * pm τ = pm (fun k => τ (σ k)) := by
  ext k l
  rw [pm_mul_apply]
  rfl

private lemma pm_conj_diagonal {σ : (Fin n → Fin 2) → (Fin n → Fin 2)} (hσ : ∀ k, σ (σ k) = k)
    (f : (Fin n → Fin 2) → ℂ) :
    pm σ * diagonal f * pm σ = diagonal (fun k => f (σ k)) := by
  classical
  ext k l
  rw [mul_pm_apply hσ, pm_mul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : k = l
  · subst h; simp
  · rw [ite_eq_right (fun e => h (by rw [← hσ k, e, hσ])), ite_eq_right h]

private lemma gkCnot_eq_pm (j t : Fin n) : gkCnot j t = pm (gkCnotFlip j t) := rfl

/-- The Pauli `X` matrix. -/
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma gkSingle_pauliX (j : Fin n) :
    gkSingle j pauliX = pm (fun k => Function.update k j (k j + 1)) := by
  classical
  ext k l
  rw [gkSingle_apply]
  simp only [pm, Matrix.of_apply]
  by_cases h : ∀ i, i ≠ j → k i = l i
  · rw [ite_eq_left h]
    simp only [eq_update_iff_of_agree h]
    generalize k j = u; generalize l j = v
    fin_cases u <;> fin_cases v <;> simp [pauliX]
  · rw [ite_eq_right h, ite_eq_right]
    intro e
    exact h fun i hi => by rw [e, Function.update_of_ne hi]

/-! ### Two-by-two facts -/

private lemma fin2_add_one_add_one (u : Fin 2) : u + 1 + 1 = u := by
  fin_cases u <;> rfl

private lemma fin2_add_one_eq_iff (u v : Fin 2) : u + 1 = v ↔ ¬ u = v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> simp

private lemma diagonal_mem_unitaryGroup {d : Fin 2 → ℂ} (hd : ∀ y, star (d y) * d y = 1) :
    diagonal d ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> simpa using hd _

private lemma pauliX_mem : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gkHad_mem : gkHad ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact gkHad_unitary

private lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma gkHad_one_gkHad :
    gkHad * diagonal (fun _ : Fin 2 => (1 : ℂ)) * gkHad = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp [gkHad] <;> ring_nf <;> rw [sqrt2_inv_sq] <;> norm_num

private lemma gkHad_z_gkHad :
    gkHad * diagonal (fun y : Fin 2 => if y = 1 then (-1 : ℂ) else 1) * gkHad = pauliX := by
  ext x y
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp [gkHad, pauliX] <;> ring_nf <;> rw [sqrt2_inv_sq] <;>
    norm_num

/-- A `2 × 2` unitary is diagonalized by a unitary. -/
private lemma exists_unitary_diag (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : G ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ W ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℂ, (∀ y, star (d y) * d y = 1) ∧
      G = W * diagonal d * star W := by
  classical
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin G)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hGv : G *ᵥ v = μ • v := by
    have h := hv.apply_eq_smul
    rwa [Matrix.mulVecLin_apply] at h
  have hv0 : v ≠ 0 := hv.2
  set s : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1) with hs_def
  have hn0 := Complex.normSq_nonneg (v 0)
  have hn1 := Complex.normSq_nonneg (v 1)
  have hs : 0 < s := by
    rcases (add_nonneg hn0 hn1).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0
      have h0 : Complex.normSq (v 0) = 0 := by linarith
      have h1 : Complex.normSq (v 1) = 0 := by linarith
      funext i; fin_cases i
      · exact Complex.normSq_eq_zero.1 h0
      · exact Complex.normSq_eq_zero.1 h1
  set r : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) with hr_def
  set p : ℂ := r * v 0 with hp_def
  set q : ℂ := r * v 1 with hq_def
  have hstar : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hrr : star r * r = ((s⁻¹ : ℝ) : ℂ) := by
    rw [hstar, hr_def, Complex.normSq_ofReal]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hs.le]
  have hpq : star p * p + star q * q = 1 := by
    have e : star p * p + star q * q = (star r * r) * (star (v 0) * v 0 + star (v 1) * v 1) := by
      simp only [hp_def, hq_def, star_mul']; ring
    rw [e, hrr, hstar, hstar, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← hs_def,
      inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  set W : Matrix (Fin 2) (Fin 2) ℂ := !![p, -star q; q, star p] with hW_def
  have hpq' : (starRingEnd ℂ) p * p + (starRingEnd ℂ) q * q = 1 := hpq
  have hWW : star W * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hW_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | linear_combination hpq' | ring
  have hW : W ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff'.2 hWW
  have hWW' : W * star W = 1 := mem_unitaryGroup_iff.1 hW
  have hWcol : ∀ i, W i 0 = r * v i := by
    intro i; fin_cases i <;> rfl
  have hGW0 : ∀ i, (G * W) i 0 = μ * W i 0 := by
    intro i
    have h := congrFun hGv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, hWcol]
    simp_rw [hWcol]
    calc ∑ k, G i k * (r * v k) = r * ∑ k, G i k * v k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = μ * (r * v i) := by rw [h]; ring
  set T : Matrix (Fin 2) (Fin 2) ℂ := star W * G * W with hT_def
  have hTmem : T ∈ unitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem (Unitary.star_mem hW) hG) hW
  have hcol : ∀ i, T i 0 = μ * (star W * W) i 0 := by
    intro i
    rw [hT_def, mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hGW0]; ring
  have hT00 : T 0 0 = μ := by rw [hcol, hWW]; simp
  have hT10 : T 1 0 = 0 := by rw [hcol, hWW]; simp
  have hTT := mem_unitaryGroup_iff'.1 hTmem
  have hTT' := mem_unitaryGroup_iff.1 hTmem
  have e00 := congrFun (congrFun hTT 0) 0
  have f00 := congrFun (congrFun hTT' 0) 0
  have e11 := congrFun (congrFun hTT 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
    hT00, hT10, star_zero, zero_mul, add_zero] at e00 f00 e11
  have hμ1 : star μ * μ = 1 := e00
  have hT01 : T 0 1 = 0 := by
    have h1 : T 0 1 * star (T 0 1) = 0 := by
      have : μ * star μ = 1 := by rw [mul_comm]; exact hμ1
      linear_combination f00 - this
    have h2 : (Complex.normSq (T 0 1) : ℂ) = 0 := by
      rw [← Complex.mul_conj]; exact h1
    exact Complex.normSq_eq_zero.1 (by exact_mod_cast h2)
  rw [hT01, star_zero, zero_mul, zero_add] at e11
  refine ⟨W, hW, ![μ, T 1 1], ?_, ?_⟩
  · intro y; fin_cases y
    · exact hμ1
    · exact e11
  · have hTd : T = diagonal ![μ, T 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hT00, hT10, hT01]
    rw [← hTd, hT_def, ← mul_assoc, ← mul_assoc, hWW', one_mul, mul_assoc, hWW', mul_one]

end Calculus

/-! ### Gates in the closure -/

section Phases

variable {n : ℕ}

private lemma gkSingle_mem (j : Fin n) {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ unitaryGroup (Fin 2) ℂ) :
    gkSingle j G ∈ Submonoid.closure (cnotSingleGates n) :=
  Submonoid.subset_closure (Or.inl ⟨j, G, hG, rfl⟩)

private lemma gkCnot_mem {j t : Fin n} (hjt : j ≠ t) :
    gkCnot j t ∈ Submonoid.closure (cnotSingleGates n) :=
  Submonoid.subset_closure (Or.inr ⟨j, t, hjt, rfl⟩)

private lemma exists_unit_sqrt (z : ℂ) (hz : star z * z = 1) :
    ∃ w : ℂ, w * w = z ∧ star w * w = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  have hstar : ∀ u : ℂ, star u * u = (Complex.normSq u : ℂ) := fun u => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  refine ⟨w, by rw [← hw, sq], ?_⟩
  have hz' : Complex.normSq z = 1 := by
    rw [hstar] at hz; exact_mod_cast hz
  have hw' : Complex.normSq w ^ 2 = 1 := by
    rw [← map_pow, hw, hz']
  have hw'' : Complex.normSq w = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) (by norm_num)).1 hw'
  rw [hstar, hw'', Complex.ofReal_one]

/-- Phase `z` on the basis states that agree with `c` on the qubits `S`, and `1` elsewhere. -/
private def phaseFn (S : Finset (Fin n)) (c : Fin n → Fin 2) (z : ℂ) :
    (Fin n → Fin 2) → ℂ :=
  fun k => if ∀ i ∈ S, k i = c i then z else 1

/-- Flip qubit `x` when the qubits `T` agree with `c`. -/
private def flipIf (T : Finset (Fin n)) (c : Fin n → Fin 2) (x : Fin n)
    (k : Fin n → Fin 2) : Fin n → Fin 2 :=
  if ∀ i ∈ T, k i = c i then Function.update k x (k x + 1) else k

private lemma flipIf_flipIf {T : Finset (Fin n)} {x : Fin n} (hx : x ∉ T)
    (c k : Fin n → Fin 2) : flipIf T c x (flipIf T c x k) = k := by
  classical
  by_cases h : ∀ i ∈ T, k i = c i
  · have h' : ∀ i ∈ T, Function.update k x (k x + 1) i = c i := fun i hi => by
      rw [Function.update_of_ne (fun e : i = x => hx (e ▸ hi))]; exact h i hi
    simp only [flipIf, ite_eq_left h, ite_eq_left h', Function.update_idem,
      Function.update_self, fin2_add_one_add_one, Function.update_eq_self]
  · simp only [flipIf, ite_eq_right h]

private lemma diagonal_comb_mem {a b e : (Fin n → Fin 2) → ℂ}
    {σ : (Fin n → Fin 2) → (Fin n → Fin 2)} (hσ : ∀ k, σ (σ k) = k)
    (ha : diagonal a ∈ Submonoid.closure (cnotSingleGates n))
    (hb : diagonal b ∈ Submonoid.closure (cnotSingleGates n))
    (he : diagonal e ∈ Submonoid.closure (cnotSingleGates n))
    (hp : pm σ ∈ Submonoid.closure (cnotSingleGates n)) :
    diagonal (fun k => a k * b k * e (σ k)) ∈ Submonoid.closure (cnotSingleGates n) := by
  have h : diagonal (fun k => a k * b k * e (σ k)) =
      diagonal a * diagonal b * (pm σ * diagonal e * pm σ) := by
    rw [pm_conj_diagonal hσ, diagonal_mul_diagonal, diagonal_mul_diagonal]
  rw [h]
  exact mul_mem (mul_mem ha hb) (mul_mem (mul_mem hp he) hp)

private lemma phase_single_mem (t : Fin n) (c : Fin n → Fin 2) {z : ℂ} (hz : star z * z = 1) :
    diagonal (phaseFn {t} c z) ∈ Submonoid.closure (cnotSingleGates n) := by
  classical
  have h : diagonal (phaseFn {t} c z) =
      gkSingle t (diagonal (fun y : Fin 2 => if y = c t then z else 1)) := by
    rw [gkSingle_diagonal]; congr 1; funext k; simp [phaseFn]
  rw [h]
  apply gkSingle_mem
  apply diagonal_mem_unitaryGroup
  intro y
  by_cases hy : y = c t
  · simp only [hy, ite_true]; exact hz
  · simp [hy]

private lemma pm_flipIf_single_mem {x t : Fin n} (hxt : x ≠ t) (c : Fin n → Fin 2) :
    pm (flipIf {x} c t) ∈ Submonoid.closure (cnotSingleGates n) := by
  classical
  rcases fin2_cases (c x) with h0 | h1
  · have h : pm (flipIf {x} c t) =
        pm (gkCnotFlip x t) * pm (fun m => Function.update m t (m t + 1)) := by
      rw [pm_mul_pm]; congr 1
      funext k
      rcases fin2_cases (k x) with hk | hk <;>
        simp [flipIf, gkCnotFlip, h0, hk, Function.update_idem, fin2_add_one_add_one]
    rw [h, ← gkCnot_eq_pm, ← gkSingle_pauliX]
    exact mul_mem (gkCnot_mem hxt) (gkSingle_mem t pauliX_mem)
  · have h : flipIf {x} c t = gkCnotFlip x t := by
      funext k
      rcases fin2_cases (k x) with hk | hk <;>
        simp [flipIf, gkCnotFlip, h1, hk]
    rw [h, ← gkCnot_eq_pm]
    exact gkCnot_mem hxt

private lemma pm_flipIf_eq_had {T : Finset (Fin n)} {x : Fin n} (hx : x ∉ T)
    (c : Fin n → Fin 2) :
    pm (flipIf T c x) = gkSingle x gkHad *
      diagonal (phaseFn (insert x T) (Function.update c x 1) (-1)) * gkSingle x gkHad := by
  classical
  ext k l
  rw [gkSingle_sandwich_apply]
  have hfun : ∀ y : Fin 2,
      phaseFn (insert x T) (Function.update c x 1) (-1) (Function.update k x y) =
        if (∀ i ∈ T, k i = c i) ∧ y = 1 then -1 else 1 := by
    intro y
    have hT : (∀ i ∈ T, Function.update k x y i = Function.update c x 1 i) ↔
        ∀ i ∈ T, k i = c i := by
      constructor
      · intro h i hi
        have hix : i ≠ x := fun e => hx (e ▸ hi)
        have := h i hi
        rwa [Function.update_of_ne hix, Function.update_of_ne hix] at this
      · intro h i hi
        have hix : i ≠ x := fun e => hx (e ▸ hi)
        rw [Function.update_of_ne hix, Function.update_of_ne hix]; exact h i hi
    simp only [phaseFn, Finset.forall_mem_insert, Function.update_self, hT]
    by_cases hc : ∀ i ∈ T, k i = c i <;> simp [hc, and_comm]
  simp only [pm, Matrix.of_apply, hfun]
  by_cases hT : ∀ i ∈ T, k i = c i
  · have hd : (fun y : Fin 2 => if (∀ i ∈ T, k i = c i) ∧ y = 1 then (-1 : ℂ) else 1) =
        fun y => if y = 1 then -1 else 1 := by
      funext y; simp only [eq_true hT, true_and]
    rw [hd, gkHad_z_gkHad]
    simp only [flipIf, ite_eq_left hT]
    by_cases hkl : ∀ i, i ≠ x → k i = l i
    · rw [ite_eq_left hkl]
      simp only [eq_update_iff_of_agree hkl]
      generalize k x = u; generalize l x = v
      fin_cases u <;> fin_cases v <;> simp [pauliX]
    · rw [ite_eq_right hkl, ite_eq_right]
      intro e
      exact hkl fun i hi => by rw [e, Function.update_of_ne hi]
  · have hd : (fun y : Fin 2 => if (∀ i ∈ T, k i = c i) ∧ y = 1 then (-1 : ℂ) else 1) =
        fun _ => 1 := by
      funext y; simp only [eq_false hT, false_and, ↓reduceIte]
    rw [hd, gkHad_one_gkHad]
    simp only [flipIf, ite_eq_right hT]
    by_cases hkl : ∀ i, i ≠ x → k i = l i
    · rw [ite_eq_left hkl, Matrix.one_apply]
      have hiff : l = k ↔ k x = l x := by
        constructor
        · rintro rfl; rfl
        · intro hx'; funext i; by_cases hi : i = x
          · subst hi; exact hx'.symm
          · exact (hkl i hi).symm
      by_cases hx' : k x = l x
      · rw [ite_eq_left hx', ite_eq_left (hiff.2 hx')]
      · rw [ite_eq_right hx', ite_eq_right (fun e => hx' (hiff.1 e))]
    · rw [ite_eq_right hkl, ite_eq_right]
      rintro rfl
      exact hkl fun _ _ => rfl

private lemma phase_pair_identity {x t : Fin n} (c : Fin n → Fin 2) {z w : ℂ}
    (hw : w * w = z) (hw1 : star w * w = 1) (k : Fin n → Fin 2) :
    phaseFn {x, t} c z k =
      phaseFn {x} c w k * phaseFn {t} c w k * phaseFn {t} c (star w) (flipIf {x} c t k) := by
  classical
  have hw1'' : w * (starRingEnd ℂ) w = 1 := by rw [mul_comm]; exact hw1
  by_cases hx : k x = c x <;> by_cases ht : k t = c t <;>
    simp [phaseFn, flipIf, hx, ht, fin2_add_one_eq_iff, ← hw, hw1'']

private lemma phase_triple_identity {T : Finset (Fin n)} {x t : Fin n} (hxt : x ≠ t)
    (c : Fin n → Fin 2) {z w : ℂ} (hw : w * w = z) (hw1 : star w * w = 1)
    (k : Fin n → Fin 2) :
    phaseFn (insert t (insert x T)) c z k =
      phaseFn (insert t T) c w k * phaseFn {x, t} c w k *
        phaseFn {x, t} c (star w) (flipIf T c x k) := by
  classical
  have hw1'' : w * (starRingEnd ℂ) w = 1 := by rw [mul_comm]; exact hw1
  have htx : Function.update k x (k x + 1) t = k t := Function.update_of_ne hxt.symm _ _
  by_cases hT : ∀ i ∈ T, k i = c i
  · have hf : flipIf T c x k = Function.update k x (k x + 1) := by
      simp only [flipIf, ite_eq_left hT]
    rw [hf]
    by_cases hx : k x = c x <;> by_cases ht : k t = c t <;>
      simp [phaseFn, eq_true hT, hx, ht, htx, fin2_add_one_eq_iff, ← hw, hw1'']
  · have hf : flipIf T c x k = k := by
      simp only [flipIf, ite_eq_right hT]
    rw [hf]
    by_cases hx : k x = c x <;> by_cases ht : k t = c t <;>
      simp [phaseFn, eq_false hT, hx, ht, hw1'']

/-- Multiply controlled phases are generated. -/
private lemma phase_mem (m : ℕ) : ∀ (S : Finset (Fin n)), S.card = m + 1 →
    ∀ (c : Fin n → Fin 2) (z : ℂ), star z * z = 1 →
      diagonal (phaseFn S c z) ∈ Submonoid.closure (cnotSingleGates n) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS c z hz
  obtain ⟨w, hw, hw1⟩ := exists_unit_sqrt z hz
  have hw2 : star (star w) * star w = 1 := by rw [star_star, mul_comm]; exact hw1
  rcases m with _ | _ | m
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hS
    exact phase_single_mem t c hz
  · obtain ⟨x, t, hxt, rfl⟩ := Finset.card_eq_two.1 hS
    have hσ : ∀ k, flipIf {x} c t (flipIf {x} c t k) = k :=
      flipIf_flipIf (by simpa using hxt.symm) c
    have h : diagonal (phaseFn {x, t} c z) = diagonal (fun k => phaseFn {x} c w k *
        phaseFn {t} c w k * phaseFn {t} c (star w) (flipIf {x} c t k)) := by
      congr 1; funext k; exact phase_pair_identity c hw hw1 k
    rw [h]
    exact diagonal_comb_mem hσ (phase_single_mem x c hw1) (phase_single_mem t c hw1)
      (phase_single_mem t c hw2) (pm_flipIf_single_mem hxt c)
  · obtain ⟨t, ht⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hS1 : (S.erase t).card = m + 2 := by
      have := Finset.card_erase_of_mem ht; omega
    obtain ⟨x, hx⟩ : (S.erase t).Nonempty := Finset.card_pos.1 (by omega)
    set T := (S.erase t).erase x with hT_def
    have hTc : T.card = m + 1 := by
      simp [hT_def, Finset.card_erase_of_mem hx, hS1]
    have hxt : x ≠ t := Finset.ne_of_mem_erase hx
    have hxT : x ∉ T := by simp [hT_def]
    have htT : t ∉ T := by simp [hT_def]
    have hSeq : S = insert t (insert x T) := by
      rw [hT_def, Finset.insert_erase hx, Finset.insert_erase ht]
    have hσ : ∀ k, flipIf T c x (flipIf T c x k) = k := flipIf_flipIf hxT c
    have ha : diagonal (phaseFn (insert t T) c w) ∈ Submonoid.closure (cnotSingleGates n) :=
      ih (m + 1) (by omega) _ (by rw [Finset.card_insert_of_notMem htT, hTc]) c w hw1
    have hpair : ({x, t} : Finset (Fin n)).card = 1 + 1 := by
      rw [Finset.card_pair hxt]
    have hb : diagonal (phaseFn {x, t} c w) ∈ Submonoid.closure (cnotSingleGates n) :=
      ih 1 (by omega) _ hpair c w hw1
    have he : diagonal (phaseFn {x, t} c (star w)) ∈ Submonoid.closure (cnotSingleGates n) :=
      ih 1 (by omega) _ hpair c (star w) hw2
    have hp : pm (flipIf T c x) ∈ Submonoid.closure (cnotSingleGates n) := by
      rw [pm_flipIf_eq_had hxT]
      refine mul_mem (mul_mem (gkSingle_mem x gkHad_mem) ?_) (gkSingle_mem x gkHad_mem)
      exact ih (m + 1) (by omega) _ (by rw [Finset.card_insert_of_notMem hxT, hTc]) _ (-1)
        (by simp)
    have h : diagonal (phaseFn S c z) = diagonal (fun k => phaseFn (insert t T) c w k *
        phaseFn {x, t} c w k * phaseFn {x, t} c (star w) (flipIf T c x k)) := by
      rw [hSeq]; congr 1; funext k; exact phase_triple_identity hxt c hw hw1 k
    rw [h]
    exact diagonal_comb_mem hσ ha hb he hp

end Phases

/-! ### Two-level unitaries on the qubit basis -/

section TwoLevel

variable {n : ℕ}

/-- The two-level matrix `G` on the qubit basis states `a`, `b`. -/
private def qtl (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun k l =>
    if k = a then (if l = a then G 0 0 else if l = b then G 0 1 else 0)
    else if k = b then (if l = a then G 1 0 else if l = b then G 1 1 else 0)
    else (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) k l

private lemma toQubitBasis_twoLevelEmbed (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (2 ^ n)) :
    toQubitBasis n (twoLevelEmbed G i j) =
      qtl G (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := by
  classical
  ext k l
  simp only [toQubitBasis, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    twoLevelEmbed, qtl, Matrix.of_apply, Matrix.one_apply, ← Equiv.eq_symm_apply,
    EmbeddingLike.apply_eq_iff_eq]

private lemma pm_conj_qtl {σ : (Fin n → Fin 2) → (Fin n → Fin 2)} (hσ : ∀ k, σ (σ k) = k)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n → Fin 2) :
    pm σ * qtl G a b * pm σ = qtl G (σ a) (σ b) := by
  classical
  have hiff : ∀ k m, σ k = m ↔ k = σ m := fun k m =>
    ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
  have hinj : ∀ k m, σ k = σ m ↔ k = m := fun k m => by rw [hiff, hσ]
  ext k l
  rw [mul_pm_apply hσ, pm_mul_apply]
  simp only [qtl, Matrix.of_apply, Matrix.one_apply, hiff k a, hiff k b, hiff l a, hiff l b,
    hinj k l]

private lemma reindex_mem_unitaryGroup {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [DecidableEq m'] (e : m ≃ m') {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) :
    reindex e e U ∈ unitaryGroup m' ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, conjTranspose_reindex, ← star_eq_conjTranspose,
    ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, hU, map_one]

private lemma one_apply_of_agree {j : Fin n} {k l : Fin n → Fin 2}
    (hkl : ∀ i, i ≠ j → k i = l i) :
    (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) k l =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (k j) (l j) := by
  classical
  have hiff : k = l ↔ k j = l j := by
    constructor
    · rintro rfl; rfl
    · intro hj; funext i; by_cases hi : i = j
      · subst hi; exact hj
      · exact hkl i hi
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases hj : k j = l j
  · rw [ite_eq_left hj, ite_eq_left (hiff.2 hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun e => hj (hiff.1 e))]

private lemma forall_eq_update_iff {j : Fin n} {k a : Fin n → Fin 2} (y : Fin 2) :
    (∀ i ∈ Finset.univ, k i = Function.update a j y i) ↔
      (k j = y ∧ ∀ i, i ≠ j → k i = a i) := by
  constructor
  · intro h
    refine ⟨by simpa using h j (Finset.mem_univ _), fun i hi => ?_⟩
    have := h i (Finset.mem_univ _)
    rwa [Function.update_of_ne hi] at this
  · rintro ⟨h1, h2⟩ i _
    by_cases hi : i = j
    · subst hi; simp [h1]
    · rw [Function.update_of_ne hi]; exact h2 i hi

private lemma qtl_update_apply (G : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin n → Fin 2) (j : Fin n)
    (u v : Fin 2) :
    qtl G a (Function.update a j (a j + 1)) (Function.update a j u) (Function.update a j v) =
      G (u + a j) (v + a j) := by
  classical
  simp only [qtl, Matrix.of_apply, Function.update_eq_self_iff,
    (Function.update_injective a j).eq_iff, Matrix.one_apply]
  generalize a j = α
  fin_cases u <;> fin_cases v <;> fin_cases α <;> simp

/-- A two-level unitary on basis states differing only in bit `j` is generated. -/
private lemma qtl_flip_mem (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G ∈ unitaryGroup (Fin 2) ℂ)
    (a : Fin n → Fin 2) (j : Fin n) :
    qtl G a (Function.update a j (a j + 1)) ∈ Submonoid.closure (cnotSingleGates n) := by
  classical
  set e : Fin 2 ≃ Fin 2 := (Equiv.addRight (a j)).symm with he
  obtain ⟨W, hW, d, hd, hGd⟩ := exists_unitary_diag _ (reindex_mem_unitaryGroup e hG)
  set f : (Fin n → Fin 2) → ℂ := fun k => if ∀ i, i ≠ j → k i = a i then d (k j) else 1
    with hf_def
  have hcard : (Finset.univ : Finset (Fin n)).card = (n - 1) + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; have := j.pos; omega
  have hf : diagonal f ∈ Submonoid.closure (cnotSingleGates n) := by
    have h : f = fun k => phaseFn Finset.univ (Function.update a j 0) (d 0) k *
        phaseFn Finset.univ (Function.update a j 1) (d 1) k := by
      funext k
      simp only [hf_def, phaseFn, forall_eq_update_iff]
      by_cases hk : ∀ i, i ≠ j → k i = a i
      · rcases fin2_cases (k j) with h | h <;> simp [h]
      · simp [hk]
    rw [h, ← diagonal_mul_diagonal]
    exact mul_mem (phase_mem (n - 1) _ hcard _ _ (hd 0)) (phase_mem (n - 1) _ hcard _ _ (hd 1))
  have heq : qtl G a (Function.update a j (a j + 1)) =
      gkSingle j W * diagonal f * gkSingle j (star W) := by
    ext k l
    rw [gkSingle_sandwich_apply]
    by_cases hk : ∀ i, i ≠ j → k i = a i
    · have hfk : (fun y => f (Function.update k j y)) = d := by
        funext y
        have : ∀ i, i ≠ j → Function.update k j y i = a i := fun i hi => by
          rw [Function.update_of_ne hi]; exact hk i hi
        simp only [hf_def]
        rw [ite_eq_left this, Function.update_self]
      rw [hfk, ← hGd]
      by_cases hl : ∀ i, i ≠ j → k i = l i
      · rw [ite_eq_left hl]
        obtain ⟨u, rfl⟩ : ∃ u, k = Function.update a j u :=
          ⟨k j, Function.eq_update_iff.2 ⟨rfl, hk⟩⟩
        obtain ⟨v, rfl⟩ : ∃ v, l = Function.update a j v :=
          ⟨l j, Function.eq_update_iff.2 ⟨rfl, fun i hi => by rw [← hl i hi]; exact hk i hi⟩⟩
        rw [qtl_update_apply]
        simp [he]
      · rw [ite_eq_right hl]
        have hla : l ≠ a := fun e => hl fun i hi => by rw [hk i hi, e]
        have hlb : l ≠ Function.update a j (a j + 1) := fun e => hl fun i hi => by
          rw [hk i hi, e, Function.update_of_ne hi]
        have hkl : k ≠ l := fun e => hl fun _ _ => by rw [e]
        simp [qtl, hla, hlb, Matrix.one_apply, hkl]
    · have hfk : (fun y => f (Function.update k j y)) = fun _ => 1 := by
        funext y
        have : ¬ ∀ i, i ≠ j → Function.update k j y i = a i := fun h => hk fun i hi => by
          rw [← h i hi, Function.update_of_ne hi]
        simp only [hf_def, this, ite_false]
      have hka : k ≠ a := fun e => hk fun i _ => by rw [e]
      have hkb : k ≠ Function.update a j (a j + 1) := fun e => hk fun i hi => by
        rw [e, Function.update_of_ne hi]
      rw [hfk, diagonal_one, mul_one, mem_unitaryGroup_iff.1 hW]
      simp only [qtl, Matrix.of_apply, ite_eq_right hka, ite_eq_right hkb]
      by_cases hl : ∀ i, i ≠ j → k i = l i
      · rw [ite_eq_left hl, one_apply_of_agree hl]
      · rw [ite_eq_right hl, Matrix.one_apply, ite_eq_right]
        rintro rfl; exact hl fun _ _ => rfl
  rw [heq]
  exact mul_mem (mul_mem (gkSingle_mem j hW) hf) (gkSingle_mem j (Unitary.star_mem hW))

private lemma fin2_add_ne (p q r s : Fin 2) (hpq : p ≠ q) (hrs : r ≠ s) : p + r = q + s := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp_all

/-- Every two-level unitary on the qubit basis is generated: CNOTs controlled by a differing bit
reduce the number of differing bits to one. -/
private lemma qtl_mem (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G ∈ unitaryGroup (Fin 2) ℂ)
    (j : Fin n) (m : ℕ) : ∀ a b : Fin n → Fin 2, a j ≠ b j →
      (Finset.univ.filter fun i => a i ≠ b i).card ≤ m + 1 →
      qtl G a b ∈ Submonoid.closure (cnotSingleGates n) := by
  classical
  induction m with
  | zero =>
    intro a b hab hcard
    by_cases hex : ∃ k, k ≠ j ∧ a k ≠ b k
    · obtain ⟨k, hkj, hk⟩ := hex
      exact absurd (Finset.card_le_one.1 hcard k (by simpa using hk) j (by simpa using hab))
        hkj
    · simp only [not_exists, not_and, ne_eq, not_not] at hex
      have hb : b = Function.update a j (a j + 1) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
          exact ((fin2_add_one_eq_iff (a i) (b i)).2 hab).symm
        · rw [Function.update_of_ne hi]; exact (hex i hi).symm
      rw [hb]; exact qtl_flip_mem G hG a j
  | succ m ih =>
    intro a b hab hcard
    by_cases hex : ∃ k, k ≠ j ∧ a k ≠ b k
    · obtain ⟨k, hkj, hk⟩ := hex
      have hjk : j ≠ k := Ne.symm hkj
      set σ := gkCnotFlip j k with hσ_def
      have hσ : ∀ x, σ (σ x) = x := gkCnotFlip_flip j k hjk
      have hσj : ∀ x, σ x j = x j := fun x => by
        simp only [hσ_def, gkCnotFlip, Function.update_of_ne hjk]
      have hfilt : (Finset.univ.filter fun i => σ a i ≠ σ b i) =
          (Finset.univ.filter fun i => a i ≠ b i).erase k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hi : i = k
        · subst hi
          simp only [hσ_def, gkCnotFlip, Function.update_self, ne_eq, not_true_eq_false,
            false_and, iff_false, not_not]
          exact fin2_add_ne _ _ _ _ hk hab
        · simp only [hσ_def, gkCnotFlip, Function.update_of_ne hi, ne_eq, hi, not_false_eq_true,
            true_and]
      have hmem : k ∈ Finset.univ.filter fun i => a i ≠ b i := by simpa using hk
      have hcard' : (Finset.univ.filter fun i => σ a i ≠ σ b i).card ≤ m + 1 := by
        rw [hfilt, Finset.card_erase_of_mem hmem]; omega
      have hrec := ih (σ a) (σ b) (by rw [hσj, hσj]; exact hab) hcard'
      have h := pm_conj_qtl hσ G (σ a) (σ b)
      rw [hσ, hσ] at h
      rw [← h, hσ_def, ← gkCnot_eq_pm]
      exact mul_mem (mul_mem (gkCnot_mem hjk) hrec) (gkCnot_mem hjk)
    · simp only [not_exists, not_and, ne_eq, not_not] at hex
      have hb : b = Function.update a j (a j + 1) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
          exact ((fin2_add_one_eq_iff (a i) (b i)).2 hab).symm
        · rw [Function.update_of_ne hi]; exact (hex i hi).symm
      rw [hb]; exact qtl_flip_mem G hG a j

end TwoLevel

/-! ### Main results -/

/-- **Two-level unitaries from CNOT and single-qubit gates.** Every two-level unitary on `n`
qubits is an exact finite product of CNOTs and single-qubit unitaries. -/
theorem twoLevel_mem_closure_cnotSingle (n : ℕ) (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hTwoLevel : IsTwoLevelUnitary V) :
    toQubitBasis n V ∈ Submonoid.closure (cnotSingleGates n) := by
  obtain ⟨i, j, hij, G, hG, rfl⟩ := hTwoLevel
  rw [toQubitBasis_twoLevelEmbed]
  have hab : finFunctionFinEquiv.symm i ≠ finFunctionFinEquiv.symm j :=
    fun h => hij (finFunctionFinEquiv.symm.injective h)
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hab
  exact qtl_mem G hG p _ _ _ hp (Nat.le_succ _)

/-- **Exact universality.** Every unitary on `n ≥ 1` qubits is an exact finite product of CNOTs
and single-qubit unitaries. -/
theorem unitary_mem_closure_cnotSingle (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    U ∈ Submonoid.closure (cnotSingleGates n) := by
  set V := (toQubitBasis n).symm U with hV_def
  have hV : V ∈ unitaryGroup (Fin (2 ^ n)) ℂ := reindex_mem_unitaryGroup finFunctionFinEquiv hU
  have hd : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨L, -, hL, hprod⟩ := exists_twoLevel_prod_eq hd V hV
  have hUL : U = (L.map (toQubitBasis n)).prod := by
    have h1 : U = toQubitBasis n V := by rw [hV_def, Equiv.apply_symm_apply]
    rw [h1, ← hprod]
    have h2 : ∀ M, toQubitBasis n M =
        reindexAlgEquiv ℂ ℂ (finFunctionFinEquiv.symm : Fin (2 ^ n) ≃ (Fin n → Fin 2)) M :=
      fun M => rfl
    rw [h2, map_list_prod]
    rfl
  rw [hUL]
  apply Submonoid.list_prod_mem
  intro M hM
  obtain ⟨V', hV', rfl⟩ := List.mem_map.1 hM
  exact twoLevel_mem_closure_cnotSingle n V' (hL V' hV')

end Coelestis.QuantumInformation
