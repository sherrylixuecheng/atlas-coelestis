import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QI-124 · Two-level unitaries generate U(d) (proof)

Proofs of the statements in `CoelestisStatements/QuantumInformation/TwoLevelUniversality.lean`,
under the same names. Catalogue id QI-124 (propositions QI-124.1, QI-124.2).

**Setting.** As in the statement file: `twoLevelEmbed G i j` puts the `2 × 2` matrix `G` on
coordinates `(i, j)` and the identity elsewhere; a two-level unitary is such an embedding with
`i ≠ j` and `G ∈ U(2)`. Every `U ∈ U(d)`, `d ≥ 2`, is a product of at most `d (d - 1) / 2`
two-level unitaries, with no extra diagonal phase.

**Proof sketch.**
* `twoLevelEmbed` is multiplicative, sends `1` to `1`, commutes with `star` and is injective
  (for `i ≠ j`); hence it maps `U(2)` into `U(d)` and `twoLevelEmbed G i j ∈ U(d) → G ∈ U(2)`.
* Givens step: for entries `a = U i c`, `b = U j c` with `σ = √(|a|² + |b|²) > 0`, the
  matrix `[[ā/σ, b̄/σ], [-b/σ, a/σ]]` is in `U(2)`; its embedding `V` gives `(V U) j c = 0` and
  `(V U) i c = σ ≥ 0`, and changes only rows `i, j`. If `σ = 0` take `V = 1`.
* Column `c` (columns `< c` already standard basis vectors): Givens steps on the pairs
  `(c, r)`, `r = d - 1, …, c + 1`, clear the entries below the diagonal (`d - 1 - c` steps;
  standard columns `< c` are untouched). Entries above the diagonal vanish by orthogonality to
  the standard columns, so unit norm and `(V U) c c ≥ 0` force `(V U) c c = 1`.
* After columns `0, …, d - 3` the matrix is the identity outside rows and columns
  `d - 2, d - 1`, i.e. it is itself a two-level unitary. Count:
  `∑_{c = 0}^{d - 3} (d - 1 - c) + 1 = d (d - 1) / 2`. Each step `W U = U'` is inverted as
  `U = W* U'`, and `W*` is again a two-level unitary.

**Not covered.** The reduction of two-level unitaries on `n` qubits to CNOT and single-qubit
gates; approximate universality.
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate

variable {d : ℕ}

/-- The `d × d` matrix that acts as the `2 × 2` matrix `G` on coordinates `(i, j)` and as the
identity on all other coordinates. -/
noncomputable def twoLevelEmbed (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l =>
    if k = i then (if l = i then G 0 0 else if l = j then G 0 1 else 0)
    else if k = j then (if l = i then G 1 0 else if l = j then G 1 1 else 0)
    else (1 : Matrix (Fin d) (Fin d) ℂ) k l

/-- `V` is a two-level unitary: a `2 × 2` unitary acting on two distinct coordinates. -/
def IsTwoLevelUnitary (V : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ, V = twoLevelEmbed G i j

/-! ### Algebra of the embedding -/

theorem fin_tri (k i j : Fin d) : k = i ∨ k = j ∨ (k ≠ i ∧ k ≠ j ∧ i ≠ k ∧ j ≠ k) := by
  by_cases h1 : k = i
  · exact Or.inl h1
  · by_cases h2 : k = j
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2, Ne.symm h1, Ne.symm h2⟩)

theorem conj_one_apply_swap (k l : Fin d) :
    conj ((1 : Matrix (Fin d) (Fin d) ℂ) l k) = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  show star ((1 : Matrix (Fin d) (Fin d) ℂ) l k) = (1 : Matrix (Fin d) (Fin d) ℂ) k l
  rw [← Matrix.star_apply, star_one]

theorem star_one_apply_swap (k l : Fin d) :
    star ((1 : Matrix (Fin d) (Fin d) ℂ) l k) = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  rw [← Matrix.star_apply, star_one]

/-- Left multiplication by an embedded `2 × 2` matrix changes only rows `i` and `j`. -/
theorem twoLevelEmbed_mul_apply (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    (M : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) :
    (twoLevelEmbed G i j * M) k l =
      if k = i then G 0 0 * M i l + G 0 1 * M j l
      else if k = j then G 1 0 * M i l + G 1 1 * M j l else M k l := by
  rw [Matrix.mul_apply]
  by_cases hki : k = i
  · rw [if_pos hki, Fintype.sum_eq_add i j hij]
    · simp [twoLevelEmbed, hki, Ne.symm hij]
    · intro m hm
      simp [twoLevelEmbed, hki, hm.1, hm.2]
  · by_cases hkj : k = j
    · rw [if_neg hki, if_pos hkj, Fintype.sum_eq_add i j hij]
      · simp [twoLevelEmbed, hkj, Ne.symm hij]
      · intro m hm
        simp [twoLevelEmbed, hkj, Ne.symm hij, hm.1, hm.2]
    · rw [if_neg hki, if_neg hkj]
      simp only [twoLevelEmbed, Matrix.of_apply, if_neg hki, if_neg hkj]
      rw [← Matrix.mul_apply, Matrix.one_mul]

theorem twoLevelEmbed_mul (G H : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j) :
    twoLevelEmbed G i j * twoLevelEmbed H i j = twoLevelEmbed (G * H) i j := by
  ext k l
  rw [twoLevelEmbed_mul_apply G hij]
  rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩ <;>
  rcases fin_tri l i j with hl | hl | ⟨hli, hlj, hil, hjl⟩ <;>
  simp_all [twoLevelEmbed, Matrix.mul_apply, Fin.sum_univ_two, Ne.symm hij]

theorem twoLevelEmbed_one {i j : Fin d} (hij : i ≠ j) :
    twoLevelEmbed (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1 := by
  ext k l
  rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩ <;>
  rcases fin_tri l i j with hl | hl | ⟨hli, hlj, hil, hjl⟩ <;>
  simp_all [twoLevelEmbed, Matrix.one_fin_two, Matrix.one_apply, Ne.symm hij]

theorem twoLevelEmbed_star (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j) :
    star (twoLevelEmbed G i j) = twoLevelEmbed (star G) i j := by
  ext k l
  rw [Matrix.star_apply]
  rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩ <;>
  rcases fin_tri l i j with hl | hl | ⟨hli, hlj, hil, hjl⟩ <;>
  simp_all [twoLevelEmbed, Matrix.star_apply, Matrix.one_apply_ne, Ne.symm hij,
    conj_one_apply_swap, star_one_apply_swap]

theorem twoLevelEmbed_injective {G H : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d} (hij : i ≠ j)
    (h : twoLevelEmbed G i j = twoLevelEmbed H i j) : G = H := by
  have h00 : G 0 0 = H 0 0 := by
    simpa [twoLevelEmbed] using congrFun (congrFun h i) i
  have h01 : G 0 1 = H 0 1 := by
    simpa [twoLevelEmbed, Ne.symm hij] using congrFun (congrFun h i) j
  have h10 : G 1 0 = H 1 0 := by
    simpa [twoLevelEmbed, Ne.symm hij] using congrFun (congrFun h j) i
  have h11 : G 1 1 = H 1 1 := by
    simpa [twoLevelEmbed, Ne.symm hij] using congrFun (congrFun h j) j
  rw [Matrix.eta_fin_two G, Matrix.eta_fin_two H, h00, h01, h10, h11]

theorem twoLevelEmbed_mem_unitaryGroup {G : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hij : i ≠ j) (hG : G ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoLevelEmbed G i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hG ⊢
  rw [twoLevelEmbed_star G hij, twoLevelEmbed_mul G (star G) hij, hG, twoLevelEmbed_one hij]

theorem mem_unitaryGroup_of_twoLevelEmbed {G : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hij : i ≠ j) (h : twoLevelEmbed G i j ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    G ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at h ⊢
  apply twoLevelEmbed_injective hij
  rw [← twoLevelEmbed_mul G (star G) hij, ← twoLevelEmbed_star G hij, h, twoLevelEmbed_one hij]

/-- QI-124.1: a two-level unitary is unitary. -/
theorem IsTwoLevelUnitary.mem_unitaryGroup {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : IsTwoLevelUnitary V) : V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  obtain ⟨i, j, hij, G, hG, rfl⟩ := hV
  exact twoLevelEmbed_mem_unitaryGroup hij hG

/-! ### Columns, rows and the Givens step -/

/-- In a unitary matrix, a column equal to a standard basis vector forces the matching row to be
the same basis vector. -/
theorem row_eq_one_of_col_eq_one {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {k : Fin d}
    (hcol : ∀ m, U m k = (1 : Matrix (Fin d) (Fin d) ℂ) m k) (l : Fin d) :
    U k l = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) k) l
  have hsum : (star U * U) k l = U k l := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.star_apply, hcol k, Matrix.one_apply_eq, star_one, one_mul]
    · intro m _ hmk
      rw [Matrix.star_apply, hcol m, Matrix.one_apply_ne hmk, star_zero, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [← hsum]
  exact h

/-- An embedded matrix leaves a standard basis column outside `{i, j}` unchanged. -/
theorem twoLevelEmbed_mul_col (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    {U : Matrix (Fin d) (Fin d) ℂ} {l : Fin d} (hli : l ≠ i) (hlj : l ≠ j)
    (hcol : ∀ m, U m l = (1 : Matrix (Fin d) (Fin d) ℂ) m l) (k : Fin d) :
    (twoLevelEmbed G i j * U) k l = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  rw [twoLevelEmbed_mul_apply G hij, hcol i, hcol j, Matrix.one_apply_ne (Ne.symm hli),
    Matrix.one_apply_ne (Ne.symm hlj)]
  split_ifs with hki hkj
  · rw [hki, Matrix.one_apply_ne (Ne.symm hli)]
    ring
  · rw [hkj, Matrix.one_apply_ne (Ne.symm hlj)]
    ring
  · exact hcol k

/-- An embedded matrix leaves rows outside `{i, j}` unchanged. -/
theorem twoLevelEmbed_mul_row (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    (U : Matrix (Fin d) (Fin d) ℂ) {k : Fin d} (hki : k ≠ i) (hkj : k ≠ j) (l : Fin d) :
    (twoLevelEmbed G i j * U) k l = U k l := by
  rw [twoLevelEmbed_mul_apply G hij, if_neg hki, if_neg hkj]

/-- The `SU(2)`-type matrix `[[p, q], [-w, u]]` with `p = ū`, `q = w̄`, `|u|² + |w|² = 1` is
unitary. -/
theorem su2_mem_unitaryGroup (p q u w : ℂ) (hu : conj u = p) (hw : conj w = q)
    (h : p * u + q * w = 1) :
    (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hp : conj p = u := by rw [← hu]; exact star_star u
  have hq : conj q = w := by rw [← hw]; exact star_star w
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two, hp, hq, hu, hw] <;>
    first | assumption | (rw [mul_comm w q, mul_comm u p, add_comm (q * w) (p * u)]; exact h) | ring

/-- Givens step: a two-level unitary on `(i, j)` that zeroes entry `(j, c)` and makes entry
`(i, c)` real and nonnegative. -/
theorem exists_givens (U : Matrix (Fin d) (Fin d) ℂ) {i j : Fin d} (hij : i ≠ j) (c : Fin d) :
    ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (twoLevelEmbed G i j * U) j c = 0 ∧
      ∃ x : ℝ, 0 ≤ x ∧ (twoLevelEmbed G i j * U) i c = x := by
  by_cases h0 : Complex.normSq (U i c) + Complex.normSq (U j c) = 0
  · have ha : Complex.normSq (U i c) = 0 := by
      linarith [Complex.normSq_nonneg (U i c), Complex.normSq_nonneg (U j c)]
    have hb : Complex.normSq (U j c) = 0 := by
      linarith [Complex.normSq_nonneg (U i c), Complex.normSq_nonneg (U j c)]
    refine ⟨1, one_mem _, ?_, 0, le_refl 0, ?_⟩
    · rw [twoLevelEmbed_one hij, Matrix.one_mul]
      exact Complex.normSq_eq_zero.mp hb
    · rw [twoLevelEmbed_one hij, Matrix.one_mul, Complex.ofReal_zero]
      exact Complex.normSq_eq_zero.mp ha
  · obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ,
        σ = Real.sqrt (Complex.normSq (U i c) + Complex.normSq (U j c)) := ⟨_, rfl⟩
    have hσnn : 0 ≤ σ := by
      rw [hσdef]
      exact Real.sqrt_nonneg _
    have hσσ : σ * σ = Complex.normSq (U i c) + Complex.normSq (U j c) := by
      rw [hσdef]
      exact Real.mul_self_sqrt
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have hσ0 : (σ : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      intro hσ
      apply h0
      rw [← hσσ, hσ, mul_zero]
    have hσC : (σ : ℂ) * σ = conj (U i c) * U i c + conj (U j c) * U j c := by
      rw [← Complex.ofReal_mul, hσσ, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self]
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u = U i c * (σ : ℂ)⁻¹ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = U j c * (σ : ℂ)⁻¹ := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : ℂ, p = conj (U i c) * (σ : ℂ)⁻¹ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℂ, q = conj (U j c) * (σ : ℂ)⁻¹ := ⟨_, rfl⟩
    have hconj_u : conj u = p := by
      rw [hu, hp, map_mul, map_inv₀, Complex.conj_ofReal]
    have hconj_w : conj w = q := by
      rw [hw, hq, map_mul, map_inv₀, Complex.conj_ofReal]
    have hnorm : p * u + q * w = 1 := by
      calc p * u + q * w
          = (conj (U i c) * U i c + conj (U j c) * U j c) * ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) := by
            rw [hp, hq, hu, hw]; ring
        _ = ((σ : ℂ) * σ) * ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) := by rw [hσC]
        _ = 1 := by rw [mul_mul_mul_comm, mul_inv_cancel₀ hσ0, one_mul]
    refine ⟨!![p, q; -w, u], su2_mem_unitaryGroup p q u w hconj_u hconj_w hnorm, ?_, σ, hσnn, ?_⟩
    · rw [twoLevelEmbed_mul_apply _ hij, if_neg (Ne.symm hij), if_pos rfl]
      have e10 : (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -w := rfl
      have e11 : (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = u := rfl
      rw [e10, e11, hw, hu]
      ring
    · rw [twoLevelEmbed_mul_apply _ hij, if_pos rfl]
      have e00 : (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = p := rfl
      have e01 : (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = q := rfl
      rw [e00, e01]
      calc p * U i c + q * U j c
          = (conj (U i c) * U i c + conj (U j c) * U j c) * (σ : ℂ)⁻¹ := by
            rw [hp, hq]; ring
        _ = (σ : ℂ) * σ * (σ : ℂ)⁻¹ := by rw [hσC]
        _ = σ := by rw [mul_assoc, mul_inv_cancel₀ hσ0, mul_one]

/-! ### Clearing one column -/

/-- Givens steps on the pairs `(cc, r)` for the `m` largest row indices `r` clear those entries
of column `cc`, keeping the standard columns `< cc`. -/
theorem clear_rows (cc : Fin d) (m : ℕ) :
    ∀ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    (∀ l : Fin d, (l : ℕ) < cc → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) →
    (cc : ℕ) + 1 + m ≤ d →
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), ∃ U' : Matrix (Fin d) (Fin d) ℂ,
      L.length ≤ m ∧ (∀ V ∈ L, IsTwoLevelUnitary V) ∧ U = L.prod * U' ∧
      U' ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (∀ l : Fin d, (l : ℕ) < cc → ∀ r, U' r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) ∧
      (∀ r : Fin d, d - m ≤ (r : ℕ) → U' r cc = 0) ∧
      (0 < m → ∃ x : ℝ, 0 ≤ x ∧ U' cc cc = x) := by
  induction m with
  | zero =>
    intro U hU hcols _
    refine ⟨[], U, by simp, by simp, by simp, hU, hcols, ?_, fun h => absurd h (lt_irrefl 0)⟩
    intro r hr
    exact absurd r.isLt (by omega)
  | succ m ih =>
    intro U hU hcols hm
    obtain ⟨L, U', hlen, hL, hUeq, hU', hcols', hrows', -⟩ := ih U hU hcols (by omega)
    have hr0 : d - (m + 1) < d := by omega
    obtain ⟨r0, hr0v⟩ : ∃ r0 : Fin d, (r0 : ℕ) = d - (m + 1) := ⟨⟨d - (m + 1), hr0⟩, rfl⟩
    have hne : cc ≠ r0 := by
      intro h
      have := congrArg Fin.val h
      omega
    obtain ⟨G, hG, hzero, x, hx0, hx⟩ := exists_givens U' hne cc
    refine ⟨L ++ [twoLevelEmbed (star G) cc r0], twoLevelEmbed G cc r0 * U',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      omega
    · intro V hV
      rw [List.mem_append, List.mem_singleton] at hV
      rcases hV with hV | hV
      · exact hL V hV
      · rw [hV]
        exact ⟨cc, r0, hne, star G, Unitary.star_mem hG, rfl⟩
    · rw [List.prod_append, List.prod_singleton, mul_assoc,
        ← mul_assoc (twoLevelEmbed (star G) cc r0), ← twoLevelEmbed_star G hne,
        Matrix.mem_unitaryGroup_iff'.mp (twoLevelEmbed_mem_unitaryGroup hne hG), one_mul]
      exact hUeq
    · exact mul_mem (twoLevelEmbed_mem_unitaryGroup hne hG) hU'
    · intro l hl r
      have hlc : l ≠ cc := fun h => by rw [h] at hl; omega
      have hlr : l ≠ r0 := fun h => by rw [h] at hl; omega
      exact twoLevelEmbed_mul_col G hne hlc hlr (hcols' l hl) r
    · intro r hr
      by_cases hrr : r = r0
      · rw [hrr]
        exact hzero
      · have hrv : (r : ℕ) ≠ d - (m + 1) := fun h => hrr (Fin.ext (h.trans hr0v.symm))
        have hrc : r ≠ cc := fun h => by rw [h] at hr; omega
        rw [twoLevelEmbed_mul_row G hne U' hrc hrr]
        exact hrows' r (by omega)
    · intro _
      exact ⟨x, hx0, hx⟩

/-- One column: `d - 1 - cc` two-level unitaries turn column `cc` into the basis vector
`e_cc`, keeping the standard columns `< cc`. -/
theorem clear_column (cc : Fin d) (hcc : (cc : ℕ) + 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hcols : ∀ l : Fin d, (l : ℕ) < cc → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) :
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), ∃ U' : Matrix (Fin d) (Fin d) ℂ,
      L.length ≤ d - 1 - cc ∧ (∀ V ∈ L, IsTwoLevelUnitary V) ∧ U = L.prod * U' ∧
      U' ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∀ l : Fin d, (l : ℕ) < cc + 1 → ∀ r, U' r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l := by
  obtain ⟨L, U', hlen, hL, hUeq, hU', hcols', hrows', hreal⟩ :=
    clear_rows cc (d - 1 - cc) U hU hcols (by omega)
  obtain ⟨x, hx0, hx⟩ := hreal (by omega)
  have hcolzero : ∀ k : Fin d, k ≠ cc → U' k cc = 0 := by
    intro k hk
    have hkv : (k : ℕ) ≠ cc := fun h => hk (Fin.ext h)
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · rw [row_eq_one_of_col_eq_one hU' (hcols' k hlt) cc, Matrix.one_apply_ne hk]
    · exact hrows' k (by omega)
  have hsum : (star U' * U') cc cc = star (U' cc cc) * U' cc cc := by
    rw [Matrix.mul_apply, Finset.sum_eq_single cc]
    · rw [Matrix.star_apply]
    · intro b _ hb
      rw [hcolzero b hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ cc) h
  have h1 : star (U' cc cc) * U' cc cc = 1 := by
    rw [← hsum, Matrix.mem_unitaryGroup_iff'.mp hU', Matrix.one_apply_eq]
  rw [hx, show star (x : ℂ) = (x : ℂ) from Complex.conj_ofReal x, ← Complex.ofReal_mul] at h1
  have h2 : x * x = 1 := by exact_mod_cast h1
  have hx1 : x = 1 := by
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact h
    · linarith
  have hdiag : U' cc cc = 1 := by rw [hx, hx1, Complex.ofReal_one]
  refine ⟨L, U', by omega, hL, hUeq, hU', ?_⟩
  intro l hl r
  by_cases hlc : (l : ℕ) < cc
  · exact hcols' l hlc r
  · have hleq : l = cc := Fin.ext (by omega)
    rw [hleq]
    by_cases hrc : r = cc
    · rw [hrc, hdiag, Matrix.one_apply_eq]
    · rw [hcolzero r hrc, Matrix.one_apply_ne hrc]

/-! ### The decomposition -/

/-- A unitary whose columns outside `{i, j}` are standard basis vectors is the embedding of its
own `2 × 2` block on `(i, j)`. -/
theorem eq_twoLevelEmbed_of_cols {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {i j : Fin d} (hij : i ≠ j)
    (hcols : ∀ l : Fin d, l ≠ i → l ≠ j → ∀ m, U m l = (1 : Matrix (Fin d) (Fin d) ℂ) m l) :
    U = twoLevelEmbed !![U i i, U i j; U j i, U j j] i j := by
  ext k l
  rcases fin_tri l i j with hl | hl | ⟨hli, hlj, hil, hjl⟩
  · rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩
    · rw [hk, hl]
      simp [twoLevelEmbed]
    · rw [hk, hl]
      simp [twoLevelEmbed, Ne.symm hij]
    · rw [row_eq_one_of_col_eq_one hU (hcols k hki hkj) l]
      simp only [twoLevelEmbed, Matrix.of_apply, if_neg hki, if_neg hkj]
  · rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩
    · rw [hk, hl]
      simp [twoLevelEmbed, Ne.symm hij]
    · rw [hk, hl]
      simp [twoLevelEmbed, Ne.symm hij]
    · rw [row_eq_one_of_col_eq_one hU (hcols k hki hkj) l]
      simp only [twoLevelEmbed, Matrix.of_apply, if_neg hki, if_neg hkj]
  · rw [hcols l hli hlj k]
    rcases fin_tri k i j with hk | hk | ⟨hki, hkj, hik, hjk⟩
    · rw [hk, Matrix.one_apply_ne hil]
      simp [twoLevelEmbed, hli, hlj]
    · rw [hk, Matrix.one_apply_ne hjl]
      simp [twoLevelEmbed, hli, hlj, Ne.symm hij]
    · simp only [twoLevelEmbed, Matrix.of_apply, if_neg hki, if_neg hkj]

/-- Induction over the number `k + 2` of trailing columns still to be cleared. -/
theorem decomp_aux (k : ℕ) :
    ∀ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ → k + 2 ≤ d →
    (∀ l : Fin d, (l : ℕ) < d - 2 - k → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) →
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), 2 * L.length ≤ (k + 2) * (k + 1) ∧
      (∀ V ∈ L, IsTwoLevelUnitary V) ∧ L.prod = U := by
  induction k with
  | zero =>
    intro U hU hd hcols
    obtain ⟨i, hiv⟩ : ∃ i : Fin d, (i : ℕ) = d - 2 := ⟨⟨d - 2, by omega⟩, rfl⟩
    obtain ⟨j, hjv⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      omega
    have hcols2 : ∀ l : Fin d, l ≠ i → l ≠ j →
        ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l := by
      intro l hli hlj
      apply hcols l
      have h1 : (l : ℕ) ≠ d - 2 := fun h => hli (Fin.ext (h.trans hiv.symm))
      have h2 : (l : ℕ) ≠ d - 1 := fun h => hlj (Fin.ext (h.trans hjv.symm))
      have h3 := l.isLt
      omega
    have heq := eq_twoLevelEmbed_of_cols hU hij hcols2
    have hGmem : (!![U i i, U i j; U j i, U j j] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
      apply mem_unitaryGroup_of_twoLevelEmbed hij
      rw [← heq]
      exact hU
    refine ⟨[U], by simp, ?_, by simp⟩
    intro V hV
    rw [List.mem_singleton] at hV
    rw [hV]
    exact ⟨i, j, hij, _, hGmem, heq⟩
  | succ k ih =>
    intro U hU hd hcols
    obtain ⟨cc, hccv⟩ : ∃ cc : Fin d, (cc : ℕ) = d - 3 - k := ⟨⟨d - 3 - k, by omega⟩, rfl⟩
    obtain ⟨L1, U', hlen1, hL1, hUeq, hU', hcols'⟩ :=
      clear_column cc (by omega) U hU (fun l hl => hcols l (by omega))
    obtain ⟨L2, hlen2, hL2, hprod2⟩ := ih U' hU' (by omega) (fun l hl => hcols' l (by omega))
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · rw [List.length_append]
      have e : (k + 1 + 2) * (k + 1 + 1) = (k + 2) * (k + 1) + 2 * (k + 2) := by ring
      rw [e]
      have : L1.length ≤ k + 2 := by omega
      generalize (k + 2) * (k + 1) = P at hlen2 ⊢
      omega
    · intro V hV
      rw [List.mem_append] at hV
      rcases hV with hV | hV
      · exact hL1 V hV
      · exact hL2 V hV
    · rw [List.prod_append, hprod2, hUeq]

/-- QI-124.2: every unitary `U ∈ U(d)`, `d ≥ 2`, is a product of at most `d (d - 1) / 2`
two-level unitaries. -/
theorem exists_twoLevel_prod_eq (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), L.length ≤ d * (d - 1) / 2 ∧
      (∀ V ∈ L, IsTwoLevelUnitary V) ∧ L.prod = U := by
  obtain ⟨L, hlen, hL, hprod⟩ :=
    decomp_aux (d - 2) U hU (by omega) (fun l hl => absurd hl (by omega))
  refine ⟨L, ?_, hL, hprod⟩
  have e : (d - 2 + 2) * (d - 2 + 1) = d * (d - 1) := by
    rw [show d - 2 + 2 = d by omega, show d - 2 + 1 = d - 1 by omega]
  rw [e] at hlen
  generalize d * (d - 1) = D at hlen ⊢
  omega

end Coelestis.QuantumInformation
