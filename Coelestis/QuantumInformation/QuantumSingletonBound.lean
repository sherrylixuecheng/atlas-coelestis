import QuantumInfo.Entropy.SSA
import QuantumInfo.Entropy.Relative

/-!
# QI-26 · Quantum Singleton bound for qubit codes (proof)

Proofs of the statements in `CoelestisStatements/QuantumInformation/QuantumSingletonBound.lean`,
under the same names. Catalogue id QI-26.

**Theory.** The quantum Singleton bound (Knill–Laflamme 1997): a qubit code of dimension `2^k` in
`n` qubits with distance `d` satisfies `n - k ≥ 2(d - 1)`.

**Setting.** The `n`-qubit space has computational basis `Fin n → Fin 2`; vectors are functions
`(Fin n → Fin 2) → ℂ` with the standard Hermitian form `star x ⬝ᵥ y`. A code of dimension `K` is
given by `K` orthonormal codewords `v : Fin K → (Fin n → Fin 2) → ℂ` (`qsbOrthonormal`); the code
space is their span. An operator *supported on* a set `S` of qubits is `M ⊗ 1` for a matrix `M` on
the qubits of `S` (`qsbLift S M`: its matrix element between two basis configurations is
`M (i|_S) (j|_S)` when `i` and `j` agree off `S`, and `0` otherwise).

**Distance (Knill–Laflamme).** The code *detects* the operators supported on `S`
(`qsbDetects v S`) if for every such operator `E` there is a scalar `c_E` with
`⟨v r| E |v r'⟩ = c_E δ_{r r'}` for all codewords; this is the Knill–Laflamme condition in the
basis form. The code has distance `d` (`qsbHasDistance v d`) if it detects every operator
supported on fewer than `d` qubits. Since operators on `S` include all products `E_a† E_b` of
operators on subsets of `S`, distance `2t + 1` is exactly the Knill–Laflamme condition for
correcting every error on at most `t` qubits.

**Main results.**
* `qsb_reduced_independent`: if the code detects every operator supported on `A`, then for any
  partition `A ⊔ B ⊔ C` of the qubits, `∑_{b,c} v_r(a,b,c) conj(v_{r'}(a',b,c)) = δ_{r'r} σ_{aa'}`
  with `σ` independent of `r`: the reduced state on `A` carries no information about the encoded
  state (erasure of `A` is correctable).
* `qsb_entropy_R_le_C`: for a pure state on `R ⊗ A ⊗ B ⊗ C` whose `RA` and `RB` marginals are
  product states, `S(ρ_R) ≤ S(ρ_C)` (von Neumann entropies).
* `qsb_card_le_of_partition`: if the code detects every operator supported on `A` and on `B`,
  where `A`, `B`, `C` partition the qubits, then `K ≤ 2^|C|`.
* `qsb_card_mul_le`: distance `d ≥ 1` and `2(d - 1) ≤ n` give `K · 4^(d - 1) ≤ 2^n`.
* `qsb_quantum_singleton`: for `K = 2^k` with `k > 0` and distance `d ≥ 1`,
  `2(d - 1) + k ≤ n`, i.e. `n - k ≥ 2(d - 1)`.

**Assumptions.** Orthonormal codewords; the distance hypothesis as above; `d ≥ 1` (every code
has distance at least `1`, the hypothesis only excludes the vacuous `d = 0`); `k > 0` in the final
form. The hypothesis `k > 0` cannot be dropped for this definition of distance: a single
codeword (`K = 1`) satisfies the Knill–Laflamme condition for every operator, so it has every
distance, while `n - 0 ≥ 2(d - 1)` fails for large `d` (see the test file). The `K`-form
`qsb_card_mul_le` covers `K = 1` under `2(d - 1) ≤ n`.

**Not covered.** Qudit codes; degenerate-code refinements; codes given as subspaces rather than
by an orthonormal basis; the stabilizer-code version, which is QI-80.

**Proof sketch.** Take `A`, `B` of `d - 1` qubits each and `C` the rest. Let `|Ψ⟩ ∝ ∑_r |r⟩_R |v_r⟩`
be the code state maximally entangled with a reference `R`. Detection of operators on `A` (the
matrix units `|a'⟩⟨a| ⊗ 1`) gives `ρ_RA = (1/K) 1_R ⊗ σ_A`, and likewise `ρ_RB` is a product. For
the pure state on `RABC`, `S(RA) = S(BC)` and `S(RB) = S(AC)`; additivity on products and
subadditivity give `S(R) + S(A) ≤ S(B) + S(C)` and `S(R) + S(B) ≤ S(A) + S(C)`, hence
`S(R) ≤ S(C)`. With `S(R) = log K` and `S(C) ≤ |C| log 2`, `K ≤ 2^(n - 2(d - 1))`. If
`2(d - 1) > n`, split all qubits into `A`, `B` of sizes `⌊n/2⌋`, `⌈n/2⌉ < d`, giving `K ≤ 1`.
Entropy facts are Physlib's (`Sᵥₙ_subadditivity`, `Sᵥₙ_pure_complement`, `Sᵥₙ_le_log_d`, and
additivity on products via `qMutualInfo_as_qRelativeEnt`).

Catalogue: QI-26.
-/

open Matrix
open scoped ComplexConjugate

namespace Coelestis.QuantumInformation

/-! ### Operators supported on a set of qubits, and the code distance -/

/-- The operator `M ⊗ 1` on `n` qubits, for `M` acting on the qubits of `S`: the matrix element
between configurations `i` and `j` is `M (i|_S) (j|_S)` if `i` and `j` agree off `S`, else `0`. -/
def qsbLift {n : ℕ} (S : Finset (Fin n)) (M : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun i j => if ∀ q, q ∉ S → i q = j q then M (fun q => i q) (fun q => j q) else 0

/-- The matrix unit `|s⟩⟨t|`. -/
def qsbUnit {X : Type*} [DecidableEq X] (s t : X) : Matrix X X ℂ :=
  Matrix.of fun x y => if x = s ∧ y = t then 1 else 0

/-- Knill–Laflamme detection: for every operator `E` supported on `S` there is a scalar `c` with
`⟨v r| E |v r'⟩ = c δ_{r r'}` for all codewords. -/
def qsbDetects {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ M : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∃ c : ℂ,
    ∀ r r' : Fin K, star (v r) ⬝ᵥ (qsbLift S M *ᵥ v r') = if r = r' then c else 0

/-- The code has distance `d`: it detects every operator supported on fewer than `d` qubits. -/
def qsbHasDistance {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → qsbDetects v S

/-- The codewords are orthonormal. -/
def qsbOrthonormal {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) : Prop :=
  ∀ r r' : Fin K, star (v r) ⬝ᵥ v r' = if r = r' then 1 else 0

/-- Splitting a configuration of `n` qubits along a partition `A ⊔ B ⊔ C` of the sites. -/
def qsbSplit {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A Cs)
    (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) :
    (Fin n → Fin 2) ≃ (A → Fin 2) × ((B → Fin 2) × (Cs → Fin 2)) where
  toFun i := (fun q => i q, (fun q => i q, fun q => i q))
  invFun p q :=
    if hA : q ∈ A then p.1 ⟨q, hA⟩
    else if hB : q ∈ B then p.2.1 ⟨q, hB⟩
    else p.2.2 ⟨q, ((hcover q).resolve_left hA).resolve_left hB⟩
  left_inv i := by
    funext q
    by_cases hA : q ∈ A
    · simp [hA]
    · by_cases hB : q ∈ B
      · simp [hA, hB]
      · simp [hA, hB]
  right_inv p := by
    obtain ⟨a, b, c⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext q
      simp [q.2]
    · funext q
      have hqA : (q : Fin n) ∉ A := Finset.disjoint_right.mp hAB q.2
      simp [hqA, q.2]
    · funext q
      have hqA : (q : Fin n) ∉ A := Finset.disjoint_right.mp hAC q.2
      have hqB : (q : Fin n) ∉ B := Finset.disjoint_right.mp hBC q.2
      simp [hqA, hqB]

theorem qsbSplit_apply {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (i : Fin n → Fin 2) :
    qsbSplit A B Cs hAB hAC hBC hcover i =
      ((fun q : A => i q), ((fun q : B => i q), (fun q : Cs => i q))) :=
  rfl

/-- The partition hypothesis with `A` and `B` exchanged. -/
theorem qsb_cover_swap {n : ℕ} (A B Cs : Finset (Fin n))
    (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) : ∀ q, q ∈ B ∨ q ∈ A ∨ q ∈ Cs := by
  intro q
  rcases hcover q with h | h | h
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

/-- The two splittings `A ⊔ B ⊔ C` and `B ⊔ A ⊔ C` glue the same pieces to the same
configuration. -/
theorem qsb_split_swap {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (a : A → Fin 2) (b : B → Fin 2) (c : Cs → Fin 2) :
    (qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (b, c)) =
      (qsbSplit B A Cs hAB.symm hBC hAC (qsb_cover_swap A B Cs hcover)).symm (b, (a, c)) := by
  rw [Equiv.symm_apply_eq]
  have h := (qsbSplit B A Cs hAB.symm hBC hAC (qsb_cover_swap A B Cs hcover)).apply_symm_apply
    (b, (a, c))
  simp only [qsbSplit_apply, Prod.mk.injEq] at h ⊢
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-- Two configurations agree off `A` iff their `B`- and `C`-parts agree. -/
theorem qsb_offA_iff {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) (i j : Fin n → Fin 2) :
    (∀ q, q ∉ A → i q = j q) ↔
      ((fun q : B => i q) = (fun q : B => j q) ∧ (fun q : Cs => i q) = (fun q : Cs => j q)) := by
  constructor
  · intro h
    exact ⟨funext fun q => h q (Finset.disjoint_right.mp hAB q.2),
      funext fun q => h q (Finset.disjoint_right.mp hAC q.2)⟩
  · rintro ⟨hB, hC⟩ q hqA
    rcases hcover q with h | h | h
    · exact absurd h hqA
    · exact congrFun hB ⟨q, h⟩
    · exact congrFun hC ⟨q, h⟩

/-- Matrix elements of `M ⊗ 1` in split coordinates. -/
theorem qsb_lift_split {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (M : Matrix (A → Fin 2) (A → Fin 2) ℂ) (i j : Fin n → Fin 2) :
    qsbLift A M i j =
      if (qsbSplit A B Cs hAB hAC hBC hcover i).2 = (qsbSplit A B Cs hAB hAC hBC hcover j).2 then
        M (qsbSplit A B Cs hAB hAC hBC hcover i).1 (qsbSplit A B Cs hAB hAC hBC hcover j).1
      else 0 := by
  simp only [qsbLift, Matrix.of_apply, qsbSplit_apply, Prod.mk.injEq]
  by_cases h : ∀ q, q ∉ A → i q = j q
  · rw [if_pos h, if_pos ((qsb_offA_iff A B Cs hAB hAC hcover i j).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((qsb_offA_iff A B Cs hAB hAC hcover i j).mpr h'))]

/-- `(|a'⟩⟨a| ⊗ 1) y` in split coordinates. -/
theorem qsb_mulVec_unit {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (y : (Fin n → Fin 2) → ℂ) (a a' : A → Fin 2) (i : Fin n → Fin 2) :
    (qsbLift A (qsbUnit a' a) *ᵥ y) i =
      if (qsbSplit A B Cs hAB hAC hBC hcover i).1 = a' then
        y ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (qsbSplit A B Cs hAB hAC hBC hcover i).2))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (qsbSplit A B Cs hAB hAC hBC hcover).symm.sum_comp]
  simp only [qsb_lift_split A B Cs hAB hAC hBC hcover, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : (qsbSplit A B Cs hAB hAC hBC hcover i).1 = a' <;> simp [qsbUnit, h]

/-- The matrix element `⟨x| (|a'⟩⟨a| ⊗ 1) |y⟩` is the partial inner product over `B ⊔ C`. -/
theorem qsb_sandwich {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (x y : (Fin n → Fin 2) → ℂ) (a a' : A → Fin 2) :
    star x ⬝ᵥ (qsbLift A (qsbUnit a' a) *ᵥ y) =
      ∑ b : B → Fin 2, ∑ c : Cs → Fin 2,
        y ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (b, c))) *
          conj (x ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a', (b, c)))) := by
  simp only [dotProduct, qsb_mulVec_unit A B Cs hAB hAC hBC hcover y a a', Pi.star_apply]
  rw [← (qsbSplit A B Cs hAB hAC hBC hcover).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single a']
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp [mul_comm]
  · intro a1 h
    simp [h]

/-- **Erasure of a detectable region.** If the code detects every operator supported on `A`, the
partial inner products over the complement of `A` are `δ_{r'r} σ_{aa'}` with `σ` independent of
the codewords: the reduced state on `A` is the same for every encoded state. -/
theorem qsb_reduced_independent {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ)
    (A B Cs : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A Cs) (hBC : Disjoint B Cs)
    (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) (hA : qsbDetects v A) :
    ∃ σ : Matrix (A → Fin 2) (A → Fin 2) ℂ, ∀ (r r' : Fin K) (a a' : A → Fin 2),
      ∑ b : B → Fin 2, ∑ c : Cs → Fin 2,
        v r ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (b, c))) *
          conj (v r' ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a', (b, c)))) =
        if r' = r then σ a a' else 0 := by
  unfold qsbDetects at hA
  choose c hc using hA
  refine ⟨fun a a' => c (qsbUnit a' a), fun r r' a a' => ?_⟩
  rw [← qsb_sandwich A B Cs hAB hAC hBC hcover (v r') (v r) a a', hc]

/-! ### Matrix entries of partial traces and relabellings (Physlib `MState`) -/

section Entries

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem qsb_traceRight_m (ρ : MState (X × Y)) (i j : X) :
    ρ.traceRight.m i j = ∑ k, ρ.m (i, k) (j, k) :=
  rfl

theorem qsb_traceLeft_m (ρ : MState (X × Y)) (i j : Y) :
    ρ.traceLeft.m i j = ∑ k, ρ.m (k, i) (k, j) :=
  rfl

theorem qsb_prod_m (ρ : MState X) (σ : MState Y) (i j : X) (k l : Y) :
    (ρ ⊗ᴹ σ).m (i, k) (j, l) = ρ.m i j * σ.m k l :=
  rfl

/-- A state whose matrix elements factor as `α x x' * β y y'` is the product of its marginals. -/
theorem qsb_eq_prod_of_m (ρ : MState (X × Y)) (α : Matrix X X ℂ) (β : Matrix Y Y ℂ)
    (h : ∀ x x' y y', ρ.m (x, y) (x', y') = α x x' * β y y') :
    ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
  have htr : (∑ x, α x x) * (∑ y, β y y) = 1 := by
    have h1 := ρ.tr'
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h] at h1
    rw [Finset.sum_mul]
    simpa only [Finset.mul_sum] using h1
  apply MState.ext_m
  ext i j
  obtain ⟨x, y⟩ := i
  obtain ⟨x', y'⟩ := j
  rw [qsb_prod_m, qsb_traceRight_m, qsb_traceLeft_m]
  simp only [h]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination (-(α x x' * β y y')) * htr

end Entries

theorem qsb_sum_swap23 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℂ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ z, ∑ y, f x y z :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem qsb_sum_rot {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℂ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ x, ∑ y, f x y z :=
  (qsb_sum_swap23 f).trans Finset.sum_comm

/-! ### Von Neumann entropy facts (product states, maximally mixed state) -/

/-- Entropy is additive on product states (as in `Coelestis.Nonequilibrium.LandauerBound`). -/
theorem qsb_Sᵥₙ_prod {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  have h := qMutualInfo_as_qRelativeEnt (ρ ⊗ᴹ σ)
  rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq, qRelEntropy_self] at h
  have h0 : qMutualInfo (ρ ⊗ᴹ σ) = 0 := EReal.coe_eq_zero.mp h
  simp only [qMutualInfo, MState.traceRight_prod_eq, MState.traceLeft_prod_eq] at h0
  linarith

theorem qsb_Sᵥₙ_ofClassical {d : Type*} [Fintype d] [DecidableEq d]
    (p : ProbDistribution d) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  have h_diag : (MState.ofClassical p).M = HermitianMat.diagonal ℂ (fun x => p x) := rfl
  rw [h_diag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [Hₛ, H₁]

/-- The maximally mixed state on `d` has entropy `log |d|`. -/
theorem qsb_Sᵥₙ_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Sᵥₙ (MState.uniform : MState d) = Real.log (Finset.univ.card (α := d)) := by
  rw [MState.uniform, qsb_Sᵥₙ_ofClassical, Hₛ_uniform]

theorem qsb_uniform_m {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] (i j : d) :
    (MState.uniform : MState d).m i j = if i = j then ((Fintype.card d : ℂ))⁻¹ else 0 := by
  have h : (MState.uniform : MState d).M =
      HermitianMat.diagonal ℂ (fun x => (ProbDistribution.uniform x : ℝ)) := rfl
  rw [← MState.mat_M, h, HermitianMat.diagonal_mat, Matrix.diagonal_apply]
  split_ifs <;> simp [Finset.card_univ]

/-- A ket proportional to a nonzero vector `u`. -/
theorem qsb_exists_ket {X : Type*} [Fintype X] (u : X → ℂ) (h : ∃ x, u x ≠ 0) :
    ∃ (ψ : Ket X) (γ : ℂ), ∀ x y, ψ x * conj (ψ y) = γ * (u x * conj (u y)) := by
  refine ⟨Ket.normalize u h, ((Real.sqrt (∑ z, ‖u z‖ ^ 2) : ℂ) *
    (Real.sqrt (∑ z, ‖u z‖ ^ 2) : ℂ))⁻¹, fun x y => ?_⟩
  have hx : (Ket.normalize u h) x = u x / ((Real.sqrt (∑ z, ‖u z‖ ^ 2) : ℝ) : ℂ) := rfl
  have hy : (Ket.normalize u h) y = u y / ((Real.sqrt (∑ z, ‖u z‖ ^ 2) : ℝ) : ℂ) := rfl
  rw [hx, hy, map_div₀, Complex.conj_ofReal, div_mul_div_comm, div_eq_inv_mul]

/-! ### The entropy argument -/

/-- Regrouping `R ⊗ (A ⊗ (B ⊗ C))` as `(R ⊗ B) ⊗ (A ⊗ C)`. -/
def qsbSwapEquiv (dR dA dB dC : Type*) : (dR × dB) × (dA × dC) ≃ dR × (dA × (dB × dC)) where
  toFun x := (x.1.1, (x.2.1, (x.1.2, x.2.2)))
  invFun y := ((y.1, y.2.2.1), (y.2.1, y.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

section Entropy

variable {dR dA dB dC : Type*} [Fintype dR] [DecidableEq dR] [Fintype dA] [DecidableEq dA]
  [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]

/-- The pure state regrouped as `(R ⊗ A) ⊗ (B ⊗ C)`. -/
noncomputable def qsbTau1 (ψ : Ket (dR × (dA × (dB × dC)))) :
    MState ((dR × dA) × (dB × dC)) :=
  (MState.pure ψ).relabel (Equiv.prodAssoc dR dA (dB × dC))

/-- The pure state regrouped as `(R ⊗ B) ⊗ (A ⊗ C)`. -/
noncomputable def qsbTau2 (ψ : Ket (dR × (dA × (dB × dC)))) :
    MState ((dR × dB) × (dA × dC)) :=
  (MState.pure ψ).relabel (qsbSwapEquiv dR dA dB dC)

theorem qsb_tau1_m (ψ : Ket (dR × (dA × (dB × dC)))) (r r' : dR) (a a' : dA)
    (x x' : dB × dC) :
    (qsbTau1 ψ).m ((r, a), x) ((r', a'), x') = ψ (r, (a, x)) * conj (ψ (r', (a', x'))) :=
  rfl

theorem qsb_tau2_m (ψ : Ket (dR × (dA × (dB × dC)))) (r r' : dR) (b b' : dB) (a a' : dA)
    (c c' : dC) :
    (qsbTau2 ψ).m ((r, b), (a, c)) ((r', b'), (a', c')) =
      ψ (r, (a, (b, c))) * conj (ψ (r', (a', (b', c')))) :=
  rfl

theorem qsb_A_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceRight.traceLeft = (qsbTau2 ψ).traceLeft.traceRight := by
  apply MState.ext_m
  ext a a'
  simp only [qsb_traceLeft_m, qsb_traceRight_m, qsb_tau1_m, qsb_tau2_m,
    Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact Finset.sum_comm
    | exact qsb_sum_swap23 _
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

theorem qsb_B_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceRight.traceLeft = (qsbTau1 ψ).traceLeft.traceRight := by
  apply MState.ext_m
  ext b b'
  simp only [qsb_traceLeft_m, qsb_traceRight_m, qsb_tau1_m, qsb_tau2_m,
    Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact Finset.sum_comm
    | exact qsb_sum_swap23 _
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

theorem qsb_R1_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceRight.traceRight = (MState.pure ψ).traceRight := by
  apply MState.ext_m
  ext r r'
  simp only [qsb_traceRight_m, qsb_tau1_m, MState.pure_apply, Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact Finset.sum_comm
    | exact qsb_sum_swap23 _
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

theorem qsb_R2_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceRight.traceRight = (MState.pure ψ).traceRight := by
  apply MState.ext_m
  ext r r'
  simp only [qsb_traceRight_m, qsb_tau2_m, MState.pure_apply, Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact Finset.sum_comm
    | exact qsb_sum_swap23 _
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

theorem qsb_C1_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceLeft.traceLeft = (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  apply MState.ext_m
  ext c c'
  simp only [qsb_traceLeft_m, qsb_tau1_m, MState.pure_apply, Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact qsb_sum_swap23 _
    | exact Finset.sum_comm
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

theorem qsb_C2_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceLeft.traceLeft = (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  apply MState.ext_m
  ext c c'
  simp only [qsb_traceLeft_m, qsb_tau2_m, MState.pure_apply, Fintype.sum_prod_type]
  all_goals first
    | rfl
    | exact qsb_sum_rot _
    | exact (qsb_sum_rot _).symm
    | exact qsb_sum_swap23 _
    | exact Finset.sum_comm
    | exact (qsb_sum_rot _).trans (qsb_sum_swap23 _)

/-- **Entropy inequality.** For a pure state on `R ⊗ A ⊗ B ⊗ C` whose `RA` and `RB` marginals
are product states (matrix elements `α_{rr'} β_{aa'}`, resp. `α_{rr'} β_{bb'}`), the entropy of
`R` is at most the entropy of `C`. -/
theorem qsb_entropy_R_le_C (ψ : Ket (dR × (dA × (dB × dC))))
    (hDecA : ∃ (α : Matrix dR dR ℂ) (β : Matrix dA dA ℂ), ∀ r r' a a',
      ∑ b, ∑ c, ψ (r, (a, (b, c))) * conj (ψ (r', (a', (b, c)))) = α r r' * β a a')
    (hDecB : ∃ (α : Matrix dR dR ℂ) (β : Matrix dB dB ℂ), ∀ r r' b b',
      ∑ a, ∑ c, ψ (r, (a, (b, c))) * conj (ψ (r', (a, (b', c)))) = α r r' * β b b') :
    Sᵥₙ (MState.pure ψ).traceRight ≤ Sᵥₙ (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  obtain ⟨αA, βA, hA⟩ := hDecA
  obtain ⟨αB, βB, hB⟩ := hDecB
  have hprodA : (qsbTau1 ψ).traceRight =
      (qsbTau1 ψ).traceRight.traceRight ⊗ᴹ (qsbTau1 ψ).traceRight.traceLeft := by
    apply qsb_eq_prod_of_m _ αA βA
    intro r r' a a'
    simp only [qsb_traceRight_m, qsb_tau1_m, Fintype.sum_prod_type]
    exact hA r r' a a'
  have hprodB : (qsbTau2 ψ).traceRight =
      (qsbTau2 ψ).traceRight.traceRight ⊗ᴹ (qsbTau2 ψ).traceRight.traceLeft := by
    apply qsb_eq_prod_of_m _ αB βB
    intro r r' b b'
    simp only [qsb_traceRight_m, qsb_tau2_m, Fintype.sum_prod_type]
    exact hB r r' b b'
  have hRA := congrArg Sᵥₙ hprodA
  rw [qsb_Sᵥₙ_prod] at hRA
  have hRB := congrArg Sᵥₙ hprodB
  rw [qsb_Sᵥₙ_prod] at hRB
  have hcompA : Sᵥₙ (qsbTau1 ψ).traceLeft = Sᵥₙ (qsbTau1 ψ).traceRight :=
    Sᵥₙ_pure_complement ψ (Equiv.prodAssoc dR dA (dB × dC))
  have hcompB : Sᵥₙ (qsbTau2 ψ).traceLeft = Sᵥₙ (qsbTau2 ψ).traceRight :=
    Sᵥₙ_pure_complement ψ (qsbSwapEquiv dR dA dB dC)
  have hsubA := Sᵥₙ_subadditivity (qsbTau1 ψ).traceLeft
  have hsubB := Sᵥₙ_subadditivity (qsbTau2 ψ).traceLeft
  rw [qsb_A_eq ψ, qsb_R1_eq ψ] at hRA
  rw [qsb_B_eq ψ, qsb_R2_eq ψ] at hRB
  rw [qsb_C1_eq ψ] at hsubA
  rw [qsb_C2_eq ψ] at hsubB
  linarith

end Entropy

/-! ### From the distance to the bound -/

/-- The amplitudes `v_r(e⁻¹ p)` of the code state entangled with the reference, in split
coordinates `p`. -/
def qsbCodeVec {K : ℕ} {X P : Type*} (v : Fin K → X → ℂ) (e : X ≃ P) : Fin K × P → ℂ :=
  fun x => v x.1 (e.symm x.2)

theorem qsbCodeVec_apply {K : ℕ} {X P : Type*} (v : Fin K → X → ℂ) (e : X ≃ P) (r : Fin K)
    (p : P) : qsbCodeVec v e (r, p) = v r (e.symm p) :=
  rfl

/-- **Partition bound.** If `A`, `B`, `C` partition the qubits and the code detects every
operator supported on `A` and every operator supported on `B`, then `K ≤ 2^|C|`. -/
theorem qsb_card_le_of_partition {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (hK : 0 < K)
    (hON : qsbOrthonormal v) (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (hA : qsbDetects v A) (hB : qsbDetects v B) : K ≤ 2 ^ Cs.card := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne : ∃ x, qsbCodeVec v (qsbSplit A B Cs hAB hAC hBC hcover) x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := hON ⟨0, hK⟩ ⟨0, hK⟩
    rw [if_pos rfl] at h1
    have h0 : star (v ⟨0, hK⟩) ⬝ᵥ v ⟨0, hK⟩ = 0 := by
      rw [dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      have := hcon (⟨0, hK⟩, qsbSplit A B Cs hAB hAC hBC hcover i)
      rw [qsbCodeVec_apply, Equiv.symm_apply_apply] at this
      rw [this, mul_zero]
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨ψ, γ, hγ⟩ := qsb_exists_ket _ hne
  obtain ⟨σA, hσA⟩ := qsb_reduced_independent v A B Cs hAB hAC hBC hcover hA
  obtain ⟨σB, hσB⟩ := qsb_reduced_independent v B A Cs hAB.symm hBC hAC
    (qsb_cover_swap A B Cs hcover) hB
  have hcore := qsb_entropy_R_le_C ψ
    ⟨fun r r' => γ * if r' = r then 1 else 0, σA, fun r r' a a' => by
      show _ = (γ * if r' = r then 1 else 0) * σA a a'
      simp only [hγ, ← Finset.mul_sum, qsbCodeVec_apply]
      rw [hσA r r' a a']
      split_ifs <;> ring⟩
    ⟨fun r r' => γ * if r' = r then 1 else 0, σB, fun r r' b b' => by
      show _ = (γ * if r' = r then 1 else 0) * σB b b'
      simp only [hγ, ← Finset.mul_sum, qsbCodeVec_apply,
        qsb_split_swap A B Cs hAB hAC hBC hcover]
      rw [hσB r r' b b']
      split_ifs <;> ring⟩
  -- the reference is maximally mixed
  have hRm : ∀ r r' : Fin K, (MState.pure ψ).traceRight.m r r' = γ * if r' = r then 1 else 0 := by
    intro r r'
    rw [qsb_traceRight_m]
    simp only [MState.pure_apply, hγ, ← Finset.mul_sum, qsbCodeVec_apply]
    have hsum : ∑ k, v r ((qsbSplit A B Cs hAB hAC hBC hcover).symm k) *
        conj (v r' ((qsbSplit A B Cs hAB hAC hBC hcover).symm k)) =
        ∑ i, v r i * conj (v r' i) :=
      Equiv.sum_comp (qsbSplit A B Cs hAB hAC hBC hcover).symm (fun i => v r i * conj (v r' i))
    rw [hsum, ← hON r' r]
    simp only [dotProduct, Pi.star_apply, starRingEnd_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hR : (MState.pure ψ).traceRight = MState.uniform := by
    have htr := (MState.pure ψ).traceRight.tr'
    have hsumγ : (K : ℂ) * γ = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, hRm, eq_self_iff_true, if_true, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
      linear_combination htr
    have hγ' : γ = (K : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hsumγ)
    apply MState.ext_m
    ext r r'
    rw [hRm, qsb_uniform_m, hγ', Fintype.card_fin]
    by_cases h : r = r'
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [hR, qsb_Sᵥₙ_uniform] at hcore
  have hC := Sᵥₙ_le_log_d (MState.pure ψ).traceLeft.traceLeft.traceLeft
  have h1 : Real.log (K : ℝ) ≤ Sᵥₙ (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
    simpa using hcore
  have h2 : Sᵥₙ (MState.pure ψ).traceLeft.traceLeft.traceLeft ≤
      Real.log ((2 : ℝ) ^ Cs.card) := by
    simpa [Fintype.card_fun, Fintype.card_coe] using hC
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h3 := (Real.log_le_log_iff hKpos (by positivity)).mp (h1.trans h2)
  exact_mod_cast h3

/-- Any `a + b ≤ n` can be realized by a partition `A ⊔ B ⊔ C` of the `n` qubits. -/
theorem qsb_exists_partition {n : ℕ} (a b : ℕ) (hab : a + b ≤ n) :
    ∃ A B Cs : Finset (Fin n), Disjoint A B ∧ Disjoint A Cs ∧ Disjoint B Cs ∧
      (∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) ∧ A.card = a ∧ B.card = b ∧ Cs.card = n - a - b := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (show a ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨B, hBsub, hB⟩ := Finset.exists_subset_card_eq
    (show b ≤ Aᶜ.card by rw [Finset.card_compl, Fintype.card_fin, hA]; omega)
  have hAB : Disjoint A B := Finset.disjoint_of_subset_right hBsub disjoint_compl_right
  refine ⟨A, B, (A ∪ B)ᶜ, hAB, ?_, ?_, ?_, hA, hB, ?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro q hqA hq
    exact Finset.mem_compl.mp hq (Finset.mem_union_left _ hqA)
  · refine Finset.disjoint_left.mpr ?_
    intro q hqB hq
    exact Finset.mem_compl.mp hq (Finset.mem_union_right _ hqB)
  · intro q
    by_cases hqA : q ∈ A
    · exact Or.inl hqA
    · by_cases hqB : q ∈ B
      · exact Or.inr (Or.inl hqB)
      · exact Or.inr (Or.inr (Finset.mem_compl.mpr (by simp [hqA, hqB])))
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAB, hA, hB]
    omega

/-- **Quantum Singleton bound, dimension form.** A code of `K ≥ 1` orthonormal codewords on `n`
qubits with distance `d ≥ 1` and `2(d - 1) ≤ n` satisfies `K · 4^(d - 1) ≤ 2^n`. -/
theorem qsb_card_mul_le {n K d : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (hK : 0 < K)
    (hON : qsbOrthonormal v) (hd : 1 ≤ d) (hdist : qsbHasDistance v d)
    (hdn : 2 * (d - 1) ≤ n) : K * 4 ^ (d - 1) ≤ 2 ^ n := by
  obtain ⟨A, B, Cs, hAB, hAC, hBC, hcover, hA, hB, hCs⟩ :=
    qsb_exists_partition (n := n) (d - 1) (d - 1) (by omega)
  have hK2 := qsb_card_le_of_partition v hK hON A B Cs hAB hAC hBC hcover
    (hdist A (by omega)) (hdist B (by omega))
  rw [hCs] at hK2
  calc K * 4 ^ (d - 1) ≤ 2 ^ (n - (d - 1) - (d - 1)) * 4 ^ (d - 1) := Nat.mul_le_mul hK2 le_rfl
    _ = 2 ^ n := by
      rw [show (4 : ℕ) ^ (d - 1) = 2 ^ ((d - 1) + (d - 1)) by
          rw [← two_mul, pow_mul] <;> norm_num, ← pow_add]
      congr 1
      omega

/-- **Quantum Singleton bound.** An `[[n, k, d]]` qubit code (`2^k` orthonormal codewords,
distance `d ≥ 1` in the Knill–Laflamme sense) with `k > 0` satisfies `n - k ≥ 2(d - 1)`, stated
in `ℕ` as `2(d - 1) + k ≤ n`. -/
theorem qsb_quantum_singleton {n k d : ℕ} (v : Fin (2 ^ k) → (Fin n → Fin 2) → ℂ) (hk : 0 < k)
    (hON : qsbOrthonormal v) (hd : 1 ≤ d) (hdist : qsbHasDistance v d) :
    2 * (d - 1) + k ≤ n := by
  have hK : 0 < 2 ^ k := by positivity
  rcases le_or_gt (2 * (d - 1)) n with hdn | hdn
  · have h := qsb_card_mul_le v hK hON hd hdist hdn
    rw [show (4 : ℕ) ^ (d - 1) = 2 ^ (2 * (d - 1)) by rw [pow_mul] <;> norm_num,
      ← pow_add] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
    omega
  · obtain ⟨A, B, Cs, hAB, hAC, hBC, hcover, hA, hB, hCs⟩ :=
      qsb_exists_partition (n := n) (n / 2) (n - n / 2) (by omega)
    have h := qsb_card_le_of_partition v hK hON A B Cs hAB hAC hBC hcover
      (hdist A (by omega)) (hdist B (by omega))
    rw [hCs, show n - n / 2 - (n - n / 2) = 0 by omega, pow_zero] at h
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

end Coelestis.QuantumInformation
