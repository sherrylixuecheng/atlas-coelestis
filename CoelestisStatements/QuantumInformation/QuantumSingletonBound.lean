import QuantumInfo.Entropy.SSA
import QuantumInfo.Entropy.Relative

/-!
# QI-26 · Quantum Singleton bound for qubit codes (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumInformation/QuantumSingletonBound.lean` under the same names.

Catalogue: QI-26.
-/

open Matrix
open scoped ComplexConjugate

namespace Coelestis.QuantumInformation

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

/-- Proof auxiliary · Evaluation of the three-block basis splitting. -/
theorem qsbSplit_apply {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (i : Fin n → Fin 2) :
    qsbSplit A B Cs hAB hAC hBC hcover i =
      ((fun q : A => i q), ((fun q : B => i q), (fun q : Cs => i q))) := by
  sorry

/-- Proof auxiliary · Swapping two blocks preserves the covering disjunction. -/
theorem qsb_cover_swap {n : ℕ} (A B Cs : Finset (Fin n))
    (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) : ∀ q, q ∈ B ∨ q ∈ A ∨ q ∈ Cs := by
  sorry

/-- Proof auxiliary · Recombining three-block labels after swapping the first two blocks. -/
theorem qsb_split_swap {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (a : A → Fin 2) (b : B → Fin 2) (c : Cs → Fin 2) :
    (qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (b, c)) =
      (qsbSplit B A Cs hAB.symm hBC hAC (qsb_cover_swap A B Cs hcover)).symm (b, (a, c)) := by
  sorry

/-- Proof auxiliary · Off-block agreement is agreement on the other two blocks. -/
theorem qsb_offA_iff {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) (i j : Fin n → Fin 2) :
    (∀ q, q ∉ A → i q = j q) ↔
      ((fun q : B => i q) = (fun q : B => j q) ∧ (fun q : Cs => i q) = (fun q : Cs => j q)) := by
  sorry

/-- Formalization result · Three-block matrix entries of a lifted local operator. -/
theorem qsb_lift_split {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (M : Matrix (A → Fin 2) (A → Fin 2) ℂ) (i j : Fin n → Fin 2) :
    qsbLift A M i j =
      if (qsbSplit A B Cs hAB hAC hBC hcover i).2 = (qsbSplit A B Cs hAB hAC hBC hcover j).2 then
        M (qsbSplit A B Cs hAB hAC hBC hcover i).1 (qsbSplit A B Cs hAB hAC hBC hcover j).1
      else 0 := by
  sorry

/-- Proof auxiliary · Action of a lifted local matrix unit on a vector. -/
theorem qsb_mulVec_unit {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (y : (Fin n → Fin 2) → ℂ) (a a' : A → Fin 2) (i : Fin n → Fin 2) :
    (qsbLift A (qsbUnit a' a) *ᵥ y) i =
      if (qsbSplit A B Cs hAB hAC hBC hcover i).1 = a' then
        y ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (qsbSplit A B Cs hAB hAC hBC hcover i).2))
      else 0 := by
  sorry

/-- Formalization result · Three-block matrix coefficient of a lifted local matrix unit. -/
theorem qsb_sandwich {n : ℕ} (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (x y : (Fin n → Fin 2) → ℂ) (a a' : A → Fin 2) :
    star x ⬝ᵥ (qsbLift A (qsbUnit a' a) *ᵥ y) =
      ∑ b : B → Fin 2, ∑ c : Cs → Fin 2,
        y ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a, (b, c))) *
          conj (x ((qsbSplit A B Cs hAB hAC hBC hcover).symm (a', (b, c)))) := by
  sorry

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
  sorry

section Entries

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Proof auxiliary · Matrix entries of the right partial trace. -/
theorem qsb_traceRight_m (ρ : MState (X × Y)) (i j : X) :
    ρ.traceRight.m i j = ∑ k, ρ.m (i, k) (j, k) := by
  sorry

/-- Proof auxiliary · Matrix entries of the left partial trace. -/
theorem qsb_traceLeft_m (ρ : MState (X × Y)) (i j : Y) :
    ρ.traceLeft.m i j = ∑ k, ρ.m (k, i) (k, j) := by
  sorry

/-- Proof auxiliary · Matrix entries of the product state. -/
theorem qsb_prod_m (ρ : MState X) (σ : MState Y) (i j : X) (k l : Y) :
    (ρ ⊗ᴹ σ).m (i, k) (j, l) = ρ.m i j * σ.m k l := by
  sorry

/-- Formalization result · Entrywise factorization implies a product of the marginals. -/
theorem qsb_eq_prod_of_m (ρ : MState (X × Y)) (α : Matrix X X ℂ) (β : Matrix Y Y ℂ)
    (h : ∀ x x' y y', ρ.m (x, y) (x', y') = α x x' * β y y') :
    ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
  sorry

end Entries

/-- Proof auxiliary · Interchange of the last two finite sum indices. -/
theorem qsb_sum_swap23 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℂ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ z, ∑ y, f x y z := by
  sorry

/-- Proof auxiliary · Cyclic rotation of three finite sum indices. -/
theorem qsb_sum_rot {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℂ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ x, ∑ y, f x y z := by
  sorry

/-- Von Neumann entropy is additive for product states. -/
theorem qsb_Sᵥₙ_prod {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  sorry

/-- Von Neumann entropy of a classical state equals its classical entropy. -/
theorem qsb_Sᵥₙ_ofClassical {d : Type*} [Fintype d] [DecidableEq d]
    (p : ProbDistribution d) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  sorry

/-- Entropy of the uniform classical state equals log dimension. -/
theorem qsb_Sᵥₙ_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Sᵥₙ (MState.uniform : MState d) = Real.log (Finset.univ.card (α := d)) := by
  sorry

/-- Proof auxiliary · Matrix entries of the uniform state. -/
theorem qsb_uniform_m {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] (i j : d) :
    (MState.uniform : MState d).m i j = if i = j then ((Fintype.card d : ℂ))⁻¹ else 0 := by
  sorry

/-- Formalization result · Every matrix state has a unit-vector purification. -/
theorem qsb_exists_ket {X : Type*} [Fintype X] (u : X → ℂ) (h : ∃ x, u x ≠ 0) :
    ∃ (ψ : Ket X) (γ : ℂ), ∀ x y, ψ x * conj (ψ y) = γ * (u x * conj (u y)) := by
  sorry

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

/-- Proof auxiliary · Matrix entries of the first relabeled purification state. -/
theorem qsb_tau1_m (ψ : Ket (dR × (dA × (dB × dC)))) (r r' : dR) (a a' : dA)
    (x x' : dB × dC) :
    (qsbTau1 ψ).m ((r, a), x) ((r', a'), x') = ψ (r, (a, x)) * conj (ψ (r', (a', x'))) := by
  sorry

/-- Proof auxiliary · Matrix entries of the second relabeled purification state. -/
theorem qsb_tau2_m (ψ : Ket (dR × (dA × (dB × dC)))) (r r' : dR) (b b' : dB) (a a' : dA)
    (c c' : dC) :
    (qsbTau2 ψ).m ((r, b), (a, c)) ((r', b'), (a', c')) =
      ψ (r, (a, (b, c))) * conj (ψ (r', (a', (b', c')))) := by
  sorry

/-- Proof auxiliary · The two regroupings give the same marginal on A. -/
theorem qsb_A_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceRight.traceLeft = (qsbTau2 ψ).traceLeft.traceRight := by
  sorry

/-- Proof auxiliary · The two regroupings give the same marginal on B. -/
theorem qsb_B_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceRight.traceLeft = (qsbTau1 ψ).traceLeft.traceRight := by
  sorry

/-- Proof auxiliary · The first regrouping preserves the reference marginal. -/
theorem qsb_R1_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceRight.traceRight = (MState.pure ψ).traceRight := by
  sorry

/-- Proof auxiliary · The second regrouping preserves the reference marginal. -/
theorem qsb_R2_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceRight.traceRight = (MState.pure ψ).traceRight := by
  sorry

/-- Proof auxiliary · The first regrouping preserves the marginal on C. -/
theorem qsb_C1_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau1 ψ).traceLeft.traceLeft = (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  sorry

/-- Proof auxiliary · The second regrouping preserves the marginal on C. -/
theorem qsb_C2_eq (ψ : Ket (dR × (dA × (dB × dC)))) :
    (qsbTau2 ψ).traceLeft.traceLeft = (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  sorry

/-- **Entropy inequality.** For a pure state on `R ⊗ A ⊗ B ⊗ C` whose `RA` and `RB` marginals
are product states (matrix elements `α_{rr'} β_{aa'}`, resp. `α_{rr'} β_{bb'}`), the entropy of
`R` is at most the entropy of `C`. -/
theorem qsb_entropy_R_le_C (ψ : Ket (dR × (dA × (dB × dC))))
    (hDecA : ∃ (α : Matrix dR dR ℂ) (β : Matrix dA dA ℂ), ∀ r r' a a',
      ∑ b, ∑ c, ψ (r, (a, (b, c))) * conj (ψ (r', (a', (b, c)))) = α r r' * β a a')
    (hDecB : ∃ (α : Matrix dR dR ℂ) (β : Matrix dB dB ℂ), ∀ r r' b b',
      ∑ a, ∑ c, ψ (r, (a, (b, c))) * conj (ψ (r', (a, (b', c)))) = α r r' * β b b') :
    Sᵥₙ (MState.pure ψ).traceRight ≤ Sᵥₙ (MState.pure ψ).traceLeft.traceLeft.traceLeft := by
  sorry

end Entropy

/-- The amplitudes `v_r(e⁻¹ p)` of the code state entangled with the reference, in split
coordinates `p`. -/
def qsbCodeVec {K : ℕ} {X P : Type*} (v : Fin K → X → ℂ) (e : X ≃ P) : Fin K × P → ℂ :=
  fun x => v x.1 (e.symm x.2)

/-- Proof auxiliary · Evaluation of the entangled code vector. -/
theorem qsbCodeVec_apply {K : ℕ} {X P : Type*} (v : Fin K → X → ℂ) (e : X ≃ P) (r : Fin K)
    (p : P) : qsbCodeVec v e (r, p) = v r (e.symm p) := by
  sorry

/-- **Partition bound.** If `A`, `B`, `C` partition the qubits and the code detects every
operator supported on `A` and every operator supported on `B`, then `K ≤ 2^|C|`. -/
theorem qsb_card_le_of_partition {n K : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (hK : 0 < K)
    (hON : qsbOrthonormal v) (A B Cs : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A Cs) (hBC : Disjoint B Cs) (hcover : ∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs)
    (hA : qsbDetects v A) (hB : qsbDetects v B) : K ≤ 2 ^ Cs.card := by
  sorry

/-- Formalization result · Existence of a disjoint covering partition with prescribed block sizes. -/
theorem qsb_exists_partition {n : ℕ} (a b : ℕ) (hab : a + b ≤ n) :
    ∃ A B Cs : Finset (Fin n), Disjoint A B ∧ Disjoint A Cs ∧ Disjoint B Cs ∧
      (∀ q, q ∈ A ∨ q ∈ B ∨ q ∈ Cs) ∧ A.card = a ∧ B.card = b ∧ Cs.card = n - a - b := by
  sorry

/-- **Quantum Singleton bound, dimension form.** A code of `K ≥ 1` orthonormal codewords on `n`
qubits with distance `d ≥ 1` and `2(d - 1) ≤ n` satisfies `K · 4^(d - 1) ≤ 2^n`. -/
theorem qsb_card_mul_le {n K d : ℕ} (v : Fin K → (Fin n → Fin 2) → ℂ) (hK : 0 < K)
    (hON : qsbOrthonormal v) (hd : 1 ≤ d) (hdist : qsbHasDistance v d)
    (hdn : 2 * (d - 1) ≤ n) : K * 4 ^ (d - 1) ≤ 2 ^ n := by
  sorry

/-- **Quantum Singleton bound.** An `[[n, k, d]]` qubit code (`2^k` orthonormal codewords,
distance `d ≥ 1` in the Knill–Laflamme sense) with `k > 0` satisfies `n - k ≥ 2(d - 1)`, stated
in `ℕ` as `2(d - 1) + k ≤ n`. -/
theorem qsb_quantum_singleton {n k d : ℕ} (v : Fin (2 ^ k) → (Fin n → Fin 2) → ℂ) (hk : 0 < k)
    (hON : qsbOrthonormal v) (hd : 1 ≤ d) (hdist : qsbHasDistance v d) :
    2 * (d - 1) + k ≤ n := by
  sorry

end Coelestis.QuantumInformation
