import Coelestis.QuantumInformation.StabilizerTableauSynthesis
import Coelestis.QuantumInformation.GottesmanKnillAssembly

/-!
# QI-125 · Gottesman–Knill theorem with stabilizer-tableau input

**Theory.** Gottesman–Knill: a Clifford circuit acting on a stabilizer state, followed by Pauli
measurements, can be simulated classically at a cost polynomial in the numbers of qubits, gates
and measurements. In this version the stabilizer input is given by its *tableau*: `n` signed
Pauli generators on `n` qubits, not by a preparation circuit.

**Setting.** `n` qubits; the tableau is a sign bit `s i : Bool` and a Pauli label string
`p i : Fin n → Fin 4` for each row `i : Fin n`, i.e. the generators `(-1)^{s i} P_{p i}`
(`gkPauliMat (gkSignPhase (s i), p i)`). Explicit hypotheses: the rows commute (`hComm`, the
binary symplectic form vanishes) and their binary symplectic vectors are linearly independent
over `ℤ/2` (`hIndep`). Gates, circuit matrices, the sampler `gkRun`, the operation count and the
path weight are those of QI-25.1 (`GottesmanKnillAssembly`, QI-117, QI-121). States are vectors
`(Fin n → Fin 2) → ℂ`; `gkBasisVec a` is the computational basis vector `|a⟩` and `gkStateCol ψ`
places `ψ` in the column used by QI-25.1.

**Results.**
* `gk_zType_basis_state` (QI-125.1): `n` signed Z-type generators whose binary vectors span every
  single-qubit `Z_k` stabilize a computational basis vector `|a⟩`, and every vector they
  stabilize is a multiple of `|a⟩`. The bit string `a` is the unique solution of the parity
  equations `Σ_j z_{ij} a_j = s_i` over `ℤ/2`; it is derived, not supplied.
* `gk_tableau_preparation` (QI-125.2): for a commuting, independent tableau there are a Clifford
  circuit `Q` of at most `15 n²` H/S/CNOT gates and a bit string `a` such that `Q|a⟩` is
  stabilized by every tableau generator and every stabilized vector is a multiple of `Q|a⟩`.
* `gottesmanKnill_tableauInput` (QI-125.3): with `Q` and `a` from the tableau alone, for every
  further Clifford circuit `P` and every list of signed Pauli measurements (with fair coins), the
  classical sampler returns one outcome per measurement within
  `|xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted operations, and for every normalized state `ψ`
  stabilized by the tableau, the projected state of the returned outcomes applied to `Pψ` has
  squared norm equal to the sampler's path weight (the joint Born probability).

**Proof sketch.** QI-137.3/.4 give an H/S/CNOT circuit `C` (at most `n (5n)` gates) after which
every generator is Z-type and their binary span contains every `Z_k`. The phases stay signs
(`gkCircuitUpdate_sign`). A signed Z-type string acts diagonally on the computational basis by
the sign `(-1)^{s + Σ_j z_j b_j}`, so a stabilized vector is supported on bit strings solving the
parity equations. Comparing the linear functionals `v ↦ Σ_j v_j^Z b_j` on the span shows the
solution is unique; injectivity of the parity map on the finite set `(ℤ/2)^n` gives
surjectivity, hence existence. Then `Q := gkDecoder C` (at most `3|C|` gates, matrix `U_C†`)
satisfies `ψ = c · Q|a⟩`, and QI-25.1 applied to `(a, Q, P)` gives the simulation; for
normalized `ψ`, `|c| = 1` by unitarity, which transfers the Born weight.

**Not covered.** The synthesis of `Q` and `a` from the tableau is proved to exist with the gate
bound above; it is not given as a counted classical algorithm, so the cost of computing `Q` and
`a` is not included in the operation count, and no Turing-machine bit-complexity bound is proved.
Tableaux with fewer than `n` rows (mixed stabilizer codes), the Aaronson–Gottesman
destabilizer tableau, and qudits are not covered.

Catalogue id QI-125 (QI-125.1–QI-125.3). Builds on QI-25.1, QI-121, QI-137.3, QI-137.4.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

/-- The computational basis vector `|a⟩`. -/
def gkBasisVec (a : Fin n → Fin 2) : (Fin n → Fin 2) → ℂ := fun b => if b = a then 1 else 0

/-- A state vector placed in the column `0` of an operator, the state convention of QI-25.1. -/
def gkStateCol (ψ : (Fin n → Fin 2) → ℂ) : GkOp n :=
  Matrix.of fun b c => if c = 0 then ψ b else 0

/-! ### Signs and parities -/

private def gkBitSign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

private def gkBoolBit (s : Bool) : ZMod 2 := if s then 1 else 0

private def gkBitZ (u : Fin 2) : ZMod 2 := (u.val : ZMod 2)

private def gkZBitFin (x : ZMod 2) : Fin 2 := ⟨x.val, ZMod.val_lt x⟩

/-- Z-parity `Σ_j z_j b_j` of a basis label against the Z-bits of a Pauli string. -/
private def gkZPar (q : Fin n → Fin 4) (b : Fin n → Fin 2) : ZMod 2 :=
  ∑ j, gkZb (q j) * gkBitZ (b j)

private lemma gkBitSign_add (x y : ZMod 2) :
    gkBitSign (x + y) = gkBitSign x * gkBitSign y := by
  fin_cases x <;> fin_cases y <;> simp [gkBitSign] <;> rfl

private lemma gkBitSign_sum (S : Finset (Fin n)) (f : Fin n → ZMod 2) :
    gkBitSign (∑ j ∈ S, f j) = ∏ j ∈ S, gkBitSign (f j) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [gkBitSign]
  · intro j S hj ih
    rw [Finset.sum_insert hj, Finset.prod_insert hj, gkBitSign_add, ih]

private lemma gkPhase_signPhase_bit (s : Bool) :
    gkPhase (gkSignPhase s) = gkBitSign (gkBoolBit s) := by
  rw [gkPhase_signPhase]
  cases s <;> simp [gkBitSign, gkBoolBit]

private lemma gkBitZ_injective : ∀ u w : Fin 2, gkBitZ u = gkBitZ w → u = w := by decide

private lemma gkBitZ_gkZBitFin (x : ZMod 2) : gkBitZ (gkZBitFin x) = x :=
  ZMod.natCast_zmod_val x

private lemma zmod2_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

/-! ### Signed Z-type strings act diagonally -/

private lemma gk_zType_mulVec (s : Bool) (q : Fin n → Fin 4) (hZ : ∀ j, q j = 0 ∨ q j = 3)
    (v : (Fin n → Fin 2) → ℂ) (b : Fin n → Fin 2) :
    (gkPauliMat (gkSignPhase s, q) *ᵥ v) b = gkBitSign (gkBoolBit s + gkZPar q b) * v b := by
  have hoff : ∀ d, d ≠ b → gkPauliString q b d = 0 := by
    intro d hd
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ d j := by
      by_contra hcon
      push Not at hcon
      exact hd (funext hcon).symm
    simp only [gkPauliString, gkTensor, Matrix.of_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    generalize b j = u at hj
    generalize d j = w at hj
    rcases hZ j with h | h <;> rw [h] <;> fin_cases u <;> fin_cases w <;> simp_all [gkSigma]
  have hdiag : gkPauliString q b b = gkBitSign (gkZPar q b) := by
    simp only [gkPauliString, gkTensor, Matrix.of_apply, gkZPar, gkBitSign_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize b j = u
    rcases hZ j with h | h <;> rw [h] <;> fin_cases u <;> simp [gkSigma, gkBitSign, gkZb, gkBitZ]
  simp only [Matrix.mulVec, dotProduct, gkPauliMat, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b (fun d _ hd => by rw [hoff d hd]; ring) (by simp)]
  rw [hdiag, gkPhase_signPhase_bit, gkBitSign_add]

private lemma gk_zType_support (s : Bool) (q : Fin n → Fin 4) (hZ : ∀ j, q j = 0 ∨ q j = 3)
    (v : (Fin n → Fin 2) → ℂ) (hStab : gkPauliMat (gkSignPhase s, q) *ᵥ v = v)
    (b : Fin n → Fin 2) (hb : v b ≠ 0) : gkBoolBit s + gkZPar q b = 0 := by
  have h := congrFun hStab b
  rw [gk_zType_mulVec s q hZ] at h
  by_contra hne
  rw [zmod2_ne_zero _ hne] at h
  have hm : gkBitSign 1 = -1 := by simp [gkBitSign]
  rw [hm] at h
  exact hb (by linear_combination (-1 / 2 : ℂ) * h)

private lemma gk_zType_basis_stab (s : Bool) (q : Fin n → Fin 4) (hZ : ∀ j, q j = 0 ∨ q j = 3)
    (a : Fin n → Fin 2) (ha : gkBoolBit s + gkZPar q a = 0) :
    gkPauliMat (gkSignPhase s, q) *ᵥ gkBasisVec a = gkBasisVec a := by
  funext b
  rw [gk_zType_mulVec s q hZ]
  by_cases hb : b = a
  · subst hb
    rw [ha]
    simp [gkBitSign]
  · simp [gkBasisVec, hb]

/-! ### The parity equations have exactly one solution -/

/-- The linear functional `v ↦ Σ_j (Z-bit of v_j) b_j`. -/
private def gkZFun (b : Fin n → Fin 2) : (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, (v j).2 * gkBitZ (b j)
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

private lemma gkZFun_bits (b : Fin n → Fin 2) (q : Fin n → Fin 4) :
    gkZFun b (gkBits q) = gkZPar q b := rfl

private lemma gkZFun_zvec (b : Fin n → Fin 2) (k : Fin n) :
    gkZFun b (gkZVec k) = gkBitZ (b k) := by
  change ∑ j, (gkZVec k j).2 * gkBitZ (b j) = _
  rw [Finset.sum_eq_single k]
  · simp [gkZVec]
  · intro j _ hjk
    simp [gkZVec, hjk]
  · simp

private lemma gk_zType_determined (q : Fin n → Fin n → Fin 4)
    (hSpan : ∀ k, gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (q i)))
    (b b' : Fin n → Fin 2) (h : ∀ i, gkZPar (q i) b = gkZPar (q i) b') : b = b' := by
  have hEq : Set.EqOn (gkZFun b) (gkZFun b') (Set.range fun i => gkBits (q i)) := by
    rintro _ ⟨i, rfl⟩
    exact h i
  funext k
  apply gkBitZ_injective
  rw [← gkZFun_zvec b k, ← gkZFun_zvec b' k]
  exact LinearMap.eqOn_span' hEq (hSpan k)

private lemma gk_zType_solvable (q : Fin n → Fin n → Fin 4)
    (hSpan : ∀ k, gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (q i)))
    (t : Fin n → ZMod 2) : ∃ a : Fin n → Fin 2, ∀ i, gkZPar (q i) a = t i := by
  let Φ : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun x i => gkZPar (q i) (fun j => gkZBitFin (x j))
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have hxy' := gk_zType_determined q hSpan _ _ (fun i => congrFun hxy i)
    funext j
    have hj := congrFun hxy' j
    rw [← gkBitZ_gkZBitFin (x j), ← gkBitZ_gkZBitFin (y j)]
    exact congrArg gkBitZ hj
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) t
  exact ⟨fun j => gkZBitFin (x j), fun i => congrFun hx i⟩

/-! ### Main results -/

/-- **(QI-125.1) Signed Z-type tableau fixes a computational basis state.** If `n` signed
Z-type strings `(-1)^{s i} Z^{q i}` (every label `I` or `Z`) have binary vectors spanning every
single-qubit `Z_k`, there is a bit string `a` such that `|a⟩` is stabilized by all of them, and
every vector stabilized by all of them is `v a • |a⟩`. -/
theorem gk_zType_basis_state (s : Fin n → Bool) (q : Fin n → Fin n → Fin 4)
    (hZType : ∀ i j, q i j = 0 ∨ q i j = 3)
    (hSpan : ∀ k, gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (q i))) :
    ∃ a : Fin n → Fin 2,
      (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ gkBasisVec a = gkBasisVec a) ∧
      ∀ v : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ v = v) →
        v = v a • gkBasisVec a := by
  obtain ⟨a, ha⟩ := gk_zType_solvable q hSpan (fun i => gkBoolBit (s i))
  have ha' : ∀ i, gkBoolBit (s i) + gkZPar (q i) a = 0 := fun i => by
    rw [ha i]; exact zmod2_add_self _
  refine ⟨a, fun i => gk_zType_basis_stab _ _ (hZType i) a (ha' i), fun v hv => ?_⟩
  funext b
  by_cases hb : v b = 0
  · by_cases hba : b = a
    · subst hba; simp [gkBasisVec]
    · simp [gkBasisVec, hba, hb]
  · have hbA : b = a := gk_zType_determined q hSpan b a (fun i => by
      have h1 := gk_zType_support _ _ (hZType i) v (hv i) b hb
      exact add_left_cancel (h1.trans (ha' i).symm))
    subst hbA
    simp [gkBasisVec]

/-- **(QI-125.2) Preparation circuit from a stabilizer tableau.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` H/S/CNOT gates and a bit string `a` such that `Q|a⟩` is
stabilized by every generator, and every vector stabilized by every generator is a multiple of
`Q|a⟩`. -/
theorem gk_tableau_preparation (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∃ (Q : List (GkGate n)) (a : Fin n → Fin 2), Q.length ≤ 15 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ (gkCircuitMat Q *ᵥ gkBasisVec a) =
        gkCircuitMat Q *ᵥ gkBasisVec a) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat Q *ᵥ gkBasisVec a) := by
  let gens : Fin n → ZMod 4 × (Fin n → Fin 4) := fun i => (gkSignPhase (s i), p i)
  obtain ⟨C, hlen, hdiag, hspan⟩ := gk_tableau_reduction_square gens hComm hIndep
  choose s' hs' using fun i => gkCircuitUpdate_sign C (s i) (p i)
  let q : Fin n → Fin n → Fin 4 := fun i => (gkCircuitUpdate C (gens i)).2
  have hupd : ∀ i, gkCircuitUpdate C (gens i) = (gkSignPhase (s' i), q i) :=
    fun i => Prod.ext (hs' i) rfl
  obtain ⟨a, haStab, haUniq⟩ := gk_zType_basis_state s' q hdiag hspan
  have hU : (gkCircuitMat C)ᴴ * gkCircuitMat C = 1 := gkCircuitMat_unitary C
  have hU' : gkCircuitMat C * (gkCircuitMat C)ᴴ = 1 := mul_eq_one_comm.mp hU
  obtain ⟨hQ, hQlen⟩ := gkDecoder_spec C
  refine ⟨gkDecoder C, a, ?_, ?_, ?_⟩
  · calc (gkDecoder C).length ≤ 3 * C.length := hQlen
      _ ≤ 3 * (n * (5 * n)) := Nat.mul_le_mul_left 3 hlen
      _ = 15 * n ^ 2 := by ring
  · intro i
    change gkPauliMat (gens i) *ᵥ _ = _
    have hback : (gkCircuitMat C)ᴴ * (gkCircuitMat C * gkPauliMat (gens i) *
        (gkCircuitMat C)ᴴ) * gkCircuitMat C = gkPauliMat (gens i) := by
      rw [show (gkCircuitMat C)ᴴ * (gkCircuitMat C * gkPauliMat (gens i) *
          (gkCircuitMat C)ᴴ) * gkCircuitMat C = ((gkCircuitMat C)ᴴ * gkCircuitMat C) *
          gkPauliMat (gens i) * ((gkCircuitMat C)ᴴ * gkCircuitMat C) by
            simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
    rw [hQ, ← hback, gkCircuit_conj, hupd, Matrix.mulVec_mulVec,
      Matrix.mul_assoc _ (gkCircuitMat C), hU', Matrix.mul_one, ← Matrix.mulVec_mulVec,
      haStab i]
  · intro ψ hψ
    have hφ : ∀ i, gkPauliMat (gkSignPhase (s' i), q i) *ᵥ (gkCircuitMat C *ᵥ ψ) =
        gkCircuitMat C *ᵥ ψ := fun i => by
      rw [← hupd i]
      exact gkStabilizer_tracking C ψ gens hψ i
    have hrep := haUniq _ hφ
    refine ⟨(gkCircuitMat C *ᵥ ψ) a, ?_⟩
    rw [hQ, ← Matrix.mulVec_smul, ← hrep, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma gk_mulVec_basisVec (M : GkOp n) (a : Fin n → Fin 2) :
    M *ᵥ gkBasisVec a = fun b => M b a := by
  funext b
  simp [Matrix.mulVec, dotProduct, gkBasisVec]

private lemma gkStateCol_smul_basis (c : ℂ) (M : GkOp n) (a : Fin n → Fin 2) :
    gkStateCol (c • (M *ᵥ gkBasisVec a)) = c • (M * Matrix.single a 0 1) := by
  ext b d
  by_cases hd : d = 0
  · subst hd
    simp [gkStateCol, gk_mulVec_basisVec]
  · simp [gkStateCol, hd]

private lemma gkProjected_smul : ∀ (xs : List (GkObs n × Bool)) (bs : List Bool) (c : ℂ)
    (A : GkOp n), gkProjected xs bs (c • A) = c • gkProjected xs bs A
  | [], bs, c, A => by cases bs <;> simp [gkProjected]
  | (_, _) :: _, [], c, A => by simp [gkProjected]
  | (x, _) :: xs, _ :: bs, c, A => by
    simp only [gkProjected]
    rw [Matrix.mul_smul, gkProjected_smul xs bs]

/-- **(QI-125.3) Gottesman–Knill with stabilizer-tableau input.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`, depending on the tableau
only, such that every vector stabilized by the tableau is a multiple of `Q|a⟩`, and for every
Clifford circuit `P` and signed Pauli measurements `xs` (with fair coins) the classical sampler
returns one outcome per measurement within `|xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations; for every normalized stabilized `ψ`, the projected state of the returned outcomes
applied to `Pψ` has squared norm equal to the sampler's path weight. -/
theorem gottesmanKnill_tableauInput (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∃ (Q : List (GkGate n)) (a : Fin n → Fin 2), Q.length ≤ 15 * n ^ 2 ∧
      (∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat Q *ᵥ gkBasisVec a)) ∧
      ∀ (P : List (GkGate n)) (xs : List (GkObs n × Bool)),
        let C := gkDecoder (gkBasisPrep a ++ (Q ++ P))
        let r := gkRun C [] xs
        r.1.length = xs.length ∧
        r.2.2 ≤ xs.length * (9 * (4 * n + 15 * n ^ 2 + P.length) + 2 * xs.length * (n + 1)) ∧
        ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
          (∑ b, star (ψ b) * ψ b) = 1 →
          ∃ W : GkOp n, gkProjected xs r.1 (gkCircuitMat P * gkStateCol ψ) = W * gkZeroCol n ∧
            (∑ i, star (W i 0) * W i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  obtain ⟨Q, a, hlen, -, huniq⟩ := gk_tableau_preparation s p hComm hIndep
  refine ⟨Q, a, hlen, huniq, fun P xs => ?_⟩
  dsimp only
  obtain ⟨hl, hcost, V, hV, hw⟩ := gottesmanKnill_cliffordPrepared a Q P xs
  refine ⟨hl, hcost.trans ?_, fun ψ hψ hnorm => ?_⟩
  · gcongr
  obtain ⟨c, hc⟩ := huniq ψ hψ
  have hcc : star c * c = 1 := by
    have hUQ : ((gkCircuitMat Q)ᴴ * gkCircuitMat Q) a a = 1 := by
      rw [gkCircuitMat_unitary Q, Matrix.one_apply_eq]
    rw [← hnorm, hc, ← mul_one (star c * c), ← hUQ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, gk_mulVec_basisVec, Matrix.conjTranspose_apply,
      star_mul']
    ring
  refine ⟨c • V, ?_, ?_⟩
  · rw [hc, gkStateCol_smul_basis, Matrix.mul_smul, gkProjected_smul, hV,
      Matrix.smul_mul]
  · rw [← hw, ← one_mul (∑ i, star (V i 0) * V i 0), ← hcc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
    ring

end Coelestis.QuantumInformation
