import Mathlib

/-!
# QI-25 · Gottesman–Knill theorem (Heisenberg picture)

**Theory.** Gottesman–Knill: a Clifford circuit acting on a stabilizer input, followed by Pauli
measurements, can be simulated classically, because conjugation by each Clifford generator maps
Pauli strings to Pauli strings by a classical rule, so it suffices to track the stabilizer
generators (Heisenberg picture).

**Setting.** `n` qubits, basis `Fin n → Fin 2`, matrices over `ℂ`. A Pauli string is
`p : Fin n → Fin 4` (`0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`), realised as the tensor product
`P_p = ⊗ᵢ σ_{p i}` (`gkPauliString`). A Pauli group element is `(k, p) : ZMod 4 × (Fin n → Fin 4)`,
realised as `i^k · P_p` (`gkPauliMat`), so the phase ranges over `{±1, ±i}`. The Clifford
generators (`GkGate`) are the Hadamard `H = (1/√2)[[1,1],[1,-1]]` and phase gate `S = diag(1, i)`
on a qubit `j`, and CNOT with control `j` and target `t ≠ j` (the permutation `a_t ← a_t + a_j`).
A circuit is a list of gates applied head first; its matrix is `U_{g_m} ⋯ U_{g_1}`.

**Classical rules (tableau rules).** Writing each label by its X- and Z-bits
(`I = 00, X = 10, Y = 11, Z = 01`): `H` swaps the bits, `S` sets `z ← z ⊕ x`, both with sign `-1`
exactly on `Y`; CNOT sets `z_c ← z_c ⊕ z_t`, `x_t ← x_t ⊕ x_c` with sign `-1` exactly when
`x_c z_t (x_t ⊕ z_c ⊕ 1) = 1`. A sign contributes `2` to the phase exponent. These are the
computable functions `gkGateUpdate` and `gkCircuitUpdate` (a fold of the gate rules).

**Results.**
* `gkHad_conj`, `gkPhaseGate_conj`, `gkCnot_twoSite`: the single-site and two-site tables
  (`HXH† = Z`, `HYH† = -Y`, `SXS† = Y`, `SYS† = -X`, CNOT: `X⊗I ↦ X⊗X`, `I⊗Z ↦ Z⊗Z`, …).
* `gkGate_conj`: `U_g · (i^k P_p) · U_g† = i^{k'} P_{p'}` with `(k', p') = gkGateUpdate g (k, p)`,
  an exact matrix identity for every gate and every phased Pauli string.
* `gkGateUpdate_apply_of_not_mem`: the update changes the string only on the qubits the gate acts
  on (one or two sites).
* `gkCircuit_conj`: the same for any finite Clifford circuit, with the folded update.
* `gkCircuitMat_unitary`, `gkCircuitUpdate_sign`: circuits are unitary; signed (Hermitian)
  strings stay signed.
* `gkStabilizer_tracking`: if `ψ` is stabilised by generators `g_1, …, g_m`, then `Uψ` is
  stabilised by the classically updated generators.
* `gkSignedPauli_involution_hermitian`, `gkMeasure_deterministic`, `gottesmanKnill`: for a
  signed string, `(1 ± P)/2` are the eigenprojectors; a measured Pauli in the tracked stabiliser
  gives outcome `+1` with certainty (`(1 - P)/2` annihilates the state).

**Not covered.** The complexity claim itself is not formalised: no cost model or polynomial-time
theorem. The docstring-level argument is that each gate update reads and writes at most two
sites of each of the `m` generators (`gkGateUpdate_apply_of_not_mem`), so a circuit of `N` gates
costs `O(N m)` site updates. Also not covered: random measurement outcomes of Paulis that
anticommute with the stabiliser and the post-measurement update, the Aaronson–Gottesman tableau
(destabilisers, `O(n²)` measurement), that the generators determine the state, and qudits.

**Proof sketch.** Single-qubit gates and Pauli strings are tensor products, which multiply and
take adjoints sitewise, so the conjugation reduces to the 2×2 tables (checked by computation).
For CNOT, a permutation matrix, `(C P C†)(a, b) = P(f a, f b)`; the product over sites splits
into sites `j`, `t` and the rest, and the two-site table is checked on all labels and bits.
Circuits follow by induction; stabilizer tracking is `(U P U†)(Uψ) = U P ψ` by unitarity.

Catalogue: QI-25.
-/

open Finset Matrix

namespace Coelestis.QuantumInformation

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def gkSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Tensor product `M 0 ⊗ ⋯ ⊗ M (n-1)` of single-qubit matrices, on the basis `Fin n → Fin 2`. -/
def gkTensor {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

/-- The Pauli string `P_p = σ_{p 0} ⊗ ⋯ ⊗ σ_{p (n-1)}`. -/
def gkPauliString {n : ℕ} (p : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  gkTensor fun i => gkSigma (p i)

/-- The phase `i^k`, `k : ZMod 4`, so `gkPhase k ∈ {1, i, -1, -i}`. -/
def gkPhase (k : ZMod 4) : ℂ := Complex.I ^ k.val

/-- An element `(k, p)` of the `n`-qubit Pauli group, realised as the matrix `i^k · P_p`. -/
def gkPauliMat {n : ℕ} (x : ZMod 4 × (Fin n → Fin 4)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  gkPhase x.1 • gkPauliString x.2

/-! ### Classical (tableau) data -/

/-- X-bit of a single-qubit Pauli label (`X`, `Y` have it). -/
def gkXBit : Fin 4 → Bool := ![false, true, true, false]

/-- Z-bit of a single-qubit Pauli label (`Y`, `Z` have it). -/
def gkZBit : Fin 4 → Bool := ![false, false, true, true]

/-- The label with given X- and Z-bits: `(0,0) ↦ I`, `(1,0) ↦ X`, `(1,1) ↦ Y`, `(0,1) ↦ Z`. -/
def gkOfBits : Bool → Bool → Fin 4
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

/-- A sign bit as a phase exponent: `true ↦ 2` (the phase `-1`), `false ↦ 0`. -/
def gkSignPhase (s : Bool) : ZMod 4 := if s then 2 else 0

/-- Hadamard rule: swap the X- and Z-bits; sign `-1` exactly for `Y`. -/
def gkHRule (a : Fin 4) : Bool × Fin 4 :=
  (gkXBit a && gkZBit a, gkOfBits (gkZBit a) (gkXBit a))

/-- Phase-gate rule: `z ← z ⊕ x`; sign `-1` exactly for `Y`. -/
def gkSRule (a : Fin 4) : Bool × Fin 4 :=
  (gkXBit a && gkZBit a, gkOfBits (gkXBit a) (xor (gkZBit a) (gkXBit a)))

/-- CNOT rule for control label `a` and target label `b`: `z_c ← z_c ⊕ z_t`, `x_t ← x_t ⊕ x_c`,
sign `-1` exactly when `x_c z_t (x_t ⊕ z_c ⊕ 1) = 1`. -/
def gkCnotRule (a b : Fin 4) : Bool × Fin 4 × Fin 4 :=
  (gkXBit a && gkZBit b && (gkXBit b == gkZBit a),
    gkOfBits (gkXBit a) (xor (gkZBit a) (gkZBit b)),
    gkOfBits (xor (gkXBit b) (gkXBit a)) (gkZBit b))

/-- The Clifford generators: Hadamard and phase gate on qubit `j`, CNOT with control `j` and
target `t ≠ j`. -/
inductive GkGate (n : ℕ) where
  | h (j : Fin n)
  | s (j : Fin n)
  | cnot (j t : Fin n) (hjt : j ≠ t)

/-- The qubits a gate acts on. -/
def gkGateQubits {n : ℕ} : GkGate n → Finset (Fin n)
  | .h j => {j}
  | .s j => {j}
  | .cnot j t _ => {j, t}

/-- Classical update of a phased Pauli string under conjugation by one gate. -/
def gkGateUpdate {n : ℕ} : GkGate n → ZMod 4 × (Fin n → Fin 4) → ZMod 4 × (Fin n → Fin 4)
  | .h j, x => (x.1 + gkSignPhase (gkHRule (x.2 j)).1, Function.update x.2 j (gkHRule (x.2 j)).2)
  | .s j, x => (x.1 + gkSignPhase (gkSRule (x.2 j)).1, Function.update x.2 j (gkSRule (x.2 j)).2)
  | .cnot j t _, x =>
    (x.1 + gkSignPhase (gkCnotRule (x.2 j) (x.2 t)).1,
      Function.update (Function.update x.2 j (gkCnotRule (x.2 j) (x.2 t)).2.1) t
        (gkCnotRule (x.2 j) (x.2 t)).2.2)

/-- Classical update under a circuit: fold the gate rules in time order (head gate first). -/
def gkCircuitUpdate {n : ℕ} : List (GkGate n) → ZMod 4 × (Fin n → Fin 4) →
    ZMod 4 × (Fin n → Fin 4)
  | [], x => x
  | g :: gs, x => gkCircuitUpdate gs (gkGateUpdate g x)

/-! ### Gate matrices -/

/-- Hadamard `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def gkHad : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]

/-- Phase gate `S = diag(1, i)`. -/
def gkPhaseGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- A single-qubit gate `G` on qubit `j`: `1 ⊗ ⋯ ⊗ G ⊗ ⋯ ⊗ 1`. -/
def gkSingle {n : ℕ} (j : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  gkTensor (Function.update (fun _ => 1) j G)

/-- The CNOT action on basis labels: `a_t ← a_t + a_j`. -/
def gkCnotFlip {n : ℕ} (j t : Fin n) (a : Fin n → Fin 2) : Fin n → Fin 2 :=
  Function.update a t (a t + a j)

/-- CNOT with control `j` and target `t`: `CNOT |a⟩ = |gkCnotFlip j t a⟩`. -/
def gkCnot {n : ℕ} (j t : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => if b = gkCnotFlip j t a then 1 else 0

/-- Matrix of a Clifford generator. -/
noncomputable def gkGateMat {n : ℕ} : GkGate n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | .h j => gkSingle j gkHad
  | .s j => gkSingle j gkPhaseGate
  | .cnot j t _ => gkCnot j t

/-- Matrix of a circuit, head gate applied first: `U_{[g₁,…,g_m]} = U_{g_m} ⋯ U_{g₁}`. -/
noncomputable def gkCircuitMat {n : ℕ} : List (GkGate n) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | [] => 1
  | g :: gs => gkCircuitMat gs * gkGateMat g

theorem gkPhase_add (k l : ZMod 4) : gkPhase (k + l) = gkPhase k * gkPhase l := by
  sorry

theorem gkTensor_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    gkTensor M * gkTensor N = gkTensor fun i => M i * N i := by
  sorry

theorem gkTensor_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (gkTensor M)ᴴ = gkTensor fun i => (M i)ᴴ := by
  sorry

theorem gkTensor_one {n : ℕ} : gkTensor (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  sorry

theorem gkPhase_signPhase (s : Bool) : gkPhase (gkSignPhase s) = if s then -1 else 1 := by
  sorry

theorem gkCnotFlip_flip {n : ℕ} (j t : Fin n) (hjt : j ≠ t) (a : Fin n → Fin 2) :
    gkCnotFlip j t (gkCnotFlip j t a) = a := by
  sorry

/-- Formalization result · QI-116.2. -/
theorem gkTensor_update_smul {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) (c : ℂ) :
    gkTensor (Function.update M j (c • M j)) = c • gkTensor M := by
  sorry

/-- Hadamard table: `X ↔ Z`, `Y ↦ -Y`. -/
theorem gkHad_conj (a : Fin 4) :
    gkHad * gkSigma a * gkHadᴴ = gkPhase (gkSignPhase (gkHRule a).1) • gkSigma (gkHRule a).2 := by
  sorry

/-- Phase-gate table: `X ↦ Y`, `Y ↦ -X`, `Z ↦ Z`. -/
theorem gkPhaseGate_conj (a : Fin 4) :
    gkPhaseGate * gkSigma a * gkPhaseGateᴴ =
      gkPhase (gkSignPhase (gkSRule a).1) • gkSigma (gkSRule a).2 := by
  sorry

/-- Formalization result · QI-116.3. -/
theorem gkSingle_conj {n : ℕ} (j : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (rule : Fin 4 → Bool × Fin 4)
    (hG : ∀ a, G * gkSigma a * Gᴴ = gkPhase (gkSignPhase (rule a).1) • gkSigma (rule a).2)
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkSingle j G * gkPauliMat x * (gkSingle j G)ᴴ =
      gkPauliMat (x.1 + gkSignPhase (rule (x.2 j)).1, Function.update x.2 j (rule (x.2 j)).2) := by
  sorry

/-- Formalization result · QI-116.4. -/
theorem gkCnot_conj_apply {n : ℕ} (j t : Fin n) (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (a b : Fin n → Fin 2) :
    (gkCnot j t * P * (gkCnot j t)ᴴ) a b = P (gkCnotFlip j t a) (gkCnotFlip j t b) := by
  sorry

/-- The two-site CNOT table, checked on all labels and basis bits. -/
theorem gkCnot_twoSite (pa pb : Fin 4) (u v x y : Fin 2) :
    gkSigma pa u x * gkSigma pb (v + u) (y + x) =
      gkPhase (gkSignPhase (gkCnotRule pa pb).1) *
        (gkSigma (gkCnotRule pa pb).2.1 u x * gkSigma (gkCnotRule pa pb).2.2 v y) := by
  sorry

/-- Scientific result · QI-116.5. -/
theorem gkCnot_conj {n : ℕ} (j t : Fin n) (hjt : j ≠ t) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCnot j t * gkPauliMat x * (gkCnot j t)ᴴ =
      gkPauliMat (gkGateUpdate (.cnot j t hjt) x) := by
  sorry

/-- Clifford closure for one generator: conjugation maps a phased Pauli string to the phased
Pauli string given by the classical update. -/
theorem gkGate_conj {n : ℕ} (g : GkGate n) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkGateMat g * gkPauliMat x * (gkGateMat g)ᴴ = gkPauliMat (gkGateUpdate g x) := by
  sorry

/-- Clifford closure for a circuit: conjugation is given by the folded classical update. -/
theorem gkCircuit_conj {n : ℕ} (C : List (GkGate n)) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitMat C * gkPauliMat x * (gkCircuitMat C)ᴴ = gkPauliMat (gkCircuitUpdate C x) := by
  sorry

/-- Formalization result · QI-116.6. -/
theorem gkSingle_unitary {n : ℕ} (j : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : Gᴴ * G = 1) :
    (gkSingle j G)ᴴ * gkSingle j G = 1 := by
  sorry

/-- Proof auxiliary · QI-116.7. -/
theorem gkHad_unitary : gkHadᴴ * gkHad = 1 := by
  sorry

/-- Proof auxiliary · QI-116.8. -/
theorem gkPhaseGate_unitary : gkPhaseGateᴴ * gkPhaseGate = 1 := by
  sorry

/-- Formalization result · QI-116.9. -/
theorem gkCnot_unitary {n : ℕ} (j t : Fin n) (hjt : j ≠ t) : (gkCnot j t)ᴴ * gkCnot j t = 1 := by
  sorry

/-- Formalization result · QI-116.10. -/
theorem gkGateMat_unitary {n : ℕ} (g : GkGate n) : (gkGateMat g)ᴴ * gkGateMat g = 1 := by
  sorry

/-- Clifford circuits are unitary. -/
theorem gkCircuitMat_unitary {n : ℕ} (C : List (GkGate n)) :
    (gkCircuitMat C)ᴴ * gkCircuitMat C = 1 := by
  sorry

/-- The gate update touches only the qubits the gate acts on. -/
theorem gkGateUpdate_apply_of_not_mem {n : ℕ} (g : GkGate n) (x : ZMod 4 × (Fin n → Fin 4))
    (i : Fin n) (hi : i ∉ gkGateQubits g) : (gkGateUpdate g x).2 i = x.2 i := by
  sorry

/-- Proof auxiliary · QI-116.11. -/
theorem gkSignPhase_add (s s' : Bool) : gkSignPhase s + gkSignPhase s' = gkSignPhase (xor s s') := by
  sorry

/-- Signs stay signs: the update of a Hermitian (phase `±1`) Pauli string is Hermitian. -/
theorem gkCircuitUpdate_sign {n : ℕ} (C : List (GkGate n)) (s : Bool) (p : Fin n → Fin 4) :
    ∃ s' : Bool, (gkCircuitUpdate C (gkSignPhase s, p)).1 = gkSignPhase s' := by
  sorry

/-- Stabilizer tracking: the classically updated generators stabilise the output state. -/
theorem gkStabilizer_tracking {n m : ℕ} (C : List (GkGate n)) (ψ : (Fin n → Fin 2) → ℂ)
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4)) (hStab : ∀ i, gkPauliMat (gens i) *ᵥ ψ = ψ) :
    ∀ i, gkPauliMat (gkCircuitUpdate C (gens i)) *ᵥ (gkCircuitMat C *ᵥ ψ) = gkCircuitMat C *ᵥ ψ := by
  sorry

/-- Formalization result · QI-116.12. -/
theorem gkSigma_mul_self (a : Fin 4) : gkSigma a * gkSigma a = 1 := by
  sorry

/-- Formalization result · QI-116.13. -/
theorem gkSigma_conjTranspose (a : Fin 4) : (gkSigma a)ᴴ = gkSigma a := by
  sorry

/-- A Pauli string with sign `±1` is a Hermitian involution, so `(1 ± P)/2` are the orthogonal
projectors onto its `±1` eigenspaces. -/
theorem gkSignedPauli_involution_hermitian {n : ℕ} (s : Bool) (p : Fin n → Fin 4) :
    gkPauliMat (gkSignPhase s, p) * gkPauliMat (gkSignPhase s, p) = 1 ∧
      (gkPauliMat (gkSignPhase s, p))ᴴ = gkPauliMat (gkSignPhase s, p) := by
  sorry

/-- Deterministic Pauli measurement: if `ψ` is stabilised by the phased Pauli string `x`, the
projector `(1 - P_x)/2` (onto the `-1` eigenspace for a signed string) annihilates `ψ`, and
`(1 + P_x)/2` fixes it, so the outcome `+1` has probability one. -/
theorem gkMeasure_deterministic {n : ℕ} (x : ZMod 4 × (Fin n → Fin 4)) (ψ : (Fin n → Fin 2) → ℂ)
    (hStab : gkPauliMat x *ᵥ ψ = ψ) :
    ((1 / 2 : ℂ) • (1 - gkPauliMat x)) *ᵥ ψ = 0 ∧
      ((1 / 2 : ℂ) • (1 + gkPauliMat x)) *ᵥ ψ = ψ := by
  sorry

/-- Gottesman–Knill, Heisenberg picture: after a Clifford circuit on a stabilizer input, the
classically updated generators stabilise the output, and measuring any of them gives `+1`
with certainty. -/
theorem gottesmanKnill {n m : ℕ} (C : List (GkGate n)) (ψ : (Fin n → Fin 2) → ℂ)
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4)) (hStab : ∀ i, gkPauliMat (gens i) *ᵥ ψ = ψ)
    (i : Fin m) :
    gkPauliMat (gkCircuitUpdate C (gens i)) *ᵥ (gkCircuitMat C *ᵥ ψ) = gkCircuitMat C *ᵥ ψ ∧
      ((1 / 2 : ℂ) • (1 - gkPauliMat (gkCircuitUpdate C (gens i)))) *ᵥ
        (gkCircuitMat C *ᵥ ψ) = 0 := by
  sorry

/-- The all-zeros state `|0…0⟩`. -/
def gkZeroState (n : ℕ) : (Fin n → Fin 2) → ℂ := fun a => if a = 0 then 1 else 0

lemma gkZeroState_ne_zero (n : ℕ) : gkZeroState n ≠ 0 := by
  sorry

/-- `|0…0⟩` is stabilised by `Z_i` for every qubit `i`. -/
lemma gkZeroState_stab {n : ℕ} (i : Fin n) :
    gkPauliMat ((0 : ZMod 4), Function.update (fun _ => (0 : Fin 4)) i 3) *ᵥ gkZeroState n =
      gkZeroState n := by
  sorry

end Coelestis.QuantumInformation
