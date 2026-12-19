import QM.ManyBody.Fock
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# NP-23 · Seniority and pairing in a single-j shell: quasispin su(2)

Identical nucleons in one `j` shell, with monopole pairing `H = -G S₊ S₋`. The pair operators
generate a quasispin `su(2)`; seniority `v` (the number of unpaired nucleons) labels its
multiplets, of quasispin `s = (Ω - v)/2`, and the pairing energies are
`-(G/4)(n - v)(2Ω - n - v + 2)` (Racah 1943; Kerman 1961).

## Setting and conventions

* The `2Ω` single-particle states `m = -j, …, j` of the shell (`Ω = j + 1/2`) are grouped into `Ω`
  time-reversed pairs `(m, -m)` with `m > 0`, indexed by a finite type `P` with `card P = Ω`. The
  mode `(p, true)` is `m_p > 0` and the mode `(p, false)` is `-m_p`.
* The fermion operators are linear endomorphisms of a vector space `V` over a field `K` of
  characteristic zero: annihilators `a i` and creators `c i`, assumed to satisfy the canonical
  anticommutation relations (`IsCAR`): `{a_i, a_j} = 0`, `{c_i, c_j} = 0`, `{a_i, c_j} = δ_ij`.
  Any representation of the CAR is allowed; `fock_isCAR` shows that the Jordan–Wigner operators of
  the fermionic Fock space (lean_dft, `QM.ManyBody.cre`, `QM.ManyBody.ann`) on any `M ≥ 2Ω` modes
  are one, with `a_i` the conjugate transpose of `c_i`.
* Pair operators `S₊ = Σ_p σ_p c_{m_p} c_{-m_p}`, `S₋ = Σ_p σ_p a_{-m_p} a_{m_p}` with a phase
  `σ_p` satisfying `σ_p² = 1` (hypothesis `hSign`). The state convention `σ_p = (-1)^(j - m_p)` is
  `jShellPhase`; with `m_p = p + 1/2` for `p : Fin Ω`, `j - m_p = Ω - 1 - p`. For real `σ` and
  `a = c†`, `S₋ = S₊†` (`fock_quasiSpinMinus_eq_conjTranspose`).
* `N = Σ_i c_i a_i`, `S₀ = (N - Ω)/2`, the Casimir `S² = S₀² + (S₊S₋ + S₋S₊)/2`, the pairing
  Hamiltonian `H = -G S₊ S₋`.
* A seniority-`v` state is a vector `ψ` with `S₋ ψ = 0` and `N ψ = v ψ` (no pair can be removed;
  Kerman's characterization). Its quasispin descendants are `S₊^k ψ`, with `n = v + 2k` nucleons.

## Results

* NP-23.1 `quasiSpin_su2`: `[S₊, S₋] = 2 S₀`, `[S₀, S₊] = S₊`, `[S₀, S₋] = -S₋`, from the CAR.
* NP-23.2 `quasiSpinPlus_mul_minus`: `S₊ S₋ = S² - S₀² + S₀`.
* NP-23.3 `seniority_number`: `N (S₊^k ψ) = (v + 2k) S₊^k ψ` and
  `S₀ (S₊^k ψ) = ((n - Ω)/2) S₊^k ψ`.
* NP-23.4 `seniority_lowering`: `S₋ (S₊^(k+1) ψ) = (k + 1)(Ω - v - k) S₊^k ψ`.
* NP-23.5 `seniority_pairing_energy`: `H (S₊^k ψ) = -(G/4)(n - v)(2Ω - n - v + 2) S₊^k ψ` with
  `n = v + 2k`.
* NP-23.6 `seniority_casimir`: `S² (S₊^k ψ) = s(s + 1) S₊^k ψ` with `s = (Ω - v)/2`.
* NP-23.7 `seniority_descendant_ne_zero`: for `ψ ≠ 0` and `v + k ≤ Ω`, `S₊^k ψ ≠ 0`, so these are
  genuine eigenvectors.
* NP-23.8 `pairing_pair_energy`: a vacuum (`a_i ψ = 0` for all `i`) has seniority 0 and the
  pair state `S₊ ψ` has energy `-G Ω`.
* NP-23.9 `fock_isCAR`: the Jordan–Wigner operators of the Fock space satisfy the CAR
  (non-vacuity of the hypotheses).
* NP-23.10 `fock_vacuum_annihilated`: the Fock vacuum is nonzero and annihilated by every `a_i`.
* NP-23.11 `fock_quasiSpinMinus_eq_conjTranspose`: on the Fock space, for a real phase, `S₋` is
  the conjugate transpose (adjoint) of `S₊`.

Proof sketch: `[n_i, c_j] = δ_ij c_j` and `[n_i, a_j] = -δ_ij a_j` give `[N, S₊] = 2S₊`; the
commutator `[a_i a_j, c_k c_l]` reduced by the CAR gives `[A_p, A_q†] = δ_pq (1 - n_{m_p} - n_{-m_p})`,
summing to `[S₋, S₊] = Ω - N`. Induction on `k` then gives the lowering formula, and with it the
energies, the Casimir eigenvalue and nonvanishing (`S₋` applied to `S₊^(k+1) ψ = 0` would give
`S₊^k ψ = 0`).

## Not covered

Completeness: that every state of the shell decomposes into such multiplets, and that
`S₊^(Ω - v + 1) ψ = 0` (the top of the multiplet) — these need the Fock-space structure beyond the
CAR. Also the counting of seniority-`v` states, multi-`j` shells, BCS (CD-06), proton–neutron
pairing and quadrupole or other residual interactions.

Catalogue propositions NP-23.1 to NP-23.11.
-/

namespace Coelestis.NuclearPhysics

open Finset

section Abstract

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Canonical anticommutation relations for annihilators `a i` and creators `c i`:
`{a_i, a_j} = 0`, `{c_i, c_j} = 0`, `{a_i, c_j} = δ_ij`. -/
structure IsCAR {ι : Type*} [DecidableEq ι] (a c : ι → Module.End K V) : Prop where
  ann_ann : ∀ i j, a i * a j + a j * a i = 0
  cre_cre : ∀ i j, c i * c j + c j * c i = 0
  ann_cre : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The phase `(-1)^(j - m)` for the pair with `m = p + 1/2` in a shell with `Ω = j + 1/2`. -/
def jShellPhase (Ω : ℕ) (p : Fin Ω) : K := (-1) ^ (Ω - 1 - (p : ℕ))

lemma jShellPhase_mul_self (Ω : ℕ) (p : Fin Ω) :
    jShellPhase (K := K) Ω p * jShellPhase Ω p = 1 := by
  rw [jShellPhase, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Pair creation `A_p† = c_{m_p} c_{-m_p}`. -/
def pairCre (c : P × Bool → Module.End K V) (p : P) : Module.End K V := c (p, true) * c (p, false)

/-- Pair annihilation `A_p = a_{-m_p} a_{m_p}`. -/
def pairAnn (a : P × Bool → Module.End K V) (p : P) : Module.End K V := a (p, false) * a (p, true)

/-- `S₊ = Σ_p σ_p A_p†`. -/
def quasiSpinPlus (σ : P → K) (c : P × Bool → Module.End K V) : Module.End K V :=
  ∑ p, σ p • pairCre c p

/-- `S₋ = Σ_p σ_p A_p`. -/
def quasiSpinMinus (σ : P → K) (a : P × Bool → Module.End K V) : Module.End K V :=
  ∑ p, σ p • pairAnn a p

/-- The number operator `N = Σ_i c_i a_i`. -/
def nucleonNumber (a c : P × Bool → Module.End K V) : Module.End K V := ∑ i, c i * a i

/-- `S₀ = (N - Ω)/2` with `Ω = card P`. -/
def quasiSpinZ (a c : P × Bool → Module.End K V) : Module.End K V :=
  (1 / 2 : K) • (nucleonNumber a c - (Fintype.card P : K) • 1)

/-- The quasispin Casimir `S² = S₀² + (S₊S₋ + S₋S₊)/2`. -/
def quasiSpinCasimir (σ : P → K) (a c : P × Bool → Module.End K V) : Module.End K V :=
  quasiSpinZ a c * quasiSpinZ a c +
    (1 / 2 : K) • (quasiSpinPlus σ c * quasiSpinMinus σ a + quasiSpinMinus σ a * quasiSpinPlus σ c)

/-- The monopole pairing Hamiltonian `H = -G S₊ S₋`. -/
def pairingHamiltonian (G : K) (σ : P → K) (a c : P × Bool → Module.End K V) : Module.End K V :=
  -G • (quasiSpinPlus σ c * quasiSpinMinus σ a)

variable {ι : Type*} [DecidableEq ι] {a c : ι → Module.End K V}

lemma IsCAR.number_cre (h : IsCAR a c) (i j : ι) :
    c i * a i * c j = c j * (c i * a i) + if i = j then c j else 0 := by
  calc c i * a i * c j
      = c i * (a i * c j + c j * a i) - (c i * c j + c j * c i) * a i + c j * (c i * a i) := by
        noncomm_ring
    _ = _ := by
        rw [h.ann_cre, h.cre_cre]
        split_ifs with hij
        · subst hij; simp [add_comm]
        · simp

lemma IsCAR.number_ann (h : IsCAR a c) (i j : ι) :
    c i * a i * a j = a j * (c i * a i) - if i = j then a j else 0 := by
  calc c i * a i * a j
      = c i * (a i * a j + a j * a i) - (a j * c i + c i * a j) * a i + a j * (c i * a i) := by
        noncomm_ring
    _ = _ := by
        rw [h.ann_ann, h.ann_cre]
        by_cases hij : i = j
        · subst hij; simp only [ite_true, mul_zero, one_mul]; abel
        · simp [hij, Ne.symm hij]

lemma IsCAR.quad_comm (h : IsCAR a c) (i j k l : ι) :
    a i * a j * (c k * c l) = c k * c l * (a i * a j) +
      ((if j = k then a i * c l else 0) - (if j = l then a i * c k else 0) +
        (if i = k then c l * a j else 0) - (if i = l then c k * a j else 0)) := by
  calc a i * a j * (c k * c l)
      = c k * c l * (a i * a j) +
        (a i * ((a j * c k + c k * a j) * c l - c k * (a j * c l + c l * a j)) +
          ((a i * c k + c k * a i) * c l - c k * (a i * c l + c l * a i)) * a j) := by
        noncomm_ring
    _ = _ := by
        rw [h.ann_cre j k, h.ann_cre j l, h.ann_cre i k, h.ann_cre i l]
        split_ifs <;> noncomm_ring

end Abstract

section Shell

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {a c : P × Bool → Module.End K V} {σ : P → K}

omit [CharZero K] in
lemma number_mul_cre (h : IsCAR a c) (j : P × Bool) :
    nucleonNumber a c * c j = c j * nucleonNumber a c + c j := by
  simp only [nucleonNumber, Finset.sum_mul, Finset.mul_sum, h.number_cre, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [CharZero K] in
lemma number_mul_ann (h : IsCAR a c) (j : P × Bool) :
    nucleonNumber a c * a j = a j * nucleonNumber a c - a j := by
  simp only [nucleonNumber, Finset.sum_mul, Finset.mul_sum, h.number_ann, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [CharZero K] in
lemma number_mul_pairCre (h : IsCAR a c) (p : P) :
    nucleonNumber a c * pairCre c p = pairCre c p * nucleonNumber a c + (2 : K) • pairCre c p := by
  simp only [pairCre]
  rw [← mul_assoc, number_mul_cre h, add_mul, mul_assoc, number_mul_cre h]
  rw [two_smul]; noncomm_ring

omit [CharZero K] in
lemma number_mul_quasiSpinPlus (h : IsCAR a c) :
    nucleonNumber a c * quasiSpinPlus σ c =
      quasiSpinPlus σ c * nucleonNumber a c + (2 : K) • quasiSpinPlus σ c := by
  simp only [quasiSpinPlus, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    number_mul_pairCre h, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_comm]

omit [CharZero K] in
lemma number_mul_pairAnn (h : IsCAR a c) (p : P) :
    nucleonNumber a c * pairAnn a p = pairAnn a p * nucleonNumber a c - (2 : K) • pairAnn a p := by
  simp only [pairAnn]
  rw [← mul_assoc, number_mul_ann h, sub_mul, mul_assoc, number_mul_ann h]
  rw [two_smul]; noncomm_ring

omit [CharZero K] in
lemma number_mul_quasiSpinMinus (h : IsCAR a c) :
    nucleonNumber a c * quasiSpinMinus σ a =
      quasiSpinMinus σ a * nucleonNumber a c - (2 : K) • quasiSpinMinus σ a := by
  simp only [quasiSpinMinus, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    number_mul_pairAnn h, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_comm]

omit [CharZero K] [Fintype P] in
lemma pairAnn_mul_pairCre (h : IsCAR a c) (p q : P) :
    pairAnn a p * pairCre c q = pairCre c q * pairAnn a p +
      if p = q then 1 - c (p, true) * a (p, true) - c (p, false) * a (p, false) else 0 := by
  simp only [pairAnn, pairCre]
  rw [h.quad_comm]
  congr 1
  by_cases hpq : p = q
  · subst hpq
    have e := h.ann_cre (p, false) (p, false)
    simp only [ite_true] at e
    simp only [Prod.mk.injEq, and_false, ite_true, ite_false, Bool.true_eq_false,
      Bool.false_eq_true]
    rw [eq_sub_of_add_eq e]; abel
  · simp [hpq]

omit [CharZero K] in
lemma quasiSpinMinus_mul_plus (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1) :
    quasiSpinMinus σ a * quasiSpinPlus σ c = quasiSpinPlus σ c * quasiSpinMinus σ a +
      ((Fintype.card P : K) • 1 - nucleonNumber a c) := by
  have hN : nucleonNumber a c = ∑ p, (c (p, true) * a (p, true) + c (p, false) * a (p, false)) := by
    simp only [nucleonNumber, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [quasiSpinMinus, quasiSpinPlus, Finset.sum_mul_sum, smul_mul_smul_comm,
    pairAnn_mul_pairCre h, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => (σ p * σ q) • (pairCre c q * pairAnn a p))]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
  · simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hSign, one_smul,
      hN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [Finset.sum_add_distrib, ← Nat.cast_smul_eq_nsmul K]; abel

/-- NP-23.1. The pair operators and `S₀ = (N - Ω)/2` close into a quasispin `su(2)`:
`[S₊, S₋] = 2 S₀`, `[S₀, S₊] = S₊`, `[S₀, S₋] = -S₋`, from the canonical anticommutation
relations and `σ_p² = 1`. -/
theorem quasiSpin_su2 (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1) :
    quasiSpinPlus σ c * quasiSpinMinus σ a - quasiSpinMinus σ a * quasiSpinPlus σ c =
        (2 : K) • quasiSpinZ a c ∧
      quasiSpinZ a c * quasiSpinPlus σ c - quasiSpinPlus σ c * quasiSpinZ a c =
        quasiSpinPlus σ c ∧
      quasiSpinZ a c * quasiSpinMinus σ a - quasiSpinMinus σ a * quasiSpinZ a c =
        -quasiSpinMinus σ a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quasiSpinMinus_mul_plus h hSign, quasiSpinZ]; module
  · simp only [quasiSpinZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
      number_mul_quasiSpinPlus h]
    module
  · simp only [quasiSpinZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
      number_mul_quasiSpinMinus h]
    module

/-- NP-23.2. Casimir identity `S₊ S₋ = S² - S₀² + S₀`. -/
theorem quasiSpinPlus_mul_minus (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1) :
    quasiSpinPlus σ c * quasiSpinMinus σ a =
      quasiSpinCasimir σ a c - quasiSpinZ a c * quasiSpinZ a c + quasiSpinZ a c := by
  have hc := (quasiSpin_su2 h hSign).1
  have hm : quasiSpinMinus σ a * quasiSpinPlus σ c =
      quasiSpinPlus σ c * quasiSpinMinus σ a - (2 : K) • quasiSpinZ a c := by
    rw [← hc]; abel
  rw [quasiSpinCasimir, hm]
  module

/-! ### Seniority multiplets -/

variable {ψ : V} {v : ℕ}

/-- NP-23.3. A seniority-`v` state `ψ` (`S₋ ψ = 0`, `N ψ = v ψ`) and its descendants:
`N (S₊^k ψ) = (v + 2k) S₊^k ψ` and `S₀ (S₊^k ψ) = ((v + 2k - Ω)/2) S₊^k ψ`. -/
theorem seniority_number (h : IsCAR a c) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    nucleonNumber a c ((quasiSpinPlus σ c ^ k) ψ) = ((v : K) + 2 * k) • (quasiSpinPlus σ c ^ k) ψ ∧
      quasiSpinZ a c ((quasiSpinPlus σ c ^ k) ψ) =
        (((v : K) + 2 * k - Fintype.card P) / 2) • (quasiSpinPlus σ c ^ k) ψ := by
  have hN : ∀ k : ℕ, nucleonNumber a c ((quasiSpinPlus σ c ^ k) ψ) =
      ((v : K) + 2 * k) • (quasiSpinPlus σ c ^ k) ψ := by
    intro k
    induction k with
    | zero => simpa using hNum
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp (nucleonNumber a c),
        number_mul_quasiSpinPlus h, LinearMap.add_apply, mul_apply_eq_comp, ih, map_smul,
        LinearMap.smul_apply, ← add_smul]
      push_cast; congr 1; ring
  refine ⟨hN k, ?_⟩
  rw [quasiSpinZ, LinearMap.smul_apply, LinearMap.sub_apply, hN, LinearMap.smul_apply,
    one_apply_eq_self, ← sub_smul, smul_smul]
  congr 1; ring

/-- NP-23.4. Lowering a descendant: `S₋ (S₊^(k+1) ψ) = (k + 1)(Ω - v - k) S₊^k ψ`. -/
theorem seniority_lowering (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    quasiSpinMinus σ a ((quasiSpinPlus σ c ^ (k + 1)) ψ) =
      (((k : K) + 1) * ((Fintype.card P : K) - v - k)) • (quasiSpinPlus σ c ^ k) ψ := by
  have hMP : ∀ x : V, quasiSpinMinus σ a (quasiSpinPlus σ c x) =
      quasiSpinPlus σ c (quasiSpinMinus σ a x) + (Fintype.card P : K) • x - nucleonNumber a c x := by
    intro x
    rw [← mul_apply_eq_comp, quasiSpinMinus_mul_plus h hSign]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self]
    abel
  induction k with
  | zero =>
    rw [zero_add, pow_one, hMP, hLowest, map_zero, hNum, pow_zero, one_apply_eq_self, zero_add,
      ← sub_smul]
    congr 1; push_cast; ring
  | succ k ih =>
    rw [pow_succ' _ (k + 1), mul_apply_eq_comp, hMP, ih, map_smul,
      (seniority_number h hNum (k + 1)).1, ← mul_apply_eq_comp, ← pow_succ', ← add_smul,
      ← sub_smul]
    congr 1; push_cast; ring

/-- `S₊ S₋ (S₊^k ψ) = k (Ω - v - k + 1) S₊^k ψ`. -/
lemma seniority_plus_minus (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    quasiSpinPlus σ c (quasiSpinMinus σ a ((quasiSpinPlus σ c ^ k) ψ)) =
      ((k : K) * ((Fintype.card P : K) - v - k + 1)) • (quasiSpinPlus σ c ^ k) ψ := by
  cases k with
  | zero => simp [hLowest]
  | succ k =>
    rw [seniority_lowering h hSign hLowest hNum k, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    congr 1; push_cast; ring

/-- NP-23.5. **Pairing energies.** A descendant `S₊^k ψ` of a seniority-`v` state, with
`n = v + 2k` nucleons, is an eigenvector of `H = -G S₊ S₋` with eigenvalue
`-(G/4)(n - v)(2Ω - n - v + 2)`. -/
theorem seniority_pairing_energy (G : K) (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    pairingHamiltonian G σ a c ((quasiSpinPlus σ c ^ k) ψ) =
      (-(G / 4) * (((v : K) + 2 * k) - v) *
        (2 * (Fintype.card P : K) - ((v : K) + 2 * k) - v + 2)) • (quasiSpinPlus σ c ^ k) ψ := by
  rw [pairingHamiltonian, LinearMap.smul_apply, mul_apply_eq_comp,
    seniority_plus_minus h hSign hLowest hNum, smul_smul]
  congr 1; ring

/-- NP-23.6. The descendants of a seniority-`v` state carry quasispin `s = (Ω - v)/2`:
`S² (S₊^k ψ) = s (s + 1) S₊^k ψ`. -/
theorem seniority_casimir (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    quasiSpinCasimir σ a c ((quasiSpinPlus σ c ^ k) ψ) =
      (((Fintype.card P : K) - v) / 2 * (((Fintype.card P : K) - v) / 2 + 1)) •
        (quasiSpinPlus σ c ^ k) ψ := by
  have hCas : quasiSpinCasimir σ a c = quasiSpinPlus σ c * quasiSpinMinus σ a +
      quasiSpinZ a c * quasiSpinZ a c - quasiSpinZ a c := by
    rw [quasiSpinPlus_mul_minus h hSign]; abel
  have hZ := (seniority_number (σ := σ) h hNum k).2
  rw [hCas, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    seniority_plus_minus h hSign hLowest hNum, hZ, map_smul, hZ, smul_smul, ← add_smul,
    ← sub_smul]
  congr 1; ring

/-- NP-23.7. The descendants `S₊^k ψ` of a nonzero seniority-`v` state are nonzero for
`v + k ≤ Ω`, so they are genuine eigenvectors. -/
theorem seniority_descendant_ne_zero (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ)
    (hNonzero : ψ ≠ 0) (k : ℕ) (hRange : v + k ≤ Fintype.card P) :
    (quasiSpinPlus σ c ^ k) ψ ≠ 0 := by
  induction k with
  | zero => simpa using hNonzero
  | succ k ih =>
    intro hZero
    have hL := seniority_lowering h hSign hLowest hNum k
    rw [hZero, map_zero] at hL
    have hcoef : ((k : K) + 1) * ((Fintype.card P : K) - v - k) ≠ 0 := by
      have e : (Fintype.card P : K) - v - k = ((Fintype.card P - (v + k) : ℕ) : K) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e]
      exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (by exact_mod_cast (by omega))
    exact ih (by omega) ((smul_eq_zero.mp hL.symm).resolve_left hcoef)

/-- NP-23.8. A vacuum (`a_i ψ = 0` for every mode) has seniority 0, and the pair state `S₊ ψ`
(`n = 2`, `v = 0`) has pairing energy `-G Ω`. -/
theorem pairing_pair_energy (G : K) (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hVacuum : ∀ i, a i ψ = 0) :
    quasiSpinMinus σ a ψ = 0 ∧ nucleonNumber a c ψ = 0 ∧
      pairingHamiltonian G σ a c (quasiSpinPlus σ c ψ) =
        (-G * Fintype.card P) • quasiSpinPlus σ c ψ := by
  have hLowest : quasiSpinMinus σ a ψ = 0 := by
    simp [quasiSpinMinus, pairAnn, LinearMap.sum_apply, mul_apply_eq_comp, hVacuum]
  have hNum : nucleonNumber a c ψ = 0 := by
    simp [nucleonNumber, LinearMap.sum_apply, mul_apply_eq_comp, hVacuum]
  refine ⟨hLowest, hNum, ?_⟩
  have e := seniority_pairing_energy (v := 0) G h hSign hLowest (by simpa using hNum) 1
  rw [pow_one] at e
  rw [e]; congr 1; push_cast; ring

end Shell

/-! ### The Fock-space realization -/

section Fock

open QM.ManyBody Matrix

variable {P : Type*} {M : ℕ}

/-- The Jordan–Wigner annihilators on `M` modes, labelled by the shell modes through `e`. -/
noncomputable def fockAnn (e : P × Bool → Fin M) (i : P × Bool) :
    Module.End ℂ (Finset (Fin M) → ℂ) := Matrix.toLinAlgEquiv' (ann (e i))

/-- The Jordan–Wigner creators on `M` modes, labelled by the shell modes through `e`. -/
noncomputable def fockCre (e : P × Bool → Fin M) (i : P × Bool) :
    Module.End ℂ (Finset (Fin M) → ℂ) := Matrix.toLinAlgEquiv' (cre (e i))

/-- NP-23.9. The Fock-space operators satisfy the canonical anticommutation relations, for
any injective labelling `e` of the `2Ω` shell modes by `M` Fock modes. -/
theorem fock_isCAR [DecidableEq P] (e : P × Bool → Fin M) (he : Function.Injective e) :
    IsCAR (fockAnn e) (fockCre e) :=
  { ann_ann := fun i j => by
      simp only [fockAnn, ← map_mul, ← map_add, ann_mul_ann_add, map_zero]
    cre_cre := fun i j => by
      simp only [fockCre, ← map_mul, ← map_add, cre_mul_cre_add, map_zero]
    ann_cre := fun i j => by
      simp only [fockAnn, fockCre, ← map_mul, ← map_add, ann_mul_cre_add, he.eq_iff]
      split_ifs <;> simp }

/-- NP-23.10. The Fock vacuum `|∅⟩` is nonzero and annihilated by every `a_i`. -/
theorem fock_vacuum_annihilated (e : P × Bool → Fin M) :
    (Pi.single ∅ 1 : Finset (Fin M) → ℂ) ≠ 0 ∧
      ∀ i, fockAnn e i (Pi.single ∅ 1) = 0 := by
  refine ⟨fun h0 => by simpa using congrFun h0 ∅, fun i => ?_⟩
  rw [fockAnn, Matrix.toLinAlgEquiv'_apply, ann_mulVec_single]
  simp

/-- NP-23.11. On the Fock space, for a real phase, the matrix of `S₋` is the conjugate
transpose of that of `S₊`. -/
theorem fock_quasiSpinMinus_eq_conjTranspose [Fintype P] (e : P × Bool → Fin M) (σ : P → ℂ)
    (hReal : ∀ p, star (σ p) = σ p) :
    (∑ p, σ p • (cre (e (p, true)) * cre (e (p, false))))ᴴ =
        ∑ p, σ p • (ann (e (p, false)) * ann (e (p, true))) ∧
      quasiSpinMinus σ (fockAnn e) =
        Matrix.toLinAlgEquiv' (∑ p, σ p • (ann (e (p, false)) * ann (e (p, true)))) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, hReal]
    rfl
  · simp only [quasiSpinMinus, pairAnn, fockAnn, map_sum, map_smul, map_mul]

end Fock

end Coelestis.NuclearPhysics
