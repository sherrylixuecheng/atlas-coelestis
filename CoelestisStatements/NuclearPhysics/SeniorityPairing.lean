import QM.ManyBody.Fock
import Mathlib.Algebra.Algebra.Basic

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

end Abstract

section Shell

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {a c : P × Bool → Module.End K V} {σ : P → K}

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
  sorry

/-- NP-23.2. Casimir identity `S₊ S₋ = S² - S₀² + S₀`. -/
theorem quasiSpinPlus_mul_minus (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1) :
    quasiSpinPlus σ c * quasiSpinMinus σ a =
      quasiSpinCasimir σ a c - quasiSpinZ a c * quasiSpinZ a c + quasiSpinZ a c := by
  sorry

/-! ### Seniority multiplets -/

variable {ψ : V} {v : ℕ}

/-- NP-23.3. A seniority-`v` state `ψ` (`S₋ ψ = 0`, `N ψ = v ψ`) and its descendants:
`N (S₊^k ψ) = (v + 2k) S₊^k ψ` and `S₀ (S₊^k ψ) = ((v + 2k - Ω)/2) S₊^k ψ`. -/
theorem seniority_number (h : IsCAR a c) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    nucleonNumber a c ((quasiSpinPlus σ c ^ k) ψ) = ((v : K) + 2 * k) • (quasiSpinPlus σ c ^ k) ψ ∧
      quasiSpinZ a c ((quasiSpinPlus σ c ^ k) ψ) =
        (((v : K) + 2 * k - Fintype.card P) / 2) • (quasiSpinPlus σ c ^ k) ψ := by
  sorry

/-- NP-23.4. Lowering a descendant: `S₋ (S₊^(k+1) ψ) = (k + 1)(Ω - v - k) S₊^k ψ`. -/
theorem seniority_lowering (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    quasiSpinMinus σ a ((quasiSpinPlus σ c ^ (k + 1)) ψ) =
      (((k : K) + 1) * ((Fintype.card P : K) - v - k)) • (quasiSpinPlus σ c ^ k) ψ := by
  sorry

/-- NP-23.5. **Pairing energies.** A descendant `S₊^k ψ` of a seniority-`v` state, with
`n = v + 2k` nucleons, is an eigenvector of `H = -G S₊ S₋` with eigenvalue
`-(G/4)(n - v)(2Ω - n - v + 2)`. -/
theorem seniority_pairing_energy (G : K) (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    pairingHamiltonian G σ a c ((quasiSpinPlus σ c ^ k) ψ) =
      (-(G / 4) * (((v : K) + 2 * k) - v) *
        (2 * (Fintype.card P : K) - ((v : K) + 2 * k) - v + 2)) • (quasiSpinPlus σ c ^ k) ψ := by
  sorry

/-- NP-23.6. The descendants of a seniority-`v` state carry quasispin `s = (Ω - v)/2`:
`S² (S₊^k ψ) = s (s + 1) S₊^k ψ`. -/
theorem seniority_casimir (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ) (k : ℕ) :
    quasiSpinCasimir σ a c ((quasiSpinPlus σ c ^ k) ψ) =
      (((Fintype.card P : K) - v) / 2 * (((Fintype.card P : K) - v) / 2 + 1)) •
        (quasiSpinPlus σ c ^ k) ψ := by
  sorry

/-- NP-23.7. The descendants `S₊^k ψ` of a nonzero seniority-`v` state are nonzero for
`v + k ≤ Ω`, so they are genuine eigenvectors. -/
theorem seniority_descendant_ne_zero (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hLowest : quasiSpinMinus σ a ψ = 0) (hNum : nucleonNumber a c ψ = (v : K) • ψ)
    (hNonzero : ψ ≠ 0) (k : ℕ) (hRange : v + k ≤ Fintype.card P) :
    (quasiSpinPlus σ c ^ k) ψ ≠ 0 := by
  sorry

/-- NP-23.8. A vacuum (`a_i ψ = 0` for every mode) has seniority 0, and the pair state `S₊ ψ`
(`n = 2`, `v = 0`) has pairing energy `-G Ω`. -/
theorem pairing_pair_energy (G : K) (h : IsCAR a c) (hSign : ∀ p, σ p * σ p = 1)
    (hVacuum : ∀ i, a i ψ = 0) :
    quasiSpinMinus σ a ψ = 0 ∧ nucleonNumber a c ψ = 0 ∧
      pairingHamiltonian G σ a c (quasiSpinPlus σ c ψ) =
        (-G * Fintype.card P) • quasiSpinPlus σ c ψ := by
  sorry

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
    IsCAR (fockAnn e) (fockCre e) := by
  sorry

/-- NP-23.10. The Fock vacuum `|∅⟩` is nonzero and annihilated by every `a_i`. -/
theorem fock_vacuum_annihilated (e : P × Bool → Fin M) :
    (Pi.single ∅ 1 : Finset (Fin M) → ℂ) ≠ 0 ∧
      ∀ i, fockAnn e i (Pi.single ∅ 1) = 0 := by
  sorry

/-- NP-23.11. On the Fock space, for a real phase, the matrix of `S₋` is the conjugate
transpose of that of `S₊`. -/
theorem fock_quasiSpinMinus_eq_conjTranspose [Fintype P] (e : P × Bool → Fin M) (σ : P → ℂ)
    (hReal : ∀ p, star (σ p) = σ p) :
    (∑ p, σ p • (cre (e (p, true)) * cre (e (p, false))))ᴴ =
        ∑ p, σ p • (ann (e (p, false)) * ann (e (p, true))) ∧
      quasiSpinMinus σ (fockAnn e) =
        Matrix.toLinAlgEquiv' (∑ p, σ p • (ann (e (p, false)) * ann (e (p, true)))) := by
  sorry

end Fock

end Coelestis.NuclearPhysics
