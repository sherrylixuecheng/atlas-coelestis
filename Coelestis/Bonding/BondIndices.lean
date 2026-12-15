import Coelestis.Bonding.PopulationAnalysis

/-!
# CB-13 · Wiberg and Mayer bond indices

Closed-shell molecular orbital theory in a finite basis of real atomic orbitals (AOs) indexed by a
finite type `ι`; each AO sits on one atom, recorded by `atom : ι → A`. As in CB-12, `S` is the AO
overlap matrix and `P` the (spin-summed) AO density matrix, both real; `tr(P S) = N` is the
electron number.

* **Wiberg (1968).** In an orthonormal basis (semi-empirical CNDO/INDO, or after Löwdin
  orthogonalization) the bond index between atoms `A` and `B` is
  `W_AB = Σ_{μ∈A} Σ_{ν∈B} P_μν²`.
* **Mayer (1983).** In a non-orthogonal basis the bond index is
  `B_AB = Σ_{μ∈A} Σ_{ν∈B} (P S)_μν (P S)_νμ`.

Results:
1. The Mayer index is symmetric, `B_AB = B_BA` (CB-13.1). This is a re-indexing of the double sum
   and needs no symmetry of `P` or `S`.
2. In an orthonormal basis (`S = 1`) and for a symmetric density matrix the Mayer index is the
   Wiberg index (CB-13.2).
3. Sum rule: `Σ_A Σ_B B_AB = tr((P S)²)` for any `P`, `S` (CB-13.3).
4. For a closed-shell single determinant (restricted Hartree–Fock), `P S P = 2 P`, hence
   `(P S)² = 2 P S`. Under this hypothesis `Σ_B B_AB = 2 Q_A`, where `Q_A` is the Mulliken gross
   population of atom `A` (CB-12); equivalently Mayer's valence
   `V_A = Σ_{B ≠ A} B_AB = 2 Q_A − B_AA` (CB-13.4).
5. Under the same hypothesis and `tr(P S) = N`, `Σ_A Σ_B B_AB = 2 N` (CB-13.5).
6. Wiberg indices are nonnegative (CB-13.6).

Assumptions and scope. Scalars are real (the standard closed-shell setting); the closed-shell
condition enters only as the explicit matrix hypothesis `(P S)² = 2 P S` in CB-13.4/5, which is
what a doubly occupied RHF determinant satisfies; it is not derived from an SCF procedure here.
The identity in CB-13.4 is derived directly from the definitions under the explicit closed-shell
matrix hypothesis; this formalization makes no claim about the cited paper's exact derivation.
Not covered: open-shell and correlated (non-idempotent)
density matrices, spin-resolved Mayer indices, multicentre indices, the Wiberg index in a
non-orthogonal basis via Löwdin orthogonalization (`S^{1/2} P S^{1/2}`), basis-set dependence, and
any link between bond indices and classical bond multiplicities beyond the definitions.

Proof sketch: (1) swap the two finite sums and commute the product; (2) `P * 1 = P` and
`P_νμ = P_μν`; (3,4) for fixed `μ`, the sum over atoms `B` and AOs `ν` on `B` regroups to a sum
over all `ν` (`Finset.sum_fiberwise`), giving the diagonal entry `((P S)²)_μμ`; (6) squares are
nonnegative.

Catalogue id: CB-13.
-/

open Matrix

namespace Coelestis.Bonding

variable {ι A : Type*} [Fintype ι] [DecidableEq A]

/-- Wiberg bond index `W_AB = Σ_{μ∈A} Σ_{ν∈B} P_μν²` (orthonormal AO basis). -/
def wibergIndex (atom : ι → A) (P : Matrix ι ι ℝ) (a b : A) : ℝ :=
  ∑ μ with atom μ = a, ∑ ν with atom ν = b, P μ ν ^ 2

/-- Mayer bond index `B_AB = Σ_{μ∈A} Σ_{ν∈B} (P S)_μν (P S)_νμ`. -/
def mayerIndex (atom : ι → A) (P S : Matrix ι ι ℝ) (a b : A) : ℝ :=
  ∑ μ with atom μ = a, ∑ ν with atom ν = b, (P * S) μ ν * (P * S) ν μ

/-- **(CB-13.1)** The Mayer bond index is symmetric in the two atoms. -/
theorem mayerIndex_comm (atom : ι → A) (P S : Matrix ι ι ℝ) (a b : A) :
    mayerIndex atom P S a b = mayerIndex atom P S b a := by
  unfold mayerIndex
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => mul_comm _ _

variable [DecidableEq ι] in
/-- **(CB-13.2)** In an orthonormal basis (`S = 1`) and for a symmetric density matrix, the Mayer
bond index equals the Wiberg bond index. -/
theorem mayerIndex_one_eq_wibergIndex (atom : ι → A) (P : Matrix ι ι ℝ) (hSymm : P.IsSymm)
    (a b : A) : mayerIndex atom P 1 a b = wibergIndex atom P a b := by
  unfold mayerIndex wibergIndex
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_one, hSymm.apply ν μ, sq]

/-- Row sum of the Mayer indices: `Σ_B B_AB = Σ_{μ∈A} ((P S)²)_μμ`. -/
private theorem mayerIndex_row_sum [Fintype A] (atom : ι → A) (P S : Matrix ι ι ℝ) (a : A) :
    ∑ b, mayerIndex atom P S a b = ∑ μ with atom μ = a, ((P * S) * (P * S)) μ μ := by
  unfold mayerIndex
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_fiberwise, Matrix.mul_apply]

/-- **(CB-13.3)** Sum rule: the Mayer indices summed over all ordered pairs of atoms give
`tr((P S)²)`. -/
theorem mayerIndex_sum [Fintype A] (atom : ι → A) (P S : Matrix ι ι ℝ) :
    ∑ a, ∑ b, mayerIndex atom P S a b = ((P * S) * (P * S)).trace := by
  simp only [mayerIndex_row_sum]
  rw [Finset.sum_fiberwise]
  rfl

/-- **(CB-13.4)** Mayer's valence relation for a closed-shell density matrix, `(P S)² = 2 P S`:
the Mayer indices of atom `A` sum to twice its Mulliken gross population, and the Mayer valence
`Σ_{B ≠ A} B_AB` equals `2 Q_A − B_AA`. -/
theorem mayer_valence [Fintype A] (atom : ι → A) (P S : Matrix ι ι ℝ)
    (hClosedShell : (P * S) * (P * S) = (2 : ℝ) • (P * S)) (a : A) :
    ∑ b, mayerIndex atom P S a b = 2 * mullikenGross atom P S a ∧
      ∑ b with b ≠ a, mayerIndex atom P S a b =
        2 * mullikenGross atom P S a - mayerIndex atom P S a a := by
  have hrow : ∑ b, mayerIndex atom P S a b = 2 * mullikenGross atom P S a := by
    rw [mayerIndex_row_sum, hClosedShell, mullikenGross, Finset.mul_sum]
    rfl
  refine ⟨hrow, ?_⟩
  rw [← hrow, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b = a)]
  have : (Finset.univ.filter fun b : A => b = a) = {a} := by ext; simp
  rw [this, Finset.sum_singleton]
  ring

/-- **(CB-13.5)** For a closed-shell density matrix, `(P S)² = 2 P S`, normalized to `N`
electrons, the Mayer indices summed over all ordered pairs of atoms give `2 N`. -/
theorem mayerIndex_sum_eq_two_electronNumber [Fintype A] (atom : ι → A) (P S : Matrix ι ι ℝ)
    (N : ℕ) (hClosedShell : (P * S) * (P * S) = (2 : ℝ) • (P * S))
    (hN : (P * S).trace = N) :
    ∑ a, ∑ b, mayerIndex atom P S a b = 2 * N := by
  rw [mayerIndex_sum, hClosedShell, trace_smul, hN, smul_eq_mul]

/-- **(CB-13.6)** Wiberg bond indices are nonnegative. -/
theorem wibergIndex_nonneg (atom : ι → A) (P : Matrix ι ι ℝ) (a b : A) :
    0 ≤ wibergIndex atom P a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Coelestis.Bonding
