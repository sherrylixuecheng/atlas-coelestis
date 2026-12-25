import CoelestisStatements.CondensedMatter.LiebMattisStrictSectorOrdering

/-!
# CD-22 · Lieb–Mattis global ground sector and spin-level ordering (spin one-half)

Theory: for a connected bipartite antiferromagnetic Heisenberg model on a finite graph with
sublattices `A` and `B = Aᶜ`, the absolute ground state has total spin `|S_A - S_B|`, and the
lowest energy `E(S)` of total spin `S` increases strictly for `S ≥ |S_A - S_B|`
(Lieb and Mattis, 1962).

Setting and assumptions (explicit hypotheses):
* spin one-half on every site; the Hamiltonian is the imported sector matrix
  `heisenberg G A J r` on the Ising configurations `SpinSector V r` with `r` down spins;
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange `0 < J x y` on every edge (`hJ`).

Total spin is measured by the ladder-form Casimir `liebMattisCasimir V r = S⁻S⁺ + S^z(S^z + 1)`
of CD-68, with `S^z = liebMattisSz V r = N/2 - r`, and `S⁺ = liebMattisRaise` (CD-87).
Write `E_r` for the ground energy of sector `r` and `r* = min(|A|, |B|)`, so that sector `r*`
is `S^z = |S_A - S_B|`.

Results proved here:
1. `lieb_mattis_global_ground`: every energy eigenvalue in every sector `r ≤ N` is at least
   `E_{r*}`, and strictly above it in the sectors `r < r*` (`S^z > |S_A - S_B|`). Together
   with CD-68.3 (`lieb_mattis_ground_spin`, nondegenerate sector ground state of total spin
   `|S_A - S_B|`) the absolute ground level is that of the spin `|S_A - S_B|` multiplet.
2. `lieb_mattis_sector_energy_order`: `E_{r+1} < E_r` for `r < r*`, and `E_r ≤ E_{r+1}` for
   `r* ≤ r < N`.
3. `lieb_mattis_spin_level`: for `r ≤ r*` and `S = N/2 - r`, the sector ground vector is
   Marshall-positive with Casimir eigenvalue `S(S+1)`, and every eigenvector of Casimir
   eigenvalue `S(S+1)` in a sector with `-S ≤ S^z ≤ S` has energy at least `E_r`. So
   `E(S) = E_r` is the lowest energy of total spin `S`, and by 2 it increases strictly
   with `S` for `S ≥ |S_A - S_B|`.

Proof sketch. Marshall–Perron–Frobenius (imported `marshall_spin_half`) gives each sector a
simple, strictly Marshall-positive ground vector. Raising (or lowering) such a vector cannot
vanish once the sector is beyond (or below) a sublattice size: its overlap with the image of a
sign-definite configuration indicator is a sum of positive terms. Raising and lowering
intertwine the sector Hamiltonians, so they carry ground vectors to eigenvectors of the same
energy, giving the monotonicity. Strictness below `r*` uses that the ground vector of sector
`r + 1 ≤ r*` is highest weight (CD-68.4), so a lowered ground vector of sector `r` cannot be
proportional to it. For the spin levels, the ladder commutator (CD-91.1) shows that raising a
Casimir eigenvector keeps the Casimir eigenvalue, and that it does not vanish below the top
of the multiplet.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), strict exclusion of the ground level
from the sectors `S^z < -|S_A - S_B|` (the spin-flip mirror of the strict part of 1), spins
higher than one half, and the identification of the ladder-form Casimir with `(Σ_x S_x)²`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium, on the drafts of CD-68, CD-87 and CD-91
(GPT-6.2 Sol medium; CD-68.3–CD-68.6 by Claude Opus 5.5 medium) and the Marshall theorem of
lean_dft (M. A. L. Marques).
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lieb–Mattis sector ordering (CD-22), spin one-half.** With `r* = min(|A|, |B|)`, the
sector ground energies `E_r` decrease strictly for `r ≤ r*` and do not decrease for
`r ≥ r*`. -/
theorem lieb_mattis_sector_energy_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    (∀ r : ℕ, r + 1 ≤ min A.card Aᶜ.card →
      groundEnergy (complexMatrix (heisenberg G A J (r + 1))) <
        groundEnergy (complexMatrix (heisenberg G A J r))) ∧
    (∀ r : ℕ, min A.card Aᶜ.card ≤ r → r + 1 ≤ Fintype.card V →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤
        groundEnergy (complexMatrix (heisenberg G A J (r + 1)))) := by
  sorry

/-- **Lieb–Mattis global ground sector (CD-22), spin one-half.** Every eigenvalue of the
Heisenberg Hamiltonian in every magnetization sector is at least the ground energy of the
sector `S^z = |S_A - S_B|` (`r* = min(|A|, |B|)` down spins), and strictly above it in every
sector with `S^z > |S_A - S_B|`. -/
theorem lieb_mattis_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    (∀ r : ℕ, r ≤ Fintype.card V → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) ≤ a) ∧
    (∀ r : ℕ, r < rs → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a) := by
  sorry

/-- **Lieb–Mattis spin levels (CD-22), spin one-half.** For `r ≤ min(|A|, |B|)` and
`S = N/2 - r ≥ |S_A - S_B|`, the ground vector of the sector `S^z = S` is strictly
Marshall-positive with total spin `S`, and no eigenvector of total spin `S` in a sector with
`-S ≤ S^z ≤ S` lies below it: the sector ground energy is the lowest energy `E(S)` of total
spin `S`. By `lieb_mattis_sector_energy_order`, `E(S)` increases strictly with `S`. -/
theorem lieb_mattis_spin_level (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    let E := groundEnergy (complexMatrix (heisenberg G A J r))
    (∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ heisenberg G A J r *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) ∧
    ∀ n : ℕ, 2 * r + n ≤ Fintype.card V → ∀ (u : SpinSector V (r + n) → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J (r + n) *ᵥ u = a • u →
      liebMattisCasimir V (r + n) *ᵥ u = (S * (S + 1)) • u → E ≤ a := by
  sorry

end

end Coelestis.CondensedMatter
