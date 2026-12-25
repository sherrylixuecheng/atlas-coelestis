import CoelestisStatements.CondensedMatter.LiebMattisGlobalOrdering

/-!
# CD-22 · Spin-flip symmetry and the magnetization range of a total-spin multiplet (spin one-half)

Theory: Lieb–Mattis theorem for the bipartite spin-half Heisenberg antiferromagnet (Lieb and
Mattis, 1962), the two steps that complete the spin-half ordering statements of
`LiebMattisGlobalOrdering`.

Setting: finite site set `V` with `N` sites, the imported sector Hamiltonian `heisenberg G A J r`
on configurations `SpinSector V r` with `r` down spins, and the CD-68 ladder-form Casimir
`liebMattisCasimir V r = S⁻S⁺ + S^z(S^z + 1)` with `S^z = liebMattisSz V r = N/2 - r`.

Results:
1. Spin flip. Flipping every spin maps the configuration with down set `s` to the one with down
   set `sᶜ`, a bijection from sector `r` to sector `N - r`. It commutes with every bond exchange,
   so it carries eigenvectors of `heisenberg G A J r` to eigenvectors of
   `heisenberg G A J (N - r)` with the same eigenvalue (`lieb_mattis_spin_flip_eigen`), and the
   two sectors have equal ground energies (`lieb_mattis_spin_flip_ground_energy`). This holds
   for every graph, sublattice and real exchange.
2. Two-sided strict exclusion (`lieb_mattis_global_ground_two_sided`): for the connected
   bipartite antiferromagnet, every eigenvalue in a sector with `|S^z| > |S_A - S_B|` lies
   strictly above the ground energy of the sector `S^z = |S_A - S_B|`.
3. Magnetization range (`lieb_mattis_casimir_sz_bound`): a nonzero vector of Casimir eigenvalue
   `S(S + 1)`, `S ≥ 0`, in sector `r` has `|S^z| ≤ S`. Proof: `‖S⁺v‖² ≥ 0` gives
   `S^z(S^z+1) ≤ S(S+1)`, and the ladder commutator (CD-91.1) rewrites the Casimir as
   `S⁺S⁻ + S^z(S^z - 1)`, so `‖S⁻v‖² ≥ 0` gives `S^z(S^z-1) ≤ S(S+1)`.
4. Lowest level of each spin over all sectors (`lieb_mattis_spin_level_all_sectors`): for
   `S ≥ |S_A - S_B|`, every total-spin-`S` energy eigenvector, in any sector, has energy at
   least the ground energy of the sector `S^z = S`.

Not covered: spins higher than one half; the identification of the ladder Casimir with the
exchange sum is in `LiebMattisCasimirExchange`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite



namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global spin flip: the down set of a configuration is replaced by its complement. -/
def liebMattisFlip {r : ℕ} (hr : r ≤ Fintype.card V) :
    SpinSector V r ≃ SpinSector V (Fintype.card V - r) where
  toFun s := ⟨s.valᶜ, Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_compl, Set.powersetCard.mem_iff.mp s.2])⟩
  invFun t := ⟨t.valᶜ, Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_compl, Set.powersetCard.mem_iff.mp t.2]; omega)⟩
  left_inv s := Subtype.ext (compl_compl _)
  right_inv t := Subtype.ext (compl_compl _)

/-- **Spin-flip symmetry.** Flipping all spins carries an eigenvector of the sector with `r`
down spins to a nonzero eigenvector of the sector with `N - r` down spins, same eigenvalue. -/
theorem lieb_mattis_spin_flip_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (r : ℕ) (hr : r ≤ Fintype.card V) (u : SpinSector V r → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hH : heisenberg G A J r *ᵥ u = a • u) :
    ∃ u' : SpinSector V (Fintype.card V - r) → ℝ, u' ≠ 0 ∧
      heisenberg G A J (Fintype.card V - r) *ᵥ u' = a • u' := by
  sorry

/-- **Spin-flip symmetry of ground energies.** The sectors with `r` and `N - r` down spins
have the same ground energy. -/
theorem lieb_mattis_spin_flip_ground_energy (G : SimpleGraph V) (A : Finset V)
    (J : V → V → ℝ) (r : ℕ) (hr : r ≤ Fintype.card V) :
    groundEnergy (complexMatrix (heisenberg G A J (Fintype.card V - r))) =
      groundEnergy (complexMatrix (heisenberg G A J r)) := by
  sorry

/-- **Lieb–Mattis, two-sided strict exclusion (spin one-half).** Every eigenvalue in a sector
with `|S^z| > |S_A - S_B|` (fewer than `r*` or more than `N - r*` down spins) lies strictly
above the ground energy of the sector `S^z = |S_A - S_B|`. -/
theorem lieb_mattis_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    ∀ r : ℕ, r ≤ Fintype.card V → (r < rs ∨ Fintype.card V - rs < r) →
      ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 → heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a := by
  sorry

/-- **Magnetization range of a total-spin multiplet.** A nonzero vector of Casimir eigenvalue
`S(S + 1)`, `S ≥ 0`, in any sector has `|S^z| ≤ S`. -/
theorem lieb_mattis_casimir_sz_bound (r : ℕ) (v : SpinSector V r → ℝ) (hv : v ≠ 0)
    (S : ℝ) (hS : 0 ≤ S) (hC : liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) :
    |liebMattisSz V r| ≤ S := by
  sorry

/-- **Lieb–Mattis lowest level of each spin, all sectors (spin one-half).** For
`r ≤ min(|A|, |B|)` and `S = N/2 - r`, every energy eigenvector of total spin `S`, in any
sector, has energy at least the ground energy of the sector `S^z = S`. -/
theorem lieb_mattis_spin_level_all_sectors (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    ∀ (k : ℕ) (u : SpinSector V k → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J k *ᵥ u = a • u →
      liebMattisCasimir V k *ᵥ u = (S * (S + 1)) • u →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤ a := by
  sorry

end

end Coelestis.CondensedMatter
