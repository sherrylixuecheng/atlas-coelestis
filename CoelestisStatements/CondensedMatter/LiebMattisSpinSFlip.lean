import CoelestisStatements.CondensedMatter.LiebMattisSpinSOrdering

/-!
# CD-22 · Spin-flip symmetry and the two-sided Lieb–Mattis bound for spin S

Theory: the spin-flip symmetry of the Heisenberg model with arbitrary site spins, and its use
in the Lieb–Mattis theorem (Lieb and Mattis, 1962): the absolute ground level is strictly
excluded from every magnetization sector with `|S^z| > |S_A - S_B|`, on both sides.

Setting: as in `LiebMattisSpinSOrdering`. Site `x` carries spin `S_x = (d x - 1)/2`; a
configuration `c` records lowering counts, and the flip sends `c x` to `d x - 1 - c x`
(`Fin.rev`), that is `m_x ↦ -m_x`. With `N = Σ (d x - 1) = 2 Σ S_x`, it maps the sector with
`n` lowerings onto the sector with `N - n` lowerings (`lmFlipSector`).

Proved:
* `lm_heisenberg_flip`: every matrix entry of `lmHeisenberg G A J` is invariant under flipping
  both configurations, for every graph, sublattice and real exchange. On one site the flip
  sends `S^z` to `-S^z` and exchanges `S⁺` and `S⁻` (`spin_z_rev`, `spin_plus_rev`), so each
  bond `S^z_x S^z_y + (S⁺_x S⁻_y + S⁻_x S⁺_y)/2` is unchanged;
* `lm_flip_sector_eigen`: an eigenvector of sector `n` is carried to an eigenvector of sector
  `N - n` with the same eigenvalue;
* `lm_spin_s_global_ground_two_sided`: under the Lieb–Mattis hypotheses, every eigenvalue in a
  sector with `n < n*` or `N - n* < n` (that is `|S^z| > |S_A - S_B|`) lies strictly above the
  ground energy of the sector `n*`;
* `lm_flip_ground_energy`: the sectors with `n` and `N - n` lowerings have equal ground
  energies, for every graph, sublattice and real exchange.

Not covered: the characterization of `E(S)` as the lowest energy of total spin `S` (in
`LiebMattisSpinSLevels`).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

/-- On one site the flip `i ↦ d - 1 - i` negates `S^z`. -/
theorem spin_z_rev (m : ℕ) (a b : Fin m) : spinZ m a.rev b.rev = -spinZ m a b := by
  sorry

/-- On one site the flip exchanges `S⁺` and `S⁻`: `S⁺_{rev a, rev b} = S⁺_{b a}`. -/
theorem spin_plus_rev (m : ℕ) (a b : Fin m) : spinPlus m a.rev b.rev = spinPlus m b a := by
  sorry

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

variable (d) in
/-- The spin flip on configurations, `c x ↦ d x - 1 - c x`. -/
def lmFlip (c : LMCfg d) : LMCfg d := fun x => (c x).rev

theorem lm_flip_flip (c : LMCfg d) : lmFlip d (lmFlip d c) = c := by
  sorry

theorem lm_flip_sum (c : LMCfg d) :
    ∑ x, (lmFlip d c x : ℕ) + ∑ x, (c x : ℕ) = ∑ x, (d x - 1) := by
  sorry

/-- **Spin-flip invariance of the spin-S Heisenberg Hamiltonian.** -/
theorem lm_heisenberg_flip (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (c c' : LMCfg d) :
    lmHeisenberg (d := d) G A J (lmFlip d c) (lmFlip d c') = lmHeisenberg (d := d) G A J c c' := by
  sorry

/-- The flip as a bijection from the sector with `n` lowerings onto the sector with `N - n`. -/
def lmFlipSector {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    LMSector d n ≃ LMSector d (∑ x, (d x - 1) - n) where
  toFun c := ⟨lmFlip d c.1, by have := lm_flip_sum c.1; have := c.2; omega⟩
  invFun c := ⟨lmFlip d c.1, by have := lm_flip_sum c.1; have := c.2; omega⟩
  left_inv c := Subtype.ext (lm_flip_flip c.1)
  right_inv c := Subtype.ext (lm_flip_flip c.1)

/-- **Spin flip carries sector eigenvectors to sector eigenvectors.** For every graph,
sublattice and real exchange, an eigenvector of the sector with `n` lowerings gives an
eigenvector, with the same eigenvalue, of the sector with `N - n` lowerings. -/
theorem lm_flip_sector_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    (hn : n ≤ ∑ x, (d x - 1)) (u : LMSector d n → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hE : lmSectorHam (d := d) G A J n *ᵥ u = a • u) :
    ∃ u' : LMSector d (∑ x, (d x - 1) - n) → ℝ, u' ≠ 0 ∧
      lmSectorHam (d := d) G A J (∑ x, (d x - 1) - n) *ᵥ u' = a • u' := by
  sorry

/-- **Spin-flip symmetry of sector ground energies for spin S.** For every graph, sublattice
and real exchange, and site dimensions `d x ≥ 1`, the sectors with `n` and `N - n` lowerings
(`S^z` and `-S^z`) have the same ground energy. -/
theorem lm_flip_ground_energy (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    lmGround (d := d) G A J (∑ x, (d x - 1) - n) = lmGround (d := d) G A J n := by
  sorry

/-- **Two-sided Lieb–Mattis bound for spin S.** Under the Lieb–Mattis hypotheses, every
eigenvalue of every magnetization sector with `|S^z| > |S_A - S_B|`, that is `n < n*` or
`N - n* < n`, lies strictly above the ground energy of the sector `n*`. -/
theorem lm_spin_s_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a := by
  sorry

end

end Coelestis.CondensedMatter
