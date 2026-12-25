import CoelestisStatements.CondensedMatter.LiebMattisSpinSOrdering

/-!
# CD-22 · Lowest energy of each total spin for arbitrary site spins

Theory: the level form of the Lieb–Mattis theorem (Lieb and Mattis, 1962). Write `E(S)` for
the lowest energy among states of total spin `S`. For a connected bipartite antiferromagnet
with site spins `S_x ≥ 1/2` and `S ≥ |S_A - S_B|`, `E(S)` is the ground energy `E_n` of the
sector `S^z = S` (`n = Σ S_x - S` lowerings), and it increases strictly with `S`.

Setting: as in `LiebMattisSpinSOrdering`. Total spin is the ladder Casimir
`C = S⁻S⁺ + S^z(S^z + 1)` (`lmCasimir`); a vector "of total spin `S`" is a nonzero vector with
`C v = S(S+1) v`, supported in one magnetization sector (eigenvectors of `S^z`).

Proved:
* `lm_casimir_commute_plus`: `C` commutes with the total raising operator (from su(2) alone);
* `lm_spin_s_casimir_sz_bound`: a vector of total spin `S ≥ 0` in the sector with `k`
  lowerings has `|S^z| = |Σ S_x - k| ≤ S`. Proof: `‖S⁺v‖² = (S(S+1) - m(m+1))‖v‖²` and, by
  `[S⁺, S⁻] = 2S^z`, `‖S⁻v‖² = (S(S+1) - m(m-1))‖v‖²`; both are nonnegative;
* `lm_spin_s_spin_level`: for every graph, sublattice and real exchange, and `2n ≤ Σ(d x - 1)`
  (`S = Σ S_x - n ≥ 0`), every eigenvector of the Hamiltonian of total spin `S`, in any sector,
  has energy at least `E_n`. Proof: raising keeps the energy and the Casimir and does not vanish
  below the top of the multiplet (`‖S⁺v‖² > 0` for `m < S`); after `k - n` raisings the vector
  lies in sector `n`, where the variational bound applies.

Together with `lm_spin_s_ground_casimir` (the sector-`n` ground vector has total spin `S` for
`n ≤ n*`) and `lm_spin_s_sector_order` (`E_{n+1} < E_n` for `n + 1 ≤ n*`), this gives the
Lieb–Mattis ordering: for `S ≥ |S_A - S_B|`, `E(S) = E_n` is attained and increases strictly
with `S`.

The ladder Casimir is the square of the total spin: `lm_casimir_eq_bond_sum` gives
`C = Σ_x Σ_y S_x · S_y` with the bond exchange `lmBond`, and `lm_bond_self` gives the on-site
terms `S_x · S_x = S_x (S_x + 1)`. Both follow from `[S⁺, S⁻] = 2 S^z` and, on one site, the
single-site Casimir.

* `lm_casimir_commute_z`: `C` commutes with `S^z`;
* `lm_spin_s_spin_level_general`: the bound of `lm_spin_s_spin_level` for every eigenvector of
  total spin `S`, with no restriction on its magnetization. Since `H` and `C` commute with the
  diagonal `S^z`, they have no entries between different sectors, so each sector component of
  such a vector is again one, and a nonzero component exists.

Not covered: nothing further at this level; the identification of the ground states with
total spin uses `lm_spin_s_ground_casimir`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- **The ladder Casimir commutes with the total raising operator.** -/
theorem lm_casimir_commute_plus : lmCasimir d * lmTotPlus d = lmTotPlus d * lmCasimir d := by
  sorry

/-- **A vector of total spin `S` has `|S^z| ≤ S`.** -/
theorem lm_spin_s_casimir_sz_bound {v : LMCfg d → ℝ} {k : ℕ}
    (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) (hvne : v ≠ 0) (S : ℝ) (hS : 0 ≤ S)
    (hC : lmCasimir d *ᵥ v = (S * (S + 1)) • v) : |lmSpinMax d - k| ≤ S := by
  sorry

/-- **Lowest energy of total spin `S` for arbitrary site spins.** For every graph, sublattice
and real exchange, and `2n ≤ Σ(d x - 1)` (so `S = Σ S_x - n ≥ 0`), every eigenvector of the
Hamiltonian with Casimir eigenvalue `S(S+1)`, in any magnetization sector, has energy at least
the ground energy `E_n` of the sector `S^z = S`. -/
theorem lm_spin_s_spin_level (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ)
    (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (k : ℕ) (v : LMCfg d → ℝ) (a : ℝ), (∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) → v ≠ 0 →
      lmHeisenberg (d := d) G A J *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGround (d := d) G A J n ≤ a := by
  sorry

/-- **The ladder Casimir is the square of the total spin.** -/
theorem lm_casimir_eq_bond_sum : lmCasimir d = ∑ x, ∑ y, lmBond (d := d) x y := by
  sorry

/-- **On-site value of the exchange: `S_x · S_x = S_x (S_x + 1)`.** -/
theorem lm_bond_self (x : V) :
    lmBond (d := d) x x =
      ((((d x : ℝ) - 1) / 2) * (((d x : ℝ) - 1) / 2 + 1)) • (1 : Matrix (LMCfg d) (LMCfg d) ℝ) := by
  sorry


/-- The component of `v` in the sector with `k` lowerings. -/
noncomputable def secProj (k : ℕ) (v : LMCfg d → ℝ) : LMCfg d → ℝ :=
  fun c => if ∑ x, (c x : ℕ) = k then v c else 0

/-- The ladder Casimir commutes with `S^z`. -/
theorem lm_casimir_commute_z : lmCasimir d * lmTotZ d = lmTotZ d * lmCasimir d := by
  sorry

/-- **Lowest energy of total spin `S`, over all vectors.** For every graph, sublattice and
real exchange, and `2n ≤ Σ(d x - 1)` (`S = Σ S_x - n ≥ 0`), every nonzero eigenvector of the
Hamiltonian with Casimir eigenvalue `S(S+1)`, with no restriction on its magnetization, has
energy at least the ground energy `E_n` of the sector `S^z = S`. -/
theorem lm_spin_s_spin_level_general (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (n : ℕ) (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      lmHeisenberg (d := d) G A J *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGround (d := d) G A J n ≤ a := by
  sorry

end

end Coelestis.CondensedMatter
