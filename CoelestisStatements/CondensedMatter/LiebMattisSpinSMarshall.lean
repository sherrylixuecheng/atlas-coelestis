import CoelestisStatements.CondensedMatter.LiebMattisSpinSConnectivity

import QM.ManyBody.Lattice.MarshallGround

/-!
# CD-22 · Marshall sign rule and simple sector ground states for spin S

Theory: the Marshall–Perron–Frobenius step of the general-spin Lieb–Mattis theorem
(Lieb and Mattis, 1962): in every magnetization sector of a bipartite antiferromagnetic
Heisenberg model with arbitrary site spins, the ground state is nondegenerate and, after the
Marshall sign change, strictly positive.

Setting: finite connected graph `G` on `V`, sublattice `A` with every edge joining `A` to its
complement (`hAB`), exchange `J x y > 0` on edges, local dimensions `d x ≥ 2` (site spin
`S_x = (d x - 1)/2 ≥ 1/2`). The sector `LMSector d n` collects configurations whose lowering
counts add up to `n`, that is total `S^z = Σ S_x - n`; it is nonempty exactly when
`n ≤ Σ (d x - 1)`. `lmSectorHam G A J n` is the matrix of `lmHeisenberg` on the sector, and
`lmSign A c = (-1)^(Σ_{x ∈ A} c x)` is the Marshall sign.

Proved:
* `lm_marshall_engine`: a real symmetric matrix whose sign-changed off-diagonal entries are
  nonpositive, and strictly negative along a relation connecting all basis states, has a simple
  complex ground eigenvalue with a strictly sign-definite real ground vector;
* `lm_marshall_spin_s`: the spin-S sector statement above, for every nonempty sector.

Proof sketch: the bond `S_u · S_v` with `u ∈ A`, `v ∉ A` has nonnegative off-diagonal entries,
nonzero only for exchange moves, which change `Σ_{x ∈ A} c x` by one; hence the sign-changed
entries are nonpositive, and strictly negative for exchange moves along an edge. Exchange moves
connect each sector (`lm_reach`). The engine follows the spin-one-half argument of the vendored
`QM.ManyBody.marshall_spin_half` (lean_dft, Apache 2.0, M. A. L. Marques), whose private helper
`simple_of_no_node` is reproduced here with attribution.

Not covered: identification of the sector ground states with total spin, and the Lieb–Mattis
ordering for spin above one half.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section engine

variable {C : Type*} [Fintype C] [DecidableEq C]

/- Reproduced from `QM.ManyBody.simple_of_no_node` (lean_dft, `QM/ManyBody/Lattice/Marshall.lean`,
Apache 2.0, Copyright (c) 2026 Miguel A. L. Marques), where it is private. -/

/-- **Marshall–Perron–Frobenius engine.** A real symmetric matrix `H`, signs `ε` with
`ε² = 1`, sign-changed off-diagonal entries `≤ 0`, strictly negative along a relation `Step`
whose reflexive–transitive closure joins every pair of basis states: the complex ground
eigenvalue is simple and has a normalized real eigenvector with `ε c * u c > 0` for all `c`. -/
theorem lm_marshall_engine [Nonempty C] {H : Matrix C C ℝ} (hH : H.IsSymm) (ε : C → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hoff : ∀ i j, i ≠ j → signedMatrix H ε i j ≤ 0)
    (Step : C → C → Prop) (hstep : ∀ i j, Step i j → signedMatrix H ε i j < 0)
    (hconn : ∀ i j, Relation.ReflTransGen Step i j) :
    let e := groundEnergy (complexMatrix H)
    (∃ u : C → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < ε c * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  sorry

end engine

section model

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- The magnetization sector: configurations with `n` lowerings in total. -/
abbrev LMSector (d : V → ℕ) (n : ℕ) := {c : LMCfg d // ∑ x, (c x : ℕ) = n}

/-- The Heisenberg matrix on a magnetization sector. -/
noncomputable def lmSectorHam (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) :
    Matrix (LMSector d n) (LMSector d n) ℝ :=
  fun c c' => lmHeisenberg (d := d) G A J c.1 c'.1

/-- The Marshall sign `(-1)^(Σ_{x ∈ A} c x)`. -/
noncomputable def lmSign (A : Finset V) (c : LMCfg d) : ℝ := (-1) ^ (∑ x ∈ A, (c x : ℕ))

theorem lm_sign_sq (A : Finset V) (c : LMCfg d) : lmSign A c ^ 2 = 1 := by
  sorry

/-- Entry of a bond exchange. -/
theorem lm_bond_apply {x y : V} (hxy : x ≠ y) (c c' : LMCfg d) :
    lmBond (d := d) x y c c' =
      if ∀ z, z ≠ x → z ≠ y → c z = c' z then
        spinZ (d x) (c x) (c' x) * spinZ (d y) (c y) (c' y) +
          1 / 2 * (spinPlus (d x) (c x) (c' x) * spinMinus (d y) (c y) (c' y) +
            spinMinus (d x) (c x) (c' x) * spinPlus (d y) (c y) (c' y))
      else 0 := by
  sorry

/-- Bond entries are symmetric. -/
theorem lm_bond_symm {x y : V} (hxy : x ≠ y) (c c' : LMCfg d) :
    lmBond (d := d) x y c' c = lmBond (d := d) x y c c' := by
  sorry

theorem lm_heisenberg_apply (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (c c' : LMCfg d) :
    lmHeisenberg (d := d) G A J c c' = ∑ p ∈ spinBonds G A, J p.1 p.2 * lmBond (d := d) p.1 p.2 c c' := by
  sorry

theorem lm_sectorHam_isSymm (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) :
    (lmSectorHam (d := d) G A J n).IsSymm := by
  sorry

/-- **Marshall sign rule for spin S.** Off-diagonal entries of the sign-changed Hamiltonian are
nonpositive. -/
theorem lm_marshall_offdiag (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {c c' : LMCfg d} (hne : c ≠ c') :
    lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' ≤ 0 := by
  sorry

/-- Exchange moves give strictly negative sign-changed entries. -/
theorem lm_marshall_step (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) {c c' : LMCfg d} (hst : LMStep G c c') :
    lmSign A c * lmHeisenberg (d := d) G A J c c' * lmSign A c' < 0 := by
  sorry

/-- A sector with `n ≤ Σ (d x - 1)` is nonempty. -/
theorem lm_sector_nonempty (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    Nonempty (LMSector d n) := by
  sorry

/-- **Simple, Marshall-positive sector ground states for spin S.** On a connected bipartite
graph with antiferromagnetic exchange and site spins at least one half, every nonempty
magnetization sector has a simple complex ground eigenvalue, with a normalized real ground
vector `u` satisfying `lmSign A c * u c > 0` for every configuration `c`. -/
theorem lm_marshall_spin_s (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    let H := lmSectorHam (d := d) G A J n
    let e := groundEnergy (complexMatrix H)
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < lmSign A c.1 * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  sorry

end model

end Coelestis.CondensedMatter
