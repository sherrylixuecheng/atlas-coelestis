import CoelestisStatements.CondensedMatter.LiebMattisSpinSMultiplet

/-!
# CD-22 · Lieb–Mattis with ferromagnetic bonds inside the sublattices

Theory: the Lieb–Mattis theorem (Lieb and Mattis, 1962) for arbitrary site spins with the g² = 0
case of the 1962 exchange condition: antiferromagnetic (or vanishing) couplings between the two
sublattices and ferromagnetic (or vanishing) couplings inside each sublattice. The ground level
of the finite system is exactly one multiplet of total spin `|S_A - S_B|`, sector ground states
are nondegenerate and Marshall-positive, and the lowest level of total spin `S` increases with
`S ≥ |S_A - S_B|` in the sense of the Lieb–Mattis ordering.

Setting and assumptions (explicit hypotheses of every headline theorem):
* finite site set `V`, sublattice `A` (complement `B = Aᶜ`), site spins
  `S_x = (d x - 1)/2 ≥ 1/2` (`hd : ∀ x, 2 ≤ d x`);
* inter-sublattice exchange: a finite graph `G` every edge of which joins `A` to
  `B` (`hAB`), with `J x y > 0` on its edges (`hJ`); the inter-sublattice part of the
  Hamiltonian is `lmHeisenberg G A J = Σ_{x ∈ A, x ~ y} J x y S_x · S_y` (couplings off `G`
  vanish, so `G` is the support of the antiferromagnetic bonds);
* intra-sublattice exchange: any `K : V → V → ℝ` with `K x y ≤ 0` whenever `x ≠ y` lie in the
  same sublattice (`hK`); `lmIntra A K = Σ_{x ≠ y, same sublattice} K x y S_x · S_y` over
  ordered pairs (values of `K` between the sublattices are not read);
* connectivity: a connected graph `Gc` (`hGc`) each edge of which is an antiferromagnetic bond
  of `G` or a strictly ferromagnetic same-sublattice pair, `K x y < 0` or `K y x < 0` (`hcov`).
  Taking `Gc` to be the graph of all nonzero couplings, this is the connectivity assumption of
  Lieb–Mattis (1962); `Gc = G` recovers the case of a connected antiferromagnetic graph.
The Hamiltonian is `lmLMHam G A J K = lmHeisenberg G A J + lmIntra A K`; for `K = 0` it is the
Hamiltonian of CD-22.17–CD-22.33 (`lm_ferro_reduces`). `lmSecOf H n` is the matrix of `H` on the
sector with `n` lowerings (`S^z = Σ S_x - n`) and `lmGroundOf H n` its ground energy;
`n* = min(2S_A, 2S_B)` is the sector `S^z = |S_A - S_B|`.

Proved, for `H = lmLMHam G A J K`:
* `lm_ferro_marshall`: every nonempty sector has a simple ground eigenvalue with a
  Marshall-positive ground vector;
* `lm_ferro_sector_order`, `lm_ferro_global_ground`, `lm_ferro_global_ground_two_sided`: the
  sector ground energies decrease strictly down to `n*` and do not decrease after it, every
  sector eigenvalue is `≥ E_{n*}`, strictly when `|S^z| > |S_A - S_B|`;
* `lm_ferro_spin_level`: `E_n` is the lowest energy of total spin `S = Σ S_x - n` over all
  eigenvectors, for `S ≥ 0`;
* `lm_ferro_multiplet_energy`, `lm_ferro_full_ground`, `lm_ferro_ground_spin`,
  `lm_ferro_ground_degeneracy`: the full Hamiltonian has ground energy `E_{n*}`, every ground
  vector has total spin `|S_A - S_B|` (`lm_spin_s_ground_spin_value`), and the ground level is
  exactly `(2|S_A - S_B| + 1)`-fold degenerate.

Proof sketch. The chain of CD-22.17–CD-22.33 is stated in its generic form (`lm_gen_*`) for any
Hamiltonian that is symmetric, commutes with `S⁺` and `S^z`, is spin-flip invariant and has the
Marshall–Perron–Frobenius property `LMMarshall`; here `lmLMHam` is shown to have them. The
intra-sublattice part is a Heisenberg model on the complete graph, so symmetry, commutation and
flip invariance are CD-22.14, CD-22.15 and `lm_heisenberg_flip`. Marshall: an off-diagonal entry
of `S_x · S_y` with `x, y` in one sublattice moves one unit between `x` and `y`, which leaves
`Σ_{z ∈ A} c z` and hence the Marshall sign unchanged, so its sign-changed entry is `K x y`
times a nonnegative number, `≤ 0`. Adding these to the inter-sublattice entries (CD-22.17's
`lm_marshall_offdiag`, `lm_marshall_step`) keeps every sign-changed off-diagonal entry `≤ 0` and
the entries of exchange moves along `G` `< 0`. An exchange move across a strictly ferromagnetic
same-sublattice pair has a strictly negative sign-changed entry as well, so every exchange move
along `Gc` is strictly negative, the moves along the connected `Gc` connect each sector
(`lm_reach`), and the engine `lm_marshall_engine` applies.

Not covered: the threshold case g² > 0 of the 1962 condition (intra-sublattice couplings up to
`g²` and inter-sublattice couplings at least `g²`, in particular intra-sublattice
antiferromagnetic couplings); infinite lattices.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Intra-sublattice coupling: `K x y` when `x` and `y` lie in the same sublattice, else `0`. -/
noncomputable def lmIntraCoupling (A : Finset V) (K : V → V → ℝ) : V → V → ℝ :=
  fun x y => if (x ∈ A ↔ y ∈ A) then K x y else 0

variable (d) in
/-- The intra-sublattice exchange `Σ_{x ≠ y, same sublattice} K x y S_x · S_y` (ordered pairs),
written as a Heisenberg model on the complete graph. -/
noncomputable def lmIntra (A : Finset V) (K : V → V → ℝ) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmHeisenberg (d := d) (⊤ : SimpleGraph V) Finset.univ (lmIntraCoupling A K)

variable (d) in
/-- The Lieb–Mattis Hamiltonian with antiferromagnetic inter-sublattice bonds `J` on `G` and
intra-sublattice bonds `K`. -/
noncomputable def lmLMHam (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmHeisenberg (d := d) G A J + lmIntra d A K

/-- **The intra-sublattice term generalizes the CD-22 Hamiltonian.** With `K = 0`,
`lmLMHam` is the Hamiltonian `lmHeisenberg G A J` of CD-22.14–CD-22.33. -/
theorem lm_ferro_reduces (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmLMHam d G A J 0 = lmHeisenberg (d := d) G A J := by
  sorry

/-- `lmLMHam` commutes with the total raising operator. -/
theorem lm_ferro_commute_plus (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    lmLMHam d G A J K * lmTotPlus d = lmTotPlus d * lmLMHam d G A J K := by
  sorry

/-- `lmLMHam` commutes with the total `S^z`. -/
theorem lm_ferro_commute_z (G : SimpleGraph V) (A : Finset V) (J K : V → V → ℝ) :
    lmLMHam d G A J K * lmTotZ d = lmTotZ d * lmLMHam d G A J K := by
  sorry

/-! Headline results for `lmLMHam`. -/

/-- **Marshall sign rule with ferromagnetic intra-sublattice bonds.** Every nonempty
magnetization sector has a simple complex ground eigenvalue with a normalized real ground vector
`u`, `lmSign A c * u c > 0` for every configuration `c`. -/
theorem lm_ferro_marshall (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = lmGroundOf (lmLMHam d G A J K) n • u ∧
      ∀ c, 0 < lmSign A c.1 * u c) ∧
    Module.finrank ℂ (Module.End.eigenspace
      (complexMatrix (lmSecOf (lmLMHam d G A J K) n)).mulVecLin
        (lmGroundOf (lmLMHam d G A J K) n : ℂ)) = 1 := by
  sorry

/-- **Lieb–Mattis sector ordering with ferromagnetic intra-sublattice bonds.** `E_{n+1} < E_n`
for `n + 1 ≤ n*`, and `E_n ≤ E_{n+1}` for `n* ≤ n < 2(S_A + S_B)`. -/
theorem lm_ferro_sector_order (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns →
      lmGroundOf (lmLMHam d G A J K) (n + 1) < lmGroundOf (lmLMHam d G A J K) n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGroundOf (lmLMHam d G A J K) n ≤ lmGroundOf (lmLMHam d G A J K) (n + 1)) := by
  sorry

/-- **Lieb–Mattis global ground sector with ferromagnetic intra-sublattice bonds.** Every
eigenvalue of every sector is at least `E_{n*}`, strictly above it for `n < n*`. -/
theorem lm_ferro_global_ground (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns < a) := by
  sorry

/-- **Two-sided exclusion with ferromagnetic intra-sublattice bonds.** Every eigenvalue of every
sector with `|S^z| > |S_A - S_B|` (`n < n*` or `N - n* < n`) lies strictly above `E_{n*}`. -/
theorem lm_ferro_global_ground_two_sided (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSecOf (lmLMHam d G A J K) n *ᵥ u = a • u → lmGroundOf (lmLMHam d G A J K) ns < a := by
  sorry

/-- **Lowest level of each total spin with ferromagnetic intra-sublattice bonds.** For
`2n ≤ Σ(d x - 1)` (`S = Σ S_x - n ≥ 0`), every nonzero eigenvector of the full Hamiltonian with
Casimir eigenvalue `S(S+1)`, of any magnetization, has energy at least `E_n`. -/
theorem lm_ferro_spin_level (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : 2 * n ≤ ∑ x, (d x - 1)) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      lmLMHam d G A J K *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGroundOf (lmLMHam d G A J K) n ≤ a := by
  sorry

/-- **Ground multiplet sectors with ferromagnetic intra-sublattice bonds.** Every sector with
`n* ≤ n ≤ N - n*` has ground energy `E_{n*}`. -/
theorem lm_ferro_multiplet_energy (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGroundOf (lmLMHam d G A J K) n = lmGroundOf (lmLMHam d G A J K) ns := by
  sorry

/-- **Ground level of the full Hamiltonian with ferromagnetic intra-sublattice bonds.** Every
eigenvalue of `lmLMHam` is at least `E_{n*}`. -/
theorem lm_ferro_full_ground (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → lmLMHam d G A J K *ᵥ v = a • v →
      lmGroundOf (lmLMHam d G A J K) ns ≤ a := by
  sorry

/-- **Lieb–Mattis with ferromagnetic intra-sublattice bonds: every ground vector has total spin
`|S_A - S_B|`.** Every eigenvector of energy `E_{n*}` has Casimir eigenvalue `M(M+1)`,
`M = Σ S_x - n* = |S_A - S_B|` (`lm_spin_s_ground_spin_value`). -/
theorem lm_ferro_ground_spin (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, lmLMHam d G A J K *ᵥ v = lmGroundOf (lmLMHam d G A J K) ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v := by
  sorry

/-- **Degeneracy of the ground level with ferromagnetic intra-sublattice bonds.** The
eigenspace of `lmLMHam` at `E_{n*}` has dimension `N - 2n* + 1 = 2|S_A - S_B| + 1`. -/
theorem lm_ferro_ground_degeneracy (G : SimpleGraph V) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (K : V → V → ℝ)
    (hK : ∀ x y, x ≠ y → (x ∈ A ↔ y ∈ A) → K x y ≤ 0) (Gc : SimpleGraph V)
    (hGc : Gc.Connected)
    (hcov : ∀ x y, Gc.Adj x y → G.Adj x y ∨ ((x ∈ A ↔ y ∈ A) ∧ (K x y < 0 ∨ K y x < 0)))
    (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (lmLMHam d G A J K))
      (lmGroundOf (lmLMHam d G A J K) ns)) = ∑ x, (d x - 1) - 2 * ns + 1 := by
  sorry

end

end Coelestis.CondensedMatter
