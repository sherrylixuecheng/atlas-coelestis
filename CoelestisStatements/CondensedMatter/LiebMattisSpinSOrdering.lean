import CoelestisStatements.CondensedMatter.LiebMattisSpinSReference

/-!
# CD-22 · The Lieb–Mattis theorem for arbitrary site spins

Theory: Lieb and Mattis (1962). For a connected bipartite antiferromagnetic Heisenberg model
with sublattice spins `S_A = Σ_{x ∈ A} S_x`, `S_B = Σ_{x ∉ A} S_x`, the sector ground energies
`E_n` (sector with `n` lowerings, `S^z = S_A + S_B - n`) decrease strictly down to the sector
`n* = min(2 S_A, 2 S_B)` (`S^z = |S_A - S_B|`) and do not decrease after it; the ground state of
each sector `n ≤ n*` is a highest-weight state, of total spin `S_A + S_B - n`. Hence the
absolute ground level is that of the spin `|S_A - S_B|` multiplet.

Setting and assumptions (explicit hypotheses):
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange `0 < J x y` on every edge (`hJ`);
* site dimensions `d x ≥ 2`, that is spins `S_x = (d x - 1)/2 ≥ 1/2`, possibly site dependent.
The Hamiltonian is `lmHeisenberg G A J = Σ_{x ∈ A, x ~ y} J x y S_x · S_y` on the full
configuration space, `lmSectorHam G A J n` its sector matrix and `lmGround G A J n` the sector
ground energy.

Proved:
* `lm_spin_s_highest_weight`: for `n ≤ n*` every sector ground vector, extended to the full
  space, is annihilated by `S⁺`; `lm_spin_s_ground_casimir`: it has Casimir eigenvalue
  `M(M+1)` with `M = S_A + S_B - n`;
* `lm_spin_s_sector_order`: `E_{n+1} < E_n` for `n + 1 ≤ n*`, and `E_n ≤ E_{n+1}` for
  `n* ≤ n < 2(S_A + S_B)`;
* `lm_spin_s_global_ground`: every eigenvalue in every sector is at least `E_{n*}`, strictly
  above it in the sectors `n < n*`.

Proof sketch. Sectors are the eigenspaces of the diagonal total `S^z`, and the commutation
relations move vectors between them. Sector ground vectors are Marshall-positive and simple
(`lm_marshall_spin_s`). For `n ≤ n*`, `S⁻S⁺ψ` is again a ground vector, so a multiple of `ψ`;
its pairing with the Marshall-nonnegative highest-weight reference vector `w` of the sector is
`⟨S⁺w, S⁺ψ⟩ = 0`, while `⟨w, ψ⟩ > 0`, so `S⁻S⁺ψ = 0` and `S⁺ψ = 0`. Lowering a sector ground
vector with `n + 1 ≤ n*` gives a vector of energy `E_n` in sector `n + 1`, nonzero because
`S⁺S⁻ψ = 2(S - n)ψ`; if `E_{n+1} = E_n` it would be a multiple of the highest-weight ground
vector of sector `n + 1`, contradicting `S⁺S⁻ψ ≠ 0`. Beyond `n*`, raising the ground vector of
sector `n + 1` cannot vanish: its pairing with `(S_A⁻)^a (S_B⁻)^(2S_B) Ω` (or the same with the
sublattices exchanged) equals the pairing of the sign-definite vector
`(S_A⁻)^(a+1) (S_B⁻)^(2S_B) Ω` with the Marshall-positive ground vector.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), strict increase beyond `n*` (the
mirror image of the strict part under spin flip) and the variational characterization of `E(S)`
as the lowest energy of total spin `S`.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

variable (d) in
/-- The maximal total spin `Σ_x S_x`. -/
noncomputable def lmSpinMax : ℝ := ∑ x, (((d x : ℝ) - 1) / 2)

/-- Ground energy of a magnetization sector. -/
noncomputable def lmGround (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (n : ℕ) : ℝ :=
  groundEnergy (complexMatrix (lmSectorHam (d := d) G A J n))

variable (d) in
/-- The ladder-form total-spin Casimir `S⁻S⁺ + S^z(S^z + 1)`. -/
noncomputable def lmCasimir : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmTotMinus d * lmTotPlus d + lmTotZ d * (lmTotZ d + 1)

/-- Extension by zero of a sector vector. -/
noncomputable def lmExt {n : ℕ} (u : LMSector d n → ℝ) : LMCfg d → ℝ :=
  fun c => if h : ∑ x, (c x : ℕ) = n then u ⟨c, h⟩ else 0

/-- The matrix of any `H` on the sector with `n` lowerings. -/
noncomputable def lmSecOf (H : Matrix (LMCfg d) (LMCfg d) ℝ) (n : ℕ) :
    Matrix (LMSector d n) (LMSector d n) ℝ :=
  fun c c' => H c.1 c'.1

/-- Ground energy of any `H` on the sector with `n` lowerings. -/
noncomputable def lmGroundOf (H : Matrix (LMCfg d) (LMCfg d) ℝ) (n : ℕ) : ℝ :=
  groundEnergy (complexMatrix (lmSecOf H n))

theorem lm_heisenberg_isSymm (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    (lmHeisenberg (d := d) G A J).IsSymm := by
  sorry

theorem lm_heisenberg_commute_minus (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotMinus d = lmTotMinus d * lmHeisenberg (d := d) G A J := by
  sorry

/-- The total `S^z` is diagonal with entry `Σ_x (S_x - c x)`. -/
theorem lm_totZ_mulVec (v : LMCfg d → ℝ) (c : LMCfg d) :
    (lmTotZ d *ᵥ v) c = (∑ x, (((d x : ℝ) - 1) / 2 - ((c x : ℕ) : ℝ))) * v c := by
  sorry

theorem lm_supp_of_totZ {v : LMCfg d → ℝ} {n : ℕ}
    (hv : lmTotZ d *ᵥ v = (lmSpinMax d - n) • v) (c : LMCfg d) (hc : v c ≠ 0) :
    ∑ x, (c x : ℕ) = n := by
  sorry

theorem lm_totZ_of_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    lmTotZ d *ᵥ v = (lmSpinMax d - n) • v := by
  sorry

/-- Raising moves a vector from sector `n + 1` to sector `n`. -/
theorem lm_plus_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n + 1) :
    ∀ c, (lmTotPlus d *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n := by
  sorry

/-- Lowering moves a vector from sector `n` to sector `n + 1`. -/
theorem lm_minus_supp {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    ∀ c, (lmTotMinus d *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n + 1 := by
  sorry

/-- The Hamiltonian preserves sectors. -/
theorem lm_heisenberg_supp (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    {v : LMCfg d → ℝ} {n : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) :
    ∀ c, (lmHeisenberg (d := d) G A J *ᵥ v) c ≠ 0 → ∑ x, (c x : ℕ) = n := by
  sorry

theorem lm_ext_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    {u : LMSector d n → ℝ} {a : ℝ} (hu : lmSectorHam (d := d) G A J n *ᵥ u = a • u) :
    lmHeisenberg (d := d) G A J *ᵥ lmExt u = a • lmExt u := by
  sorry

/-- Variational bound in the full space: a nonzero sector-`n` eigenvector has energy at
least `E_n`. -/
theorem lm_ground_le (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) {n : ℕ}
    {v : LMCfg d → ℝ} {a : ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n) (hvne : v ≠ 0)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = a • v) : lmGround (d := d) G A J n ≤ a := by
  sorry

/-- **Sector ground states up to `n*` are highest weight.** -/
theorem lm_spin_s_highest_weight (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmTotPlus d *ᵥ v = 0 := by
  sorry

/-- **Spin of the sector ground states up to `n*`.** The ladder Casimir has eigenvalue
`M(M+1)` with `M = Σ S_x - n`. -/
theorem lm_spin_s_ground_casimir (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmCasimir d *ᵥ v = ((lmSpinMax d - n) * (lmSpinMax d - n + 1)) • v := by
  sorry

/-- **Lieb–Mattis sector ordering for spin S.** -/
theorem lm_spin_s_sector_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns → lmGround (d := d) G A J (n + 1) < lmGround (d := d) G A J n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGround (d := d) G A J n ≤ lmGround (d := d) G A J (n + 1)) := by
  sorry

/-- **Lieb–Mattis global ground level for spin S.** Every eigenvalue of every magnetization
sector `n ≤ 2(S_A + S_B)` is at least the ground energy of the sector `n* = min(2S_A, 2S_B)`
(`S^z = |S_A - S_B|`), and strictly above it in every sector with `n < n*`
(`S^z > |S_A - S_B|`). -/
theorem lm_spin_s_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a) := by
  sorry

end

end Coelestis.CondensedMatter
