import Mathlib
import CoelestisStatements.CondensedMatter.LiebMattisMarshallGroundSpin
import CoelestisStatements.CondensedMatter.LiebMattisSectorLadder

/-!
# CD-22 · Strict energy ordering at a highest-weight sector ground state

A positive-magnetization energy eigenvector descends to the next sector
at the same energy. The adjoint raising map does not kill the descended
vector. If the next sector has a simple ground state killed by raising,
the descended vector therefore lies strictly above that ground energy.
This gives the adjacent-sector comparison used above the Lieb–Mattis
ground spin once the highest-weight reference and sector simplicity
have been identified.

## CD-22 · Descent of an energy eigenstate in positive magnetization

For an adjoint pair of spin-ladder operators with the spin commutator,
a nonzero eigenstate of positive magnetization cannot vanish under
lowering. When the Hamiltonian commutes with lowering, the resulting
state has the same energy and one unit less magnetization.
The operators and their commutation relations are explicit hypotheses.
The bipartite reference multiplet and the ordering of its sector
energies require further construction.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.CondensedMatter

theorem lieb_mattis_ladder_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H Z R L : E →ₗ[ℝ] E) (v : E) (hv : v ≠ 0) (e m : ℝ) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x)) :
    L v ≠ 0 ∧ H (L v) = e • L v ∧ Z (L v) = (m - 1) • L v := by
  sorry

/-- When the lower sector ground ray is annihilated by raising, a
nonzero descended vector has strictly higher energy. -/
theorem lieb_mattis_strict_descent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hL : L v ≠ 0) (hH : H (L v) = e • L v) (hZ : Z (L v) = m • L v)
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = m • u → H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = m • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  sorry

/-- Strict adjacent-sector ordering whenever the lower sector has a
simple highest-weight ground state. -/
theorem lieb_mattis_strict_adjacent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hv : v ≠ 0) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x))
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = (m - 1) • u →
      H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = (m - 1) • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  sorry

end Coelestis.CondensedMatter

/-!
## CD-22 · Lieb–Mattis ground spin of the bipartite spin-half Heisenberg antiferromagnet

Theory: for a connected bipartite antiferromagnetic Heisenberg model on a finite lattice
with sublattices `A` and `B = Aᶜ`, the ground state carries total spin `|S_A - S_B|`
(Lieb and Mattis, 1962).

Setting and assumptions (each an explicit hypothesis below):
* spin one-half on every site, in the Ising basis `SpinSector V r` of configurations with
  `r` down spins, and the imported Hamiltonian `heisenberg G A J r`
  (`Σ_{x ∈ A, x ~ y} J x y (S_x · S_y)` on the sector);
* `G` a finite connected simple graph (`hG`), bipartite with respect to `A` (`hAB`);
* antiferromagnetic exchange, `0 < J x y` on every edge (`hJ`).

Total spin is measured by the Casimir in ladder form
`liebMattisCasimir V r = S⁻S⁺ + S^z (S^z + 1)`, where `S⁺` is the total raising matrix
`liebMattisRaise` of CD-87 (matrix element one for flipping one down spin up),
`S⁻ = (S⁺)ᵀ` and `S^z = N/2 - r` on the sector (`liebMattisSz`). On sector `0`
the raising term vanishes.

Version proved: spin one-half sites, in the magnetization sector `r = min(|A|, |B|)`,
that is `S^z = |S_A - S_B|` with `S_A = |A|/2`, `S_B = |B|/2`. In that sector
1. the ground energy is nondegenerate (complex ground eigenspace of dimension one);
2. the normalized ground vector has strict Marshall signs;
3. it is an eigenvector of the Casimir with eigenvalue `S(S+1)`, `S = |S_A - S_B|`.

Proof sketch: pair every site of the smaller sublattice with a distinct site of the larger
one. The product of singlets on the pairs with all surplus spins up has Marshall-signed
coordinates that are nonnegative and not all zero, and it is killed by `S⁺`, because the
two terms raising either end of an empty pair cancel. Hence it is a Casimir eigenvector
with eigenvalue `S(S+1)`. The Casimir commutes with the Hamiltonian since `S⁺`
intertwines adjacent sectors (CD-87). The upstream Marshall theorem gives a simple,
strictly Marshall-positive sector ground state; its positive overlap with the reference
transfers the Casimir eigenvalue (`lieb_mattis_marshall_ground_spin`).

Not covered: that the ground energy of this sector is the ground energy of the full
Hamiltonian on all sectors (so that the global ground multiplet has spin `|S_A - S_B|`),
the ordering `E(S)` of the lowest levels of each spin (CD-68 is conditional), spins
higher than one half, and the identification of the ladder-form Casimir with the
exchange sum `(Σ_x S_x)²`, which is the standard su(2) identity and is used here as the
definition.

Catalogue ids: CD-68.3–CD-68.6 (toward CD-22). Written by Claude Opus 5.5 medium, building on the drafts
`LiebMattisMarshallGroundSpin`, `LiebMattisReferenceOverlap` and `LiebMattisSectorLadder`
by GPT-6.2 Sol medium, and on the Marshall theorem of lean_dft (M. A. L. Marques).
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite
open scoped Pointwise

namespace Coelestis.CondensedMatter

/-- Total magnetization `S^z = N/2 - r` of the sector with `r` down spins among `N` sites. -/
noncomputable def liebMattisSz (V : Type*) [Fintype V] (r : ℕ) : ℝ :=
  (Fintype.card V : ℝ) / 2 - r

/-- The total-spin Casimir on the sector with `r` down spins, in ladder form
`S⁻S⁺ + S^z (S^z + 1)`. The raising term is absent on the fully polarized sector. -/
noncomputable def liebMattisCasimir (V : Type*) [Fintype V] [DecidableEq V] :
    (r : ℕ) → Matrix (SpinSector V r) (SpinSector V r) ℝ
  | 0 => (liebMattisSz V 0 * (liebMattisSz V 0 + 1)) • 1
  | k + 1 => (liebMattisRaise (V := V) k)ᵀ * liebMattisRaise (V := V) k +
      (liebMattisSz V (k + 1) * (liebMattisSz V (k + 1) + 1)) • 1

/-- Support of the paired reference: every down spin lies on a pair `(i, π i)` with
`i ∈ M`, and each pair carries exactly one down spin. -/
def liebMattisPairedSupport {V : Type*} [DecidableEq V] {r : ℕ} (M : Finset V)
    (π : V → V) (t : SpinSector V r) : Prop :=
  (∀ x ∈ t.val, x ∈ M ∨ x ∈ M.image π) ∧ ∀ i ∈ M, (i ∈ t.val ↔ π i ∉ t.val)

/-- The product of singlets on the pairs `(i, π i)`, `i ∈ M`, with all other spins up,
in the Ising basis. Its coordinates carry the Marshall sign of `A`. -/
noncomputable def liebMattisSectorReference {V : Type*} [DecidableEq V] (A M : Finset V)
    (π : V → V) (r : ℕ) (t : SpinSector V r) : ℝ := by
  classical
  exact if liebMattisPairedSupport M π t then marshallSign A t else 0

/-- The paired reference is a highest-weight vector: total raising annihilates it. -/
theorem lieb_mattis_reference_highest_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A M : Finset V) (π : V → V) (k : ℕ) (hcard : M.card = k + 1)
    (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) :
    liebMattisRaise k *ᵥ liebMattisSectorReference A M π (k + 1) = 0 := by
  sorry

/-- The total-spin Casimir commutes with the Heisenberg Hamiltonian in every sector. -/
theorem lieb_mattis_casimir_commute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    Commute (heisenberg G A J r) (liebMattisCasimir V r) := by
  sorry

/-- Lieb–Mattis in a sector, for a given pairing of a sublattice-adapted set `M` of size
`r` into its complement: the sector ground state is Marshall-positive and has Casimir
eigenvalue `S(S+1)` with `S = S^z = N/2 - r`. -/
theorem lieb_mattis_sector_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y)
    (M : Finset V) (π : V → V) (r : ℕ) (hcard : M.card = r)
    (hπM : ∀ i ∈ M, π i ∉ M) (hinj : Set.InjOn π M)
    (hMA : ∀ i ∈ M, (i ∈ A ↔ π i ∉ A)) :
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (liebMattisSz V r * (liebMattisSz V r + 1)) • v := by
  sorry

/-- **Lieb–Mattis theorem (CD-22), spin one-half, ground-spin sector.** For a finite
connected bipartite spin-half Heisenberg antiferromagnet, in the sector with
`S^z = |S_A - S_B|` (that is `min(|A|, |B|)` down spins) the ground energy is
nondegenerate, its normalized ground vector has strict Marshall signs, and that vector has
total spin `S = |S_A - S_B| = ||A| - |B|| / 2`. -/
theorem lieb_mattis_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let r := min A.card Aᶜ.card
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    let S : ℝ := |(A.card : ℝ) - (Aᶜ.card : ℝ)| / 2
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (E : ℂ)) = 1 ∧
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v := by
  sorry

end Coelestis.CondensedMatter
