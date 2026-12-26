import Coelestis.AMOPhysics.PauliIrreducibleDegeneracy

/-!
# AM-03 · A Pauli system of exact Bohr dimension is irreducible

AM-62 proves that an irreducible finite-dimensional Pauli system at energy `E < 0` has dimension
`(n + 1)²`. This module proves the converse: if `H = E_n` on a space of dimension `(n + 1)²`, no
proper nonzero subspace is invariant under `L` and `A`. Together they characterize irreducibility
by the dimension.

Setting and assumptions: the abstract Pauli system of PhyslibAlpha, `H = E` with `E < 0` on the
whole finite-dimensional space, and `k ≠ 0` so that distinct Bohr levels have distinct energies.
Not covered: that the hydrogen differential operators on their bound states form a Pauli system.

Proof sketch: `L`, `A` and the scalar `H` restrict to a nonzero invariant subspace `W`. The
restricted system has some Bohr level `m` with `E = E_m` and `dim W ≥ (m + 1)²`. Injectivity of the
Bohr levels gives `m = n`, so `W` has full dimension.

Catalogue id: AM-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Hy : HydrogenAtom 3}

/-- The restriction of a Pauli system to a subspace invariant under `L`, `A` and `H`. -/
private noncomputable def restrictInvariant (P : PauliSystem V Hy) (W : Submodule ℂ V)
    (hL : ∀ i, ∀ v ∈ W, P.L i v ∈ W) (hA : ∀ i, ∀ v ∈ W, P.A i v ∈ W)
    (hH : ∀ v ∈ W, P.H v ∈ W) : PauliSystem W Hy where
  L i := (P.L i).restrict (hL i)
  A i := (P.A i).restrict (hA i)
  H := P.H.restrict hH
  comm_L_L i := by
    ext x
    exact congr($(P.comm_L_L i) (x : V))
  comm_L_A_self i := by
    ext x
    exact congr($(P.comm_L_A_self i) (x : V))
  comm_L_A_succ i := by
    ext x
    exact congr($(P.comm_L_A_succ i) (x : V))
  comm_L_A_pred i := by
    ext x
    exact congr($(P.comm_L_A_pred i) (x : V))
  comm_A_A i := by
    ext x
    exact congr($(P.comm_A_A i) (x : V))
  comm_H_L i := by
    ext x
    exact congr($(P.comm_H_L i) (x : V))
  comm_H_A i := by
    ext x
    exact congr($(P.comm_H_A i) (x : V))
  A_sq := by
    ext x
    exact congr($(P.A_sq) (x : V))
  L_dot_A := by
    ext x
    exact congr($(P.L_dot_A) (x : V))

/-- A Pauli system at the Bohr level `n` whose dimension is `(n + 1)²` is irreducible. -/
theorem pauli_irreducible_of_finrank_eq [FiniteDimensional ℂ V] (P : PauliSystem V Hy)
    (hk : Hy.k ≠ 0) {n : ℕ} (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1)
    (hDim : Module.finrank ℂ V = (n + 1) ^ 2) : PauliIrreducible P := by
  intro W hL hA
  rcases eq_or_ne W ⊥ with hBot | hBot
  · exact Or.inl hBot
  · right
    have hNontrivial : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hBot
    have hHW : ∀ v ∈ W, P.H v ∈ W := by
      intro v hv
      rw [hH]
      exact W.smul_mem _ hv
    have hE : Hy.energyLevel n < 0 := HydrogenAtom.energyLevel_neg Hy (by norm_num) hk n
    have hScalar : (restrictInvariant P W hL hA hHW).H = ((Hy.energyLevel n : ℝ) : ℂ) • 1 := by
      ext x
      exact congr($hH (x : V))
    obtain ⟨m, hLevel, hLower⟩ :=
      (restrictInvariant P W hL hA hHW).exists_energyLevel_le_finrank_of_H_eq hE hScalar
    have hmn : n = m :=
      (HydrogenAtom.energyLevel_strictMono Hy (by norm_num) hk).injective hLevel
    subst hmn
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) ?_)
    rw [hDim]
    exact hLower

/-- At a Bohr level, irreducibility is equivalent to the dimension `(n + 1)²`. -/
theorem pauli_irreducible_iff_finrank_eq [FiniteDimensional ℂ V] [Nontrivial V]
    (P : PauliSystem V Hy) (hk : Hy.k ≠ 0) {n : ℕ}
    (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1) :
    PauliIrreducible P ↔ Module.finrank ℂ V = (n + 1) ^ 2 := by
  constructor
  · intro hIrreducible
    obtain ⟨m, hLevel, hFinrank⟩ := pauli_irreducible_finrank_eq P
      (HydrogenAtom.energyLevel_neg Hy (by norm_num) hk n) hH hIrreducible
    have hmn : n = m :=
      (HydrogenAtom.energyLevel_strictMono Hy (by norm_num) hk).injective hLevel
    rw [hFinrank, hmn]
  · exact pauli_irreducible_of_finrank_eq P hk hH

end Coelestis.AMOPhysics
