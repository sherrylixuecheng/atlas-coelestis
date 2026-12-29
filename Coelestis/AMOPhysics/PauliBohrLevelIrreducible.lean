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

Catalogue id: AM-03. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Hy : HydrogenAtom 3}

/-- A Pauli system at the Bohr level `n` whose dimension is `(n + 1)²` is irreducible. -/
theorem pauli_irreducible_of_finrank_eq [FiniteDimensional ℂ V] (P : PauliSystem V Hy)
    (hk : Hy.k ≠ 0) {n : ℕ} (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1)
    (hDim : Module.finrank ℂ V = (n + 1) ^ 2) : PauliIrreducible P := by
  intro W hL hA
  by_cases hBot : W = ⊥
  · exact Or.inl hBot
  · right
    letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hBot
    have hPreserveH : Set.MapsTo P.H W W := by
      intro v hv
      change P.H v ∈ W
      rw [hH]
      exact W.smul_mem _ hv
    let restricted : PauliSystem W Hy :=
      { L := fun i => (P.L i).restrict (fun v hv => hL i v hv)
        A := fun i => (P.A i).restrict (fun v hv => hA i v hv)
        H := P.H.restrict hPreserveH
        comm_L_L := fun i => by ext x; exact DFunLike.congr_fun (P.comm_L_L i) (x : V)
        comm_L_A_self := fun i => by ext x; exact DFunLike.congr_fun (P.comm_L_A_self i) (x : V)
        comm_L_A_succ := fun i => by ext x; exact DFunLike.congr_fun (P.comm_L_A_succ i) (x : V)
        comm_L_A_pred := fun i => by ext x; exact DFunLike.congr_fun (P.comm_L_A_pred i) (x : V)
        comm_A_A := fun i => by ext x; exact DFunLike.congr_fun (P.comm_A_A i) (x : V)
        comm_H_L := fun i => by ext x; exact DFunLike.congr_fun (P.comm_H_L i) (x : V)
        comm_H_A := fun i => by ext x; exact DFunLike.congr_fun (P.comm_H_A i) (x : V)
        A_sq := by ext x; exact DFunLike.congr_fun P.A_sq (x : V)
        L_dot_A := by ext x; exact DFunLike.congr_fun P.L_dot_A (x : V) }
    have hRestricted : restricted.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1 := by
      ext x
      exact DFunLike.congr_fun hH (x : V)
    obtain ⟨m, hLevel, hLower⟩ := restricted.exists_energyLevel_le_finrank_of_H_eq
      (Hy.energyLevel_neg (by decide) hk n) hRestricted
    have hSame : n = m := (Hy.energyLevel_strictMono (by decide) hk).injective hLevel
    subst m
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le W) (hDim ▸ hLower)

/-- At a Bohr level, irreducibility is equivalent to the dimension `(n + 1)²`. -/
theorem pauli_irreducible_iff_finrank_eq [FiniteDimensional ℂ V] [Nontrivial V]
    (P : PauliSystem V Hy) (hk : Hy.k ≠ 0) {n : ℕ}
    (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1) :
    PauliIrreducible P ↔ Module.finrank ℂ V = (n + 1) ^ 2 := by
  constructor
  · intro hIrr
    obtain ⟨m, hLevel, hRank⟩ := pauli_irreducible_finrank_eq P
      (Hy.energyLevel_neg (by decide) hk n) hH hIrr
    have hSame : n = m := (Hy.energyLevel_strictMono (by decide) hk).injective hLevel
    simpa only [← hSame] using hRank
  · exact pauli_irreducible_of_finrank_eq P hk hH

end Coelestis.AMOPhysics
