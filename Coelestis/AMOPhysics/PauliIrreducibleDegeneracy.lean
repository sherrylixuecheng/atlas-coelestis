import PhyslibAlpha.QuantumMechanics.Hydrogen.PauliSpectrum

/-!
# AM-62 · Exact Bohr degeneracy `n²` for an irreducible Pauli system

Pauli's algebraic treatment of hydrogen works on a space of bound states at one energy
`E < 0`. There the angular momentum `L` and the rescaled Runge–Lenz vector `K = A / √(-2mE)`
give two commuting copies `J₊ = (L + K) / 2ℏ` and `J₋ = (L - K) / 2ℏ` of `su(2)` with equal
Casimirs. If no proper nonzero subspace is invariant under all components of `L` and `A`,
the space is the single `so(4)` multiplet `(j, j)`, so it has dimension `(2j + 1)²`.

Setting and assumptions: the abstract Pauli system of PhyslibAlpha
(`PhyslibAlpha.Hydrogen.PauliSystem`, three dimensions, the hydrogen commutation relations
with `ε → 0`, `L · A = 0` and the `A²` relation) on a complex vector space. The headline
theorem assumes the space is finite-dimensional, nonzero, that `H = E` with `E < 0` holds on
all of it, and the irreducibility hypothesis `PauliIrreducible`. The eigenspace version
assumes the eigenspace of `H` at `E < 0` is nonzero and finite-dimensional and that the
restricted system is irreducible.

Version: the dimension is the `0`-based level count `(n + 1)²` at the Bohr level
`E = Hy.energyLevel n = -m k² / (2 ℏ² (n + 1)²)`, i.e. `N²` for the principal quantum number
`N = n + 1`. The upstream result `PauliSystem.exists_energyLevel_le_finrank` gives only the
lower bound `(n + 1)² ≤ dim`; irreducibility gives equality. Without irreducibility equality
fails: two copies of one Bohr level form a Pauli system of dimension `2 (n + 1)²` (the test
file checks that such a doubled system is not irreducible).

Proof sketch: if both `J₊` and `J₋` have nonzero `z` components they are commuting
`sl₂`-triples; a common primitive vector of weights `n₁`, `n₂` exists, the equal Casimirs give
`n₁ = n₂ = n`, and the lowering grid of `(n + 1)²` vectors is linearly independent. Its span
is invariant under both triples, hence under `L = ℏ (J₊ + J₋)` and `A = ℏ κ (J₊ - J₋)`, so it
is the whole space. If a `z` component vanishes, the common Casimir is zero, `E` is the
ground level and a nonzero vector annihilated by `L` and `A` spans the whole space.

Not covered: that the actual hydrogen operators (the Physlib regularized `L`, `A`, `H` at
`ε → 0`) form a Pauli system on a space of bound states, and that each hydrogen bound-state
eigenspace is irreducible. These are the remaining parts of AM-03.

Catalogue id: AM-62 (extension of AM-03). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Hy : HydrogenAtom 3}

/-- A Pauli system is irreducible when the only subspaces invariant under every component of
the angular momentum `L` and of the Runge–Lenz vector `A` are `⊥` and `⊤`. -/
def PauliIrreducible (P : PauliSystem V Hy) : Prop :=
  ∀ W : Submodule ℂ V, (∀ i, ∀ v ∈ W, P.L i v ∈ W) → (∀ i, ∀ v ∈ W, P.A i v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- `L = ℏ (J(κ) + J(-κ))`. -/
private lemma L_eq_J_add (P : PauliSystem V Hy) (κ : ℂ) (i : Fin 3) :
    P.L i = ((ℏ : ℝ) : ℂ) • (P.J κ i + P.J (-κ) i) := by
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ℏ_pos.ne'
  simp only [PauliSystem.J, inv_neg, neg_smul]
  match_scalars <;> field_simp <;> ring

/-- `A = ℏ κ (J(κ) - J(-κ))` for `κ ≠ 0`. -/
private lemma A_eq_J_sub (P : PauliSystem V Hy) {κ : ℂ} (hκ : κ ≠ 0) (i : Fin 3) :
    P.A i = (((ℏ : ℝ) : ℂ) * κ) • (P.J κ i - P.J (-κ) i) := by
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ℏ_pos.ne'
  simp only [PauliSystem.J, inv_neg, neg_smul]
  match_scalars <;> field_simp <;> ring

/-- `Jx = (J₊ + J₋) / 2` applied to a vector. -/
private lemma Jx_apply (ρ : Sl2.AngularMomentumRepresentation V) (v : V) :
    ρ.Jx v = (2 : ℂ)⁻¹ • (ρ.Jp v + ρ.Jm v) := by
  simp only [Sl2.AngularMomentumRepresentation.Jp, Sl2.AngularMomentumRepresentation.Jm,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- `Jy = -i (J₊ - J₋) / 2` applied to a vector. -/
private lemma Jy_apply (ρ : Sl2.AngularMomentumRepresentation V) (v : V) :
    ρ.Jy v = (-Complex.I / 2) • (ρ.Jp v - ρ.Jm v) := by
  simp only [Sl2.AngularMomentumRepresentation.Jp, Sl2.AngularMomentumRepresentation.Jm,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [add_sub_sub_cancel, ← two_smul ℂ (Complex.I • ρ.Jy v), smul_smul, smul_smul]
  have h : -Complex.I / 2 * 2 * Complex.I = 1 := by
    rw [show -Complex.I / 2 * 2 * Complex.I = -(Complex.I * Complex.I) by ring,
      Complex.I_mul_I, neg_neg]
  rw [h, one_smul]

/-- A subspace invariant under `2Jz`, `J₊` and `J₋` is invariant under `Jx`, `Jy` and `Jz`. -/
private lemma xyz_mem (ρ : Sl2.AngularMomentumRepresentation V) (W : Submodule ℂ V)
    (hh : ∀ v ∈ W, ((2 : ℂ) • ρ.Jz) v ∈ W) (he : ∀ v ∈ W, ρ.Jp v ∈ W)
    (hf : ∀ v ∈ W, ρ.Jm v ∈ W) :
    (∀ v ∈ W, ρ.Jx v ∈ W) ∧ (∀ v ∈ W, ρ.Jy v ∈ W) ∧ (∀ v ∈ W, ρ.Jz v ∈ W) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [Jx_apply]
    exact W.smul_mem _ (W.add_mem (he v hv) (hf v hv))
  · rw [Jy_apply]
    exact W.smul_mem _ (W.sub_mem (he v hv) (hf v hv))
  · have h2 := W.smul_mem (2 : ℂ)⁻¹ (hh v hv)
    rwa [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2

/-- A subspace invariant under the six operators of the two triples is invariant under
`L` and `A`. -/
private lemma LA_mem_of_six (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0)
    (hH : P.H = (E : ℂ) • 1) (W : Submodule ℂ V)
    (hW : ∀ x ∈ ({(2 : ℂ) • (P.plusRep hE hH).Jz, (P.plusRep hE hH).Jp,
        (P.plusRep hE hH).Jm, (2 : ℂ) • (P.minusRep hE hH).Jz, (P.minusRep hE hH).Jp,
        (P.minusRep hE hH).Jm} : Set (Module.End ℂ V)), ∀ v ∈ W, x v ∈ W) :
    (∀ i, ∀ v ∈ W, P.L i v ∈ W) ∧ (∀ i, ∀ v ∈ W, P.A i v ∈ W) := by
  obtain ⟨px, py, pz⟩ := xyz_mem (P.plusRep hE hH) W (hW _ (by simp)) (hW _ (by simp))
    (hW _ (by simp))
  obtain ⟨mx, my, mz⟩ := xyz_mem (P.minusRep hE hH) W (hW _ (by simp)) (hW _ (by simp))
    (hW _ (by simp))
  have hJ : ∀ i, (∀ v ∈ W, P.J (PauliSystem.kappa Hy E) i v ∈ W) ∧
      (∀ v ∈ W, P.J (-PauliSystem.kappa Hy E) i v ∈ W) := by
    intro i
    fin_cases i
    exacts [⟨px, mx⟩, ⟨py, my⟩, ⟨pz, mz⟩]
  refine ⟨fun i v hv => ?_, fun i v hv => ?_⟩
  · rw [L_eq_J_add P (PauliSystem.kappa Hy E) i, LinearMap.smul_apply, LinearMap.add_apply]
    exact W.smul_mem _ (W.add_mem ((hJ i).1 v hv) ((hJ i).2 v hv))
  · rw [A_eq_J_sub P (PauliSystem.kappa_ne_zero hE) i, LinearMap.smul_apply,
      LinearMap.sub_apply]
    exact W.smul_mem _ (W.sub_mem ((hJ i).1 v hv) ((hJ i).2 v hv))

/-- A vector annihilated by all components of `J₊` and `J₋` is annihilated by `L` and `A`. -/
private lemma LA_apply_eq_zero (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0)
    (hH : P.H = (E : ℂ) • 1) {v : V}
    (hp : (P.plusRep hE hH).Jx v = 0 ∧ (P.plusRep hE hH).Jy v = 0 ∧
      (P.plusRep hE hH).Jz v = 0)
    (hm : (P.minusRep hE hH).Jx v = 0 ∧ (P.minusRep hE hH).Jy v = 0 ∧
      (P.minusRep hE hH).Jz v = 0) :
    ∀ i, P.L i v = 0 ∧ P.A i v = 0 := by
  have hJ : ∀ i, P.J (PauliSystem.kappa Hy E) i v = 0 ∧
      P.J (-PauliSystem.kappa Hy E) i v = 0 := by
    intro i
    fin_cases i
    exacts [⟨hp.1, hm.1⟩, ⟨hp.2.1, hm.2.1⟩, ⟨hp.2.2, hm.2.2⟩]
  intro i
  refine ⟨?_, ?_⟩
  · rw [L_eq_J_add P (PauliSystem.kappa Hy E) i, LinearMap.smul_apply, LinearMap.add_apply,
      (hJ i).1, (hJ i).2, add_zero, smul_zero]
  · rw [A_eq_J_sub P (PauliSystem.kappa_ne_zero hE) i, LinearMap.smul_apply,
      LinearMap.sub_apply, (hJ i).1, (hJ i).2, sub_zero, smul_zero]

/-- An angular momentum representation with `Jz = 0` vanishes. -/
private lemma apply_eq_zero_of_Jz_eq_zero (ρ : Sl2.AngularMomentumRepresentation V)
    (hz : ρ.Jz = 0) (v : V) : ρ.Jx v = 0 ∧ ρ.Jy v = 0 ∧ ρ.Jz v = 0 := by
  have hy : ρ.Jy = 0 := by
    have h := ρ.comm_zx
    rw [hz, zero_lie] at h
    exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  have hx : ρ.Jx = 0 := by
    have h := ρ.comm_yz
    rw [hz, lie_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  simp [hx, hy, hz]

/-- On a finite-dimensional space, a representation with `Jz ≠ 0` and vanishing Casimir has
a nonzero vector annihilated by all its components. -/
private lemma exists_killed_of_Jsq_eq_zero [FiniteDimensional ℂ V]
    (ρ : Sl2.AngularMomentumRepresentation V) (hz : ρ.Jz ≠ 0) (hsq : ρ.Jsq = 0) :
    ∃ v : V, v ≠ 0 ∧ ρ.Jx v = 0 ∧ ρ.Jy v = 0 ∧ ρ.Jz v = 0 := by
  have := ρ.nontrivial_of_Jz_ne_zero hz
  obtain ⟨μ, v, hv, Pv⟩ := (ρ.isSl2Triple hz).exists_hasPrimitiveVectorWith (R := ℂ) (M := V)
  obtain ⟨n, rfl⟩ := Pv.exists_nat
  have h := ρ.Jsq_on_primitive hz Pv
  rw [hsq, LinearMap.zero_apply] at h
  have hc : (n : ℂ) / 2 * ((n : ℂ) / 2 + 1) = 0 := by
    by_contra hne
    exact hv ((smul_eq_zero.mp h.symm).resolve_left hne)
  have hn : n = 0 := by
    have h4 : (n : ℂ) * ((n : ℂ) + 2) = 0 := by linear_combination 4 * hc
    rcases mul_eq_zero.mp h4 with h0 | h2
    · exact_mod_cast h0
    · exfalso
      have : ((n + 2 : ℕ) : ℂ) = 0 := by push_cast; exact h2
      exact absurd (Nat.cast_eq_zero.mp this) (by omega)
  subst hn
  have hzv := ρ.Jz_on_primitive hz Pv
  have hpv : ρ.Jp v = 0 := Sl2.prim_e Pv
  have hmv : ρ.Jm v = 0 := by simpa using Sl2.prim_f_pow_zero Pv
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [Jx_apply, hpv, hmv, add_zero, smul_zero]
  · rw [Jy_apply, hpv, hmv, sub_zero, smul_zero]
  · rw [hzv]
    simp

/-- **Exact Pauli degeneracy.** On a nonzero finite-dimensional space on which `H = E < 0`,
an irreducible Pauli system has `E` equal to a Bohr level `E = -m k² / (2 ℏ² (n + 1)²)` and
dimension exactly `(n + 1)²`. -/
theorem pauli_irreducible_finrank_eq [FiniteDimensional ℂ V] [Nontrivial V]
    (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0) (hH : P.H = (E : ℂ) • 1)
    (hIrr : PauliIrreducible P) :
    ∃ n : ℕ, E = Hy.energyLevel n ∧ Module.finrank ℂ V = (n + 1) ^ 2 := by
  set c : ℂ := (2 * ((ℏ : ℝ) : ℂ))⁻¹ ^ 2 *
    (-((ℏ : ℝ) : ℂ) ^ 2 - Hy.m * Hy.k ^ 2 / (2 * E)) with hc_def
  have hone : (1 : Module.End ℂ V) ≠ 0 := one_ne_zero
  -- The degenerate case: zero Casimir and a vector killed by `L` and `A`.
  have hground : c = 0 → (∃ v : V, v ≠ 0 ∧ ∀ i, P.L i v = 0 ∧ P.A i v = 0) →
      ∃ n : ℕ, E = Hy.energyLevel n ∧ Module.finrank ℂ V = (n + 1) ^ 2 := by
    rintro hc ⟨v, hv, hLA⟩
    refine ⟨0, PauliSystem.eq_energyLevel_of_casimir hE (by rw [← hc_def, hc]; simp), ?_⟩
    have hspan : ∀ T : Module.End ℂ V, T v = 0 →
        ∀ w ∈ Submodule.span ℂ {v}, T w ∈ Submodule.span ℂ {v} := by
      intro T hT w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, hT, smul_zero]
      exact Submodule.zero_mem _
    rcases hIrr (Submodule.span ℂ {v}) (fun i => hspan _ (hLA i).1)
        (fun i => hspan _ (hLA i).2) with hbot | htop
    · exact absurd (Submodule.span_singleton_eq_bot.mp hbot) hv
    · have h1 := finrank_span_singleton (K := ℂ) hv
      rw [htop, finrank_top] at h1
      rw [h1]
      norm_num
  have hsq_p : (P.plusRep hE hH).Jsq = c • 1 := P.plusRep_Jsq hE hH
  have hsq_m : (P.minusRep hE hH).Jsq = c • 1 := P.minusRep_Jsq hE hH
  by_cases hzp : (P.plusRep hE hH).Jz = 0
  · have hc : c = 0 := by
      have h := (P.plusRep hE hH).Jsq_eq_zero_of_Jz_eq_zero hzp
      rw [hsq_p] at h
      exact (smul_eq_zero.mp h).resolve_right hone
    have hp := apply_eq_zero_of_Jz_eq_zero (P.plusRep hE hH) hzp
    by_cases hzm : (P.minusRep hE hH).Jz = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hground hc ⟨v, hv, LA_apply_eq_zero P hE hH (hp v)
        (apply_eq_zero_of_Jz_eq_zero (P.minusRep hE hH) hzm v)⟩
    · obtain ⟨v, hv, hm⟩ := exists_killed_of_Jsq_eq_zero (P.minusRep hE hH) hzm
        (by rw [hsq_m, hc, zero_smul])
      exact hground hc ⟨v, hv, LA_apply_eq_zero P hE hH (hp v) hm⟩
  by_cases hzm : (P.minusRep hE hH).Jz = 0
  · have hc : c = 0 := by
      have h := (P.minusRep hE hH).Jsq_eq_zero_of_Jz_eq_zero hzm
      rw [hsq_m] at h
      exact (smul_eq_zero.mp h).resolve_right hone
    obtain ⟨v, hv, hp⟩ := exists_killed_of_Jsq_eq_zero (P.plusRep hE hH) hzp
      (by rw [hsq_p, hc, zero_smul])
    exact hground hc ⟨v, hv, LA_apply_eq_zero P hE hH hp
      (apply_eq_zero_of_Jz_eq_zero (P.minusRep hE hH) hzm v)⟩
  -- The nondegenerate case: a joint primitive vector and its lowering grid.
  have hcomm := P.plusRep_comm_minusRep hE hH
  obtain ⟨n1, n2, m0, hm0, P1, P2⟩ := Sl2.exists_joint_primitive
    ((P.plusRep hE hH).isSl2Triple hzp) ((P.minusRep hE hH).isSl2Triple hzm) hcomm
  have h1 := (P.plusRep hE hH).Jsq_on_primitive hzp P1
  have h2 := (P.minusRep hE hH).Jsq_on_primitive hzm P2
  rw [hsq_p, LinearMap.smul_apply, one_apply_eq_self] at h1
  rw [hsq_m, LinearMap.smul_apply, one_apply_eq_self] at h2
  have hc1 := smul_left_injective ℂ hm0 h1
  have hc2 := smul_left_injective ℂ hm0 h2
  have hn : n1 = n2 := by
    have h : ((n1 : ℂ) + 1) ^ 2 = ((n2 : ℂ) + 1) ^ 2 := by
      linear_combination 4 * (hc1.symm.trans hc2)
    have h' : (n1 + 1) ^ 2 = (n2 + 1) ^ 2 := by exact_mod_cast h
    have := Nat.pow_left_injective two_ne_zero h'
    omega
  subst hn
  refine ⟨n1, PauliSystem.eq_energyLevel_of_casimir hE hc1, ?_⟩
  have hc' := Sl2.commute_of_hcomm hcomm
  have hJirr : Sl2.JointlyIrreducible ((2 : ℂ) • (P.plusRep hE hH).Jz) (P.plusRep hE hH).Jp
      (P.plusRep hE hH).Jm ((2 : ℂ) • (P.minusRep hE hH).Jz) (P.minusRep hE hH).Jp
      (P.minusRep hE hH).Jm := by
    intro W hW
    obtain ⟨hL, hA⟩ := LA_mem_of_six P hE hH W hW
    exact hIrr W hL hA
  have hli := Sl2.grid_linearIndependent P1 P2 hc'
  have hsp := Sl2.top_le_span_gridFun P1 P2 hc' hJirr
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)]
  simp [Fintype.card_prod, Fintype.card_fin, sq]

/-- **Exact Pauli degeneracy on an eigenspace.** If the eigenspace of `H` at `E < 0` is nonzero
and finite-dimensional and the restricted Pauli system is irreducible, then `E` is a Bohr level
`E = -m k² / (2 ℏ² (n + 1)²)` and the eigenspace has dimension exactly `(n + 1)²`. -/
theorem pauli_eigenspace_irreducible_finrank_eq (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0)
    [FiniteDimensional ℂ (P.H.eigenspace (E : ℂ))] (hne : P.H.eigenspace (E : ℂ) ≠ ⊥)
    (hIrr : PauliIrreducible (P.restrictEigenspace (E : ℂ))) :
    ∃ n : ℕ, E = Hy.energyLevel n ∧
      Module.finrank ℂ (P.H.eigenspace (E : ℂ)) = (n + 1) ^ 2 := by
  have : Nontrivial (P.H.eigenspace (E : ℂ)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine pauli_irreducible_finrank_eq (P.restrictEigenspace (E : ℂ)) hE ?_ hIrr
  ext x
  exact Module.End.mem_eigenspace_iff.mp x.2

end Coelestis.AMOPhysics
