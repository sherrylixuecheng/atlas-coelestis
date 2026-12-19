import PhyslibAlpha.QuantumMechanics.AngularMomentum.WignerEckartIrreducible

/-!
# QM-27 · Angular-momentum spectrum of a finite-dimensional irreducible su(2) representation

**Theory.** Three operators `J_x, J_y, J_z` obeying `[J_i, J_j] = i ε_ijk J_k` that act
irreducibly on an `N`-dimensional complex space carry spin `j = (N - 1)/2`. The eigenvalues of
`J_z` are exactly `j, j - 1, …, -j`, each with a one-dimensional eigenspace, and the Casimir
`J² = J_x² + J_y² + J_z²` is the scalar `j(j + 1)`. In particular `N = 2j + 1`.

**Setting.** `V` is a nonzero finite-dimensional complex vector space, `N = finrank ℂ V`, and
`J_x, J_y, J_z : Module.End ℂ V` (units `ħ = 1`). The hypotheses are
* `hxy`, `hyz`, `hzx`: `J_x J_y - J_y J_x = i J_z` and cyclic;
* `hIrr`: every subspace invariant under all three operators is `⊥` or `⊤`.
The eigenvalue `j - m` is written `((N : ℂ) - 1)/2 - m` with `m : ℕ`, `m < N`.

**Scope.** The results are algebraic: Hermiticity of the `J_i` with respect to an inner product
is not assumed, because the commutation relations and irreducibility alone fix the spectrum. The
Hermitian case is therefore included. The one-dimensional representation (`j = 0`, all `J_i = 0`)
is included. Not covered: the group (SU(2) or SO(3)) action and rotation matrices, reducible
representations and their multiplicities, the matrix elements of `J_±` in the normalized basis,
and infinite-dimensional or unbounded angular momenta (for example orbital `L` on `L²(ℝ³)`).

**Proof sketch.**
* `J_z = 0`: the relations `[J_y, J_z] = i J_x` and `[J_z, J_x] = i J_y` force `J_x = J_y = 0`,
  so every line is invariant and irreducibility gives `N = 1`, `j = 0`; all three claims are
  then immediate.
* `J_z ≠ 0`: the operators form a Physlib `AngularMomentumRepresentation`, and Physlib's
  `exists_isStandardEquiv` (built on Mathlib's `IsSl2Triple` and primitive-vector theory) gives a
  linear equivalence `ψ : V ≃ V(n)` carrying `2J_z`, `J_+`, `J_-` to the standard operators
  `h`, `e`, `f` of the standard module `V(n) = Fin (n+1) → ℂ`. Hence `N = n + 1`, `j = n/2`, and
  in the coordinates `ψ v k` the operator `J_z` is diagonal with entries `n/2 - k`
  (`standard_model`). Eigenvectors are therefore supported on a single coordinate: the eigenvalues
  are `n/2 - k` and each eigenspace is the line through `ψ⁻¹(e_k)`.
* Casimir: on `v₀ = ψ⁻¹(e_0)`, `J_+ v₀ = 0` (because `e · e_0 = 0`) and `J_z v₀ = (n/2) v₀`, so
  `J² = J_-J_+ + 2J_z + J_z² - J_z` gives `J² v₀ = (n/2)(n/2 + 1) v₀`. Physlib's
  `Jsq_eq_scalar_of_eigenvector` (`J²` commutes with all `J_i`, so its eigenspace is invariant)
  turns this into the operator identity.

Catalogue id: QM-27 (proposed).
-/

namespace Coelestis.QuantumFoundations

open PhyslibAlpha.Sl2

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The Physlib angular-momentum representation with the given components. -/
private def toRep {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy) :
    AngularMomentumRepresentation V where
  Jx := Jx
  Jy := Jy
  Jz := Jz
  comm_xy := by rw [LieRing.of_associative_ring_bracket]; exact hxy
  comm_yz := by rw [LieRing.of_associative_ring_bracket]; exact hyz
  comm_zx := by rw [LieRing.of_associative_ring_bracket]; exact hzx

/-- An abstract representation with the given components and irreducibility transferred. -/
private lemma exists_rep {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ ρ : AngularMomentumRepresentation V,
      ρ.Jx = Jx ∧ ρ.Jy = Jy ∧ ρ.Jz = Jz ∧ ρ.IsIrreducible :=
  ⟨toRep hxy hyz hzx, rfl, rfl, rfl, hIrr⟩

/-- The spin-0 case: `J_z = 0` forces `J_x = J_y = 0` and a one-dimensional space. -/
private lemma zero_case [Nontrivial V] {Jx Jy Jz : Module.End ℂ V}
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hz : Jz = 0) : Module.finrank ℂ V = 1 ∧ Jx = 0 ∧ Jy = 0 := by
  have hy : Jy = 0 := by
    have h := hzx
    rw [hz, zero_mul, mul_zero, sub_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  have hx : Jx = 0 := by
    have h := hyz
    rw [hz, mul_zero, zero_mul, sub_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  refine ⟨?_, hx, hy⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hinv : ∀ A : Module.End ℂ V, A = 0 → ∀ w ∈ (ℂ ∙ v), A w ∈ (ℂ ∙ v) := by
    rintro A rfl w _
    rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _
  rcases hIrr (ℂ ∙ v) (hinv Jx hx) (hinv Jy hy) (hinv Jz hz) with hbot | htop
  · exact absurd (by simpa [hbot] using Submodule.mem_span_singleton_self (R := ℂ) v) hv
  · rw [← finrank_top ℂ V, ← htop, finrank_span_singleton (K := ℂ) hv]

/-- The standard model: for `J_z ≠ 0` there is a linear equivalence `ψ : V ≃ V(n)` with
`finrank V = n + 1`, carrying `J_+` to `e` and diagonalizing `J_z` with entries `n/2 - k`. -/
private lemma standard_model {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hz : Jz ≠ 0) :
    ∃ (n : ℕ) (ψ : V ≃ₗ[ℂ] StandardSl2Module ℂ n),
      Module.finrank ℂ V = n + 1 ∧
      (∀ v, ψ ((Jx + Complex.I • Jy) v) = ρE (ψ v)) ∧
      ∀ (μ : ℂ) (v : V), Jz v = μ • v ↔
        ∀ k : Fin (n + 1), ((n : ℂ) / 2 - ((k : ℕ) : ℂ) - μ) * ψ v k = 0 := by
  obtain ⟨ρ, hρx, hρy, hρz, hρIrr⟩ := exists_rep hxy hyz hzx hIrr
  have hρz0 : ρ.Jz ≠ 0 := by rw [hρz]; exact hz
  obtain ⟨n, ψ, hψ⟩ := ρ.exists_isStandardEquiv hρz0 hρIrr
  have hψz : ∀ v, ψ (((2 : ℂ) • Jz) v) = ρH (ψ v) := by
    rw [← hρz]; exact hψ.map_Jz
  have hψp : ∀ v, ψ ((Jx + Complex.I • Jy) v) = ρE (ψ v) := by
    rw [← hρx, ← hρy]; exact hψ.map_Jp
  have hdim : Module.finrank ℂ V = n + 1 := by
    rw [LinearEquiv.finrank_eq ψ]
    exact Module.finrank_fin_fun ℂ
  have hJz : ∀ (v : V) (k : Fin (n + 1)),
      ψ (Jz v) k = ((n : ℂ) / 2 - ((k : ℕ) : ℂ)) * ψ v k := by
    intro v k
    have h : (2 : ℂ) * ψ (Jz v) k = ((n : ℂ) - 2 * ((k : ℕ) : ℂ)) * ψ v k := by
      have h' := congrFun (hψz v) k
      rw [LinearMap.smul_apply, map_smul] at h'
      exact h'
    linear_combination h / 2
  refine ⟨n, ψ, hdim, hψp, fun μ v => ⟨fun h k => ?_, fun h => ?_⟩⟩
  · have h' : ψ (Jz v) k = ψ (μ • v) k := by rw [h]
    rw [hJz, map_smul] at h'
    have h'' : ((n : ℂ) / 2 - ((k : ℕ) : ℂ)) * ψ v k = μ * ψ v k := h'
    linear_combination h''
  · apply ψ.injective
    funext k
    rw [hJz, map_smul]
    show _ = μ * ψ v k
    linear_combination h k

/-- A standard basis vector of `V(n)` is nonzero. -/
private lemma single_ne_zero_aux {n : ℕ} (k0 : Fin (n + 1)) :
    ((Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) : StandardSl2Module ℂ n) ≠ 0 := by
  intro h
  have h' : (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) k0 = 0 := congrFun h k0
  rw [Pi.single_eq_same] at h'
  exact one_ne_zero h'

/-- In the standard model, `ψ⁻¹(e_k)` is a `J_z` eigenvector with eigenvalue `n/2 - k`. -/
private lemma eigen_single {n : ℕ} {Jz : Module.End ℂ V}
    (ψ : V ≃ₗ[ℂ] StandardSl2Module ℂ n)
    (key : ∀ (μ : ℂ) (v : V), Jz v = μ • v ↔
      ∀ k : Fin (n + 1), ((n : ℂ) / 2 - ((k : ℕ) : ℂ) - μ) * ψ v k = 0)
    (k0 : Fin (n + 1)) :
    Jz (ψ.symm (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ)) =
      ((n : ℂ) / 2 - ((k0 : ℕ) : ℂ)) • ψ.symm (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) := by
  rw [key]
  intro k
  rw [LinearEquiv.apply_symm_apply]
  by_cases hk : k = k0
  · rw [hk]; ring
  · rw [Pi.single_eq_of_ne hk, mul_zero]

/-- **QM-27.1.** The eigenvalues of `J_z` in an irreducible `N`-dimensional angular-momentum
representation are exactly `j - m` for `m = 0, …, N - 1`, where `j = (N - 1)/2`. -/
theorem su2Irrep_jz_hasEigenvalue_iff [Nontrivial V] {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤)
    (μ : ℂ) :
    Module.End.HasEigenvalue Jz μ ↔
      ∃ m : ℕ, m < Module.finrank ℂ V ∧
        μ = ((Module.finrank ℂ V : ℂ) - 1) / 2 - (m : ℂ) := by
  by_cases hz : Jz = 0
  · obtain ⟨h1, -, -⟩ := zero_case hyz hzx hIrr hz
    rw [h1, hz]
    constructor
    · intro hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have h0 : (0 : Module.End ℂ V) v = μ • v := hv.apply_eq_smul
      rw [LinearMap.zero_apply] at h0
      have hμ0 : μ = 0 :=
        (smul_eq_zero.mp h0.symm).resolve_right (Module.End.hasEigenvector_iff.mp hv).2
      exact ⟨0, Nat.one_pos, by rw [hμ0]; simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
      simp
  · obtain ⟨n, ψ, hdim, -, key⟩ := standard_model hxy hyz hzx hIrr hz
    have hj : ((Module.finrank ℂ V : ℂ) - 1) / 2 = (n : ℂ) / 2 := by
      rw [hdim]; push_cast; ring
    rw [hj, hdim]
    constructor
    · intro hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hψv : ψ v ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff ψ).mpr (Module.End.hasEigenvector_iff.mp hv).2
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), ψ v k ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hψv (funext hcon)
      have hc := (mul_eq_zero.mp ((key μ v).mp hv.apply_eq_smul k)).resolve_right hk
      exact ⟨k, k.isLt, by linear_combination -hc⟩
    · rintro ⟨m, hm, rfl⟩
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (eigen_single ψ key ⟨m, hm⟩), ?_⟩
      exact (LinearEquiv.map_ne_zero_iff ψ.symm).mpr (single_ne_zero_aux _)

/-- **QM-27.2.** Every `J_z` eigenvalue `j - m` of an irreducible angular-momentum
representation is simple: its eigenspace is one-dimensional. -/
theorem su2Irrep_jz_eigenspace_finrank [Nontrivial V] {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤)
    (m : ℕ) (hm : m < Module.finrank ℂ V) :
    Module.finrank ℂ
      (Module.End.eigenspace Jz (((Module.finrank ℂ V : ℂ) - 1) / 2 - (m : ℂ))) = 1 := by
  by_cases hz : Jz = 0
  · obtain ⟨h1, -, -⟩ := zero_case hyz hzx hIrr hz
    have hm0 : m = 0 := by omega
    subst hm0
    have htop : Module.End.eigenspace Jz
        (((Module.finrank ℂ V : ℂ) - 1) / 2 - ((0 : ℕ) : ℂ)) = ⊤ := by
      rw [h1, eq_top_iff]
      intro v _
      rw [Module.End.mem_eigenspace_iff, hz]
      simp
    rw [htop, finrank_top, h1]
  · obtain ⟨n, ψ, hdim, -, key⟩ := standard_model hxy hyz hzx hIrr hz
    have hj : ((Module.finrank ℂ V : ℂ) - 1) / 2 = (n : ℂ) / 2 := by
      rw [hdim]; push_cast; ring
    rw [hdim] at hm
    rw [hj]
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin (n + 1), (k0 : ℕ) = m := ⟨⟨m, hm⟩, rfl⟩
    have hu0 : ψ.symm (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff ψ.symm).mpr (single_ne_zero_aux k0)
    have hspan : Module.End.eigenspace Jz ((n : ℂ) / 2 - (m : ℂ)) =
        ℂ ∙ ψ.symm (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) := by
      ext w
      rw [Module.End.mem_eigenspace_iff, key, Submodule.mem_span_singleton]
      constructor
      · intro h
        refine ⟨ψ w k0, ψ.injective ?_⟩
        funext k
        rw [map_smul, LinearEquiv.apply_symm_apply]
        show ψ w k0 * (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) k = ψ w k
        by_cases hk : k = k0
        · rw [hk, Pi.single_eq_same, mul_one]
        · rw [Pi.single_eq_of_ne hk, mul_zero]
          have hkm : (k : ℕ) ≠ m := fun h' => hk (Fin.ext (h'.trans hk0.symm))
          have hc : ((n : ℂ) / 2 - ((k : ℕ) : ℂ) - ((n : ℂ) / 2 - (m : ℂ))) ≠ 0 := by
            intro h0
            apply hkm
            exact_mod_cast (by linear_combination -h0 : ((k : ℕ) : ℂ) = (m : ℂ))
          exact ((mul_eq_zero.mp (h k)).resolve_left hc).symm
      · rintro ⟨a, rfl⟩ k
        rw [map_smul, LinearEquiv.apply_symm_apply]
        show _ * (a * (Pi.single k0 (1 : ℂ) : Fin (n + 1) → ℂ) k) = 0
        by_cases hk : k = k0
        · rw [hk, hk0]; ring
        · rw [Pi.single_eq_of_ne hk, mul_zero, mul_zero]
    rw [hspan, finrank_span_singleton hu0]

/-- **QM-27.3.** On an irreducible `N`-dimensional angular-momentum representation the Casimir
`J_x² + J_y² + J_z²` is `j(j + 1)` times the identity, `j = (N - 1)/2`. -/
theorem su2Irrep_casimir [Nontrivial V] {Jx Jy Jz : Module.End ℂ V}
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz)
    (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (hIrr : ∀ W : Submodule ℂ V, (∀ v ∈ W, Jx v ∈ W) → (∀ v ∈ W, Jy v ∈ W) →
      (∀ v ∈ W, Jz v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Jx * Jx + Jy * Jy + Jz * Jz =
      ((((Module.finrank ℂ V : ℂ) - 1) / 2) * (((Module.finrank ℂ V : ℂ) - 1) / 2 + 1)) •
        (1 : Module.End ℂ V) := by
  by_cases hz : Jz = 0
  · obtain ⟨h1, hx, hy⟩ := zero_case hyz hzx hIrr hz
    rw [hx, hy, hz, h1]
    simp
  · obtain ⟨n, ψ, hdim, hp, key⟩ := standard_model hxy hyz hzx hIrr hz
    have hj : ((Module.finrank ℂ V : ℂ) - 1) / 2 = (n : ℂ) / 2 := by
      rw [hdim]; push_cast; ring
    rw [hj]
    obtain ⟨ρ, hρx, hρy, hρz, hρIrr⟩ := exists_rep hxy hyz hzx hIrr
    obtain ⟨s, hs⟩ : ∃ s : StandardSl2Module ℂ n,
        s = (Pi.single (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (1 : ℂ) : Fin (n + 1) → ℂ) :=
      ⟨_, rfl⟩
    have hE : (ρE s : StandardSl2Module ℂ n) = 0 := by
      rw [hs]; exact ρE_v_zero
    have hv0 : ψ.symm s ≠ 0 := by
      rw [hs]; exact (LinearEquiv.map_ne_zero_iff ψ.symm).mpr (single_ne_zero_aux _)
    have hz0 : ρ.Jz (ψ.symm s) = ((n : ℂ) / 2) • ψ.symm s := by
      have h0 := eigen_single ψ key (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))
      simp only [Fin.val_mk, Nat.cast_zero, sub_zero] at h0
      rw [hρz, hs]
      exact h0
    have hp0 : ρ.Jp (ψ.symm s) = 0 := by
      have h := hp (ψ.symm s)
      rw [LinearEquiv.apply_symm_apply, hE] at h
      rw [AngularMomentumRepresentation.Jp, hρx, hρy]
      exact (LinearEquiv.map_eq_zero_iff ψ).mp h
    have hJ : ρ.Jsq = ρ.Jm * ρ.Jp + (2 : ℂ) • ρ.Jz + ρ.Jz * ρ.Jz - ρ.Jz := by
      rw [AngularMomentumRepresentation.Jsq, ρ.Jsq_eq_Jp_mul_Jm,
        AngularMomentumRepresentation.mul_eq_of_lie_eq ρ.comm_p_m]
    have hc : ρ.Jsq (ψ.symm s) = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • ψ.symm s := by
      rw [hJ]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, hp0, map_zero, map_smul, hz0, smul_smul]
      module
    have hS := ρ.Jsq_eq_scalar_of_eigenvector hρIrr _ hv0 hc
    rw [← hρx, ← hρy, ← hρz]
    exact hS

end Coelestis.QuantumFoundations
