import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Phillips–Kleinman pseudopotential with finitely many core states

**Theory.** Phillips and Kleinman replace the valence problem `H ψ = E ψ`, `ψ ⊥ cores`, by an
eigenproblem for the pseudo-Hamiltonian

  `H_PK(E) = H + V_PK(E)`,  `V_PK(E) = Σ_i (E − E_i) |c_i⟩⟨c_i|`,

whose eigenvectors (pseudo-wavefunctions) need not be orthogonal to the core states. The
repulsive term `Σ_i E |c_i⟩⟨c_i|` cancels the core part of `H`.

**Setting.** A complex inner-product space `V`, a linear operator `H : V →ₗ[ℂ] V`, finitely many
core states `core : ι → V` (`ι` a `Fintype`) with real core energies `Ecore : ι → ℝ`, and a real
trial energy `E`. `V_PK(E)` is built from Mathlib's `InnerProductSpace.rankOne`. The core
projection is `corePart φ = Σ_i ⟪c_i, φ⟫ c_i` and the valence part is
`valencePart φ = φ − corePart φ`. Finite dimension of `V` is not needed by any proof below, so
it is not assumed; the intended setting is a finite basis.

**Assumptions, all explicit hypotheses.**
* `hCore : ∀ i, H (core i) = Ecore i • core i` (core states are eigenvectors of `H`);
* `hOrtho : Orthonormal ℂ core` where orthogonality is used;
* `hHerm : H.IsSymmetric` and `hNotCore : ∀ i, E ≠ Ecore i` only in
  `pk_valence_iff_of_symmetric`.

**Results.**
* (a) `pk_cancellation` (needs only `hCore`): `H_PK(E) φ = H (valencePart φ) + E • corePart φ`,
  i.e. `H_PK(E) = H (1 − P) + E P` with `P` the core projection.
* (b) `pk_core`: every core state is an eigenvector of `H_PK(E)` with eigenvalue `E`.
* (c) `pk_valencePart_eigen` (needs only `hCore`): if `H_PK(E) φ = E φ` then
  `H ψ = E ψ` for `ψ = valencePart φ`; `inner_core_valencePart`: `ψ ⊥ c_i` (orthonormality).
* (d) `pk_valence_iff`: `E` has an eigenvector of `H` that is nonzero and orthogonal to every core
  state iff `H_PK(E)` has an eigenvector with eigenvalue `E` and nonzero valence part. The valence
  condition cannot be dropped on either side: by (b), `E` is an eigenvalue of `H_PK(E)` for every
  `E` once there is a core state, and for `E = E_i` the core state itself is an `H`-eigenvector.
  `pk_valence_iff_of_symmetric`: for symmetric `H` and `E` different from every `E_i`, the
  orthogonality on the left is automatic.
* (e) `pk_add_core_combination`: if `φ` solves the PK problem then so does
  `φ + Σ_i a_i c_i` for every `a`, with the same valence part (non-uniqueness of the
  pseudo-wavefunction); `pk_pseudo_of_valence`: every valence eigenvector `ψ` gives the PK
  solutions `ψ + Σ_i a_i c_i`, all with valence part `ψ`.

**Proof sketch.** Expand `V_PK(E) φ = Σ_i (E − E_i) ⟪c_i, φ⟫ c_i` and use `H c_i = E_i c_i` to get
(a). Orthonormality gives `corePart c_j = c_j`, hence (b), and `⟪c_j, corePart φ⟫ = ⟪c_j, φ⟫`.
Subtracting `E • corePart φ` from (a) gives (c); (d) and (e) follow by linearity. For the
symmetric case, `(E − E_i) ⟪c_i, ψ⟫ = 0` from `⟪H c_i, ψ⟫ = ⟪c_i, H ψ⟫` and `E_i ∈ ℝ`.

**Not covered.** The "smoothness" (fewer nodes, slower variation) of the pseudo-wavefunction
has no finite-dimensional meaning and is not covered; neither is any choice of the coefficients
`a_i` that minimises a kinetic or smoothness functional. `V_PK(E)` depends on the trial energy
`E` and is non-local; it is not a fixed Hermitian pseudopotential in general (the PK problem is
an energy-dependent, self-consistent condition `E` = eigenvalue), and no energy-independent,
norm-conserving or transferable pseudopotential (Austin–Heine–Sham generalised forms,
Hamann–Schlüter–Chiang, Kleinman–Bylander, ultrasoft or PAW) is treated. Continuum and
infinite-dimensional operator domains are not treated.

Sources to be checked: Phillips and Kleinman (1959), Phys. Rev.; Austin, Heine and Sham (1962).

Catalogue id: BS-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- Core part `Σ_i ⟪c_i, φ⟫ c_i` of a state. -/
noncomputable def corePart (core : ι → V) (φ : V) : V :=
  ∑ i, ⟪core i, φ⟫_ℂ • core i

/-- Valence part `φ − Σ_i ⟪c_i, φ⟫ c_i` of a state. -/
noncomputable def valencePart (core : ι → V) (φ : V) : V :=
  φ - corePart core φ

/-- Phillips–Kleinman operator `V_PK(E) = Σ_i (E − E_i) |c_i⟩⟨c_i|`. -/
noncomputable def pkPotential (core : ι → V) (Ecore : ι → ℝ) (E : ℝ) : V →ₗ[ℂ] V :=
  ∑ i, ((E : ℂ) - (Ecore i : ℂ)) •
    ((InnerProductSpace.rankOne ℂ (core i) (core i) : V →L[ℂ] V) : V →ₗ[ℂ] V)

/-- Phillips–Kleinman pseudo-Hamiltonian `H_PK(E) = H + V_PK(E)`. -/
noncomputable def pkHamiltonian (H : V →ₗ[ℂ] V) (core : ι → V) (Ecore : ι → ℝ) (E : ℝ) :
    V →ₗ[ℂ] V :=
  H + pkPotential core Ecore E

variable {H : V →ₗ[ℂ] V} {core : ι → V} {Ecore : ι → ℝ}

theorem pkPotential_apply (E : ℝ) (φ : V) :
    pkPotential core Ecore E φ = ∑ i, ((E : ℂ) - (Ecore i : ℂ)) • (⟪core i, φ⟫_ℂ • core i) := by
  rw [pkPotential, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]

theorem corePart_add (x y : V) :
    corePart core (x + y) = corePart core x + corePart core y := by
  simp only [corePart, inner_add_right, add_smul, Finset.sum_add_distrib]

theorem corePart_core (hOrtho : Orthonormal ℂ core) (j : ι) :
    corePart core (core j) = core j := by
  classical
  simp [corePart, orthonormal_iff_ite.mp hOrtho]

theorem corePart_sum_core (hOrtho : Orthonormal ℂ core) (a : ι → ℂ) :
    corePart core (∑ i, a i • core i) = ∑ i, a i • core i := by
  unfold corePart
  exact Finset.sum_congr rfl fun i _ => by rw [hOrtho.inner_right_fintype]

theorem inner_core_corePart (hOrtho : Orthonormal ℂ core) (φ : V) (j : ι) :
    ⟪core j, corePart core φ⟫_ℂ = ⟪core j, φ⟫_ℂ :=
  hOrtho.inner_right_fintype (fun i => ⟪core i, φ⟫_ℂ) j

/-- (c, orthogonality) The valence part is orthogonal to every core state. -/
theorem inner_core_valencePart (hOrtho : Orthonormal ℂ core) (φ : V) (j : ι) :
    ⟪core j, valencePart core φ⟫_ℂ = 0 := by
  rw [valencePart, inner_sub_right, inner_core_corePart hOrtho, sub_self]

theorem corePart_of_perp {ψ : V} (hPerp : ∀ i, ⟪core i, ψ⟫_ℂ = 0) : corePart core ψ = 0 := by
  simp [corePart, hPerp]

theorem valencePart_of_perp {ψ : V} (hPerp : ∀ i, ⟪core i, ψ⟫_ℂ = 0) :
    valencePart core ψ = ψ := by
  rw [valencePart, corePart_of_perp hPerp, sub_zero]

/-- (a) Cancellation identity: `H_PK(E) φ = H (φ − Pφ) + E Pφ` with `P` the core projection. -/
theorem pk_cancellation (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) (E : ℝ) (φ : V) :
    pkHamiltonian H core Ecore E φ = H (valencePart core φ) + (E : ℂ) • corePart core φ := by
  have hH : H (corePart core φ) = ∑ i, ⟪core i, φ⟫_ℂ • ((Ecore i : ℂ) • core i) := by
    simp only [corePart, map_sum, map_smul, hCore]
  have hE : (E : ℂ) • corePart core φ = ∑ i, (E : ℂ) • (⟪core i, φ⟫_ℂ • core i) := by
    rw [corePart, Finset.smul_sum]
  have hSum : ∑ i, ((E : ℂ) - (Ecore i : ℂ)) • (⟪core i, φ⟫_ℂ • core i)
      = ∑ i, (E : ℂ) • (⟪core i, φ⟫_ℂ • core i)
        - ∑ i, ⟪core i, φ⟫_ℂ • ((Ecore i : ℂ) • core i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, smul_comm (Ecore i : ℂ) (⟪core i, φ⟫_ℂ) (core i)]
  rw [pkHamiltonian, LinearMap.add_apply, pkPotential_apply, hSum, valencePart, map_sub, hH, hE]
  abel

/-- (b) Each core state is an eigenvector of `H_PK(E)` with eigenvalue `E`. -/
theorem pk_core (hOrtho : Orthonormal ℂ core)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) (E : ℝ) (j : ι) :
    pkHamiltonian H core Ecore E (core j) = (E : ℂ) • core j := by
  rw [pk_cancellation hCore, valencePart, corePart_core hOrtho, sub_self, map_zero, zero_add]

/-- (c) The valence part of a PK eigenvector is an eigenvector of `H` with the same energy. -/
theorem pk_valencePart_eigen (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ}
    {φ : V} (hEig : pkHamiltonian H core Ecore E φ = (E : ℂ) • φ) :
    H (valencePart core φ) = (E : ℂ) • valencePart core φ := by
  have hC := pk_cancellation hCore E φ
  rw [hEig] at hC
  calc H (valencePart core φ) = (E : ℂ) • φ - (E : ℂ) • corePart core φ := by
        rw [hC, add_sub_cancel_right]
    _ = (E : ℂ) • valencePart core φ := by rw [← smul_sub, valencePart]

/-- A valence eigenvector of `H` is itself a PK eigenvector. -/
theorem pk_eigen_of_valence (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ}
    {ψ : V} (hEig : H ψ = (E : ℂ) • ψ) (hPerp : ∀ i, ⟪core i, ψ⟫_ℂ = 0) :
    pkHamiltonian H core Ecore E ψ = (E : ℂ) • ψ := by
  rw [pk_cancellation hCore, valencePart_of_perp hPerp, corePart_of_perp hPerp, smul_zero,
    add_zero, hEig]

/-- (d) Valence eigenvalue correspondence. -/
theorem pk_valence_iff (hOrtho : Orthonormal ℂ core)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) (E : ℝ) :
    (∃ ψ : V, ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ ∧ ∀ i, ⟪core i, ψ⟫_ℂ = 0) ↔
      ∃ φ : V, pkHamiltonian H core Ecore E φ = (E : ℂ) • φ ∧ valencePart core φ ≠ 0 := by
  constructor
  · rintro ⟨ψ, hne, hEig, hPerp⟩
    exact ⟨ψ, pk_eigen_of_valence hCore hEig hPerp, by rw [valencePart_of_perp hPerp]; exact hne⟩
  · rintro ⟨φ, hEig, hne⟩
    exact ⟨valencePart core φ, hne, pk_valencePart_eigen hCore hEig,
      inner_core_valencePart hOrtho φ⟩

/-- For symmetric `H`, an eigenvector with energy different from every core energy is
orthogonal to every core state. -/
theorem inner_core_eq_zero_of_eigen (hHerm : H.IsSymmetric)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ} {ψ : V}
    (hEig : H ψ = (E : ℂ) • ψ) (hNotCore : ∀ i, E ≠ Ecore i) (i : ι) :
    ⟪core i, ψ⟫_ℂ = 0 := by
  have h := hHerm (core i) ψ
  rw [hCore, hEig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hne : (E : ℂ) - (Ecore i : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hNotCore i
  have h2 : ((E : ℂ) - (Ecore i : ℂ)) * ⟪core i, ψ⟫_ℂ = 0 := by
    rw [sub_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left hne

/-- (d, symmetric form) For symmetric `H` and `E` different from every core energy, `E` is an
eigenvalue of `H` iff `H_PK(E)` has an eigenvector with eigenvalue `E` and nonzero valence
part. -/
theorem pk_valence_iff_of_symmetric (hHerm : H.IsSymmetric) (hOrtho : Orthonormal ℂ core)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ} (hNotCore : ∀ i, E ≠ Ecore i) :
    (∃ ψ : V, ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ) ↔
      ∃ φ : V, pkHamiltonian H core Ecore E φ = (E : ℂ) • φ ∧ valencePart core φ ≠ 0 := by
  rw [← pk_valence_iff hOrtho hCore E]
  constructor
  · rintro ⟨ψ, hne, hEig⟩
    exact ⟨ψ, hne, hEig, inner_core_eq_zero_of_eigen hHerm hCore hEig hNotCore⟩
  · rintro ⟨ψ, hne, hEig, _⟩
    exact ⟨ψ, hne, hEig⟩

/-- (e) Non-uniqueness: adding any combination of core states to a PK solution gives another
PK solution with the same valence part. -/
theorem pk_add_core_combination (hOrtho : Orthonormal ℂ core)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ} {φ : V}
    (hEig : pkHamiltonian H core Ecore E φ = (E : ℂ) • φ) (a : ι → ℂ) :
    pkHamiltonian H core Ecore E (φ + ∑ i, a i • core i) = (E : ℂ) • (φ + ∑ i, a i • core i) ∧
      valencePart core (φ + ∑ i, a i • core i) = valencePart core φ := by
  constructor
  · rw [map_add, hEig, map_sum, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, pk_core hOrtho hCore E i, smul_comm]
  · unfold valencePart
    rw [corePart_add, corePart_sum_core hOrtho]
    abel

/-- (e, from the valence side) Every valence eigenvector `ψ` yields the family of PK solutions
`ψ + Σ_i a_i c_i`, all with valence part `ψ`. -/
theorem pk_pseudo_of_valence (hOrtho : Orthonormal ℂ core)
    (hCore : ∀ i, H (core i) = (Ecore i : ℂ) • core i) {E : ℝ} {ψ : V}
    (hEig : H ψ = (E : ℂ) • ψ) (hPerp : ∀ i, ⟪core i, ψ⟫_ℂ = 0) (a : ι → ℂ) :
    pkHamiltonian H core Ecore E (ψ + ∑ i, a i • core i) = (E : ℂ) • (ψ + ∑ i, a i • core i) ∧
      valencePart core (ψ + ∑ i, a i • core i) = ψ := by
  obtain ⟨h1, h2⟩ := pk_add_core_combination hOrtho hCore (pk_eigen_of_valence hCore hEig hPerp) a
  exact ⟨h1, h2.trans (valencePart_of_perp hPerp)⟩

end Coelestis.SolidElectronic
