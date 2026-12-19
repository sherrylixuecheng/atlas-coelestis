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

Catalogue id: QM-27 (proposed).
-/

namespace Coelestis.QuantumFoundations

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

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
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFoundations
