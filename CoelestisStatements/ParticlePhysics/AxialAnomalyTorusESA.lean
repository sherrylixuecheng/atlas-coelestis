import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2
import CoelestisStatements.AdvancedQuantum.LandauPlanarBasis
import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Essential self-adjointness and `L²` zero modes from an eigenbasis (PP-10)

Theory: a symmetric operator `D` on a pre-Hilbert space `E` may have a Hilbert basis of
eigenvectors in some completion `H ⊇ E`. If so, then:
* `D`, as an unbounded operator on `H` with domain `E`, is essentially self-adjoint;
* the kernel of its closure, the self-adjoint Dirac operator, is exactly `ker D ⊆ E`, provided
  that `ker D` is finite-dimensional.
Applied to the smooth magnetic-torus Dirac operator, the zero modes of the self-adjoint `L²`
operator are the `N` smooth zero modes, all of chirality `+`.

Setting.
* `E` is a complex inner-product space, not necessarily complete. `D : E → E` is linear and
  symmetric.
* `j : E → H` is a linear isometry into a Hilbert space.
* `b` is a Hilbert basis of `H` with `b i = j (u i)`, `D u_i = λᵢ u_i` and `λᵢ ∈ ℝ`.
* The unbounded operator `transportOp D j` acts as `j ∘ D ∘ j⁻¹` on the range of `j`.
Assumptions, all explicit hypotheses: the eigenbasis (`hu`, `heig`) and finite-dimensionality of
`ker D`.

Proof sketch.
* `diagonalOperator b λ`, the operator `b i ↦ λᵢ b i` on the span of `b`, is essentially
  self-adjoint by PhyslibAlpha's eigenbasis criterion (reused from QA-19).
* It lies below `transportOp D j`, which is symmetric. The closure `S̄` of a symmetric extension
  satisfies `T̄ ≤ S̄ ≤ S̄† ≤ T̄† = T̄`, so `S̄ = T̄` is self-adjoint.
* If `T̄x = 0`, then `λᵢ⟪bᵢ, x⟫ = ⟪T̄bᵢ, x⟫ = ⟪bᵢ, T̄x⟫ = 0`, so `x` lies in the closed span of
  the `λ = 0` eigenvectors. These lie in `j(ker D)`, which is finite-dimensional and hence closed.
* Conversely, for `ψ ∈ ker D`, `⟪bᵢ, jψ⟫ = 0` whenever `λᵢ ≠ 0`, by symmetry of `D`. Parseval
  then shows `jψ ∈ dom T̄† = dom T̄` with `T̄(jψ) = 0`.

Not covered: the existence of the eigenbasis for the magnetic-torus Dirac operator, i.e.
completeness of the torus Landau levels in `L²`. That is the hypothesis `hu`/`heig` of
`torus_l2_zero_modes`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Coelestis.AdvancedQuantum (diagonalOperator diagonalOperator_isEssentiallySelfAdjoint
  diagonalOperator_apply_basis)
open LinearPMap ComplexConjugate

noncomputable section

/-! ## The closure of a diagonal operator -/

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Basis vectors lie in the domain of the closure, with eigenvalue `λᵢ`. -/
theorem diagonalClosure_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (i : ι) :
    ∃ h : b i ∈ (diagonalOperator b lam).closure.domain,
      (diagonalOperator b lam).closure ⟨b i, h⟩ = (lam i : ℂ) • b i := by
  sorry

/-- Coefficients of `T̄x`: `⟪bᵢ, T̄x⟫ = λᵢ⟪bᵢ, x⟫`. -/
theorem diagonalClosure_inner_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain) (i : ι) :
    inner ℂ (b i) ((diagonalOperator b lam).closure x) = (lam i : ℂ) * inner ℂ (b i) (x : H) := by
  sorry

/-- A vector with no component along eigenvectors of nonzero eigenvalue is orthogonal to the
range of `T̄`. -/
theorem diagonalClosure_inner_eq_zero (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) {y : H}
    (hy : ∀ i, lam i ≠ 0 → inner ℂ (b i) y = 0)
    (x : (diagonalOperator b lam).closure.domain) :
    inner ℂ y ((diagonalOperator b lam).closure x) = 0 := by
  sorry

/-- Zero modes of `T̄` have no component along eigenvectors of nonzero eigenvalue. -/
theorem diagonalClosure_ker_inner (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain)
    (hx : (diagonalOperator b lam).closure x = 0) (i : ι) (hi : lam i ≠ 0) :
    inner ℂ (b i) (x : H) = 0 := by
  sorry

end Diagonal

/-! ## Transport of an operator on a pre-Hilbert space -/

section Transport

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `j ∘ D ∘ j⁻¹` as an unbounded operator on `H` with domain `range j`. -/
def transportOp (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H) : H →ₗ.[ℂ] H where
  domain := LinearMap.range j.toLinearMap
  toFun := j.toLinearMap ∘ₗ D ∘ₗ
    (LinearEquiv.ofInjective j.toLinearMap j.injective).symm.toLinearMap

theorem transportOp_apply (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H) (a : E) :
    transportOp D j ⟨j a, a, rfl⟩ = j (D a) := by
  sorry

theorem transportOp_apply' (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H)
    (x : (transportOp D j).domain) :
    ∃ a : E, (x : H) = j a ∧ transportOp D j x = j (D a) := by
  sorry

/-- A symmetric `D` transports to a symmetric unbounded operator. -/
theorem transportOp_isSymmetric {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H) :
    (transportOp D j).IsSymmetric := by
  sorry

end Transport

/-! ## Essential self-adjointness and zero modes -/

section Main

variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal operator lies below the transported operator. -/
theorem diagonalOperator_le_transportOp (D : E →ₗ[ℂ] E) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) :
    diagonalOperator b lam ≤ transportOp D j := by
  sorry

/-- **Essential self-adjointness from an eigenbasis.** If a Hilbert basis of `H` consists of
images of eigenvectors of the symmetric operator `D` with real eigenvalues, then `D`, as an
operator on `H` with domain `j(E)`, is essentially self-adjoint, and its closure is the closure of
the diagonal operator. -/
theorem transportOp_closure_eq (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) :
    (transportOp D j).closure = (diagonalOperator b lam).closure ∧
      (transportOp D j).IsEssentiallySelfAdjoint := by
  sorry

/-- **Zero modes of the closure.** Under the hypotheses of `transportOp_closure_eq`, with
`ker D` finite-dimensional, the kernel of the self-adjoint closure is exactly `j(ker D)`. -/
theorem diagonalClosure_ker_eq (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) [FiniteDimensional ℂ (LinearMap.ker D)] :
    (LinearMap.ker (diagonalOperator b lam).closure.toFun).map
        (diagonalOperator b lam).closure.domain.subtype =
      (LinearMap.ker D).map j.toLinearMap := by
  sorry

/-- **Essential self-adjointness and `L²` zero modes** (abstract form). Under an eigenbasis of
`D` in a completion: `D` is essentially self-adjoint on `j(E)`; the kernel of the self-adjoint
closure is `j(ker D)`; and its dimension is `dim ker D`. -/
theorem eigenbasis_esa_zero_modes (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) [FiniteDimensional ℂ (LinearMap.ker D)] :
    (transportOp D j).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp D j).closure.toFun).map
          (transportOp D j).closure.domain.subtype = (LinearMap.ker D).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker D).map j.toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D) := by
  sorry

end Main

/-! ## The magnetic torus -/

section Torus

variable {ι : Type*} {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- **The self-adjoint torus Dirac operator and its zero modes.** On the completion `H` of the
smooth magnetic-torus spinors, assume a Hilbert basis of `H` consisting of smooth eigenspinors
`u i` of `D̸` with real eigenvalues `λᵢ`. Then:
* the smooth Dirac operator is essentially self-adjoint on `H`;
* the kernel of its self-adjoint closure is the image of the smooth kernel;
* that kernel has dimension `N`, where `KLₓL_y = 2πN`, and every zero mode has chirality `+`. -/
theorem torus_l2_zero_modes (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (b : HilbertBasis ι ℂ (UniformSpace.Completion (TorusL2 K Lx Ly)))
    (u : ι → TorusL2 K Lx Ly) (hu : ∀ i, (u i : UniformSpace.Completion (TorusL2 K Lx Ly)) = b i)
    (lam : ι → ℝ) (heig : ∀ i, l2Dirac K Lx Ly (u i) = (lam i : ℂ) • u i) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = ψ := by
  sorry

end Torus

end

end Coelestis.ParticlePhysics

