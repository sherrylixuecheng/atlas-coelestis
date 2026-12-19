import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# CM-48 · Canonical transformations preserve Hamilton's equations (statements)

Theory: a change of phase-space coordinates whose Jacobian is symplectic carries solutions of
Hamilton's equations for `H` to solutions of Hamilton's equations for the transformed Hamiltonian
`K = H ∘ φ⁻¹`. This closes the gap named in the CM-15 note (Mathlib's `Matrix.symplecticGroup`
has no link to Hamilton's equations).

Setting: canonical phase space `ℝ²ⁿ`, modelled as `(n ⊕ n) → ℝ` with `n` a finite index type,
`q = z ∘ Sum.inl`, `p = z ∘ Sum.inr`. Hamilton's equations are `ż = -(J ∇H(z))` with Mathlib's
`J n ℝ = [0, -I; I, 0]`, i.e. `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`. The gradient is built from the Fréchet
derivative (`phaseGrad`), the Jacobian from `LinearMap.toMatrix'` of the Fréchet derivative
(`phaseJacobian`). Symplecticity is Mathlib's `Matrix.symplecticGroup` (`A J Aᵀ = J`).

Assumptions (explicit hypotheses):
* linear case: `A ∈ symplecticGroup n ℝ`; no regularity of `H` needed;
* nonlinear case: `φ` differentiable with symplectic Jacobian everywhere, `K` differentiable,
  `K ∘ φ = H`;
* diffeomorphism form: `φ` an equivalence with `φ` and `φ⁻¹` both C¹, symplectic Jacobian
  everywhere, `H` C¹, and `K = H ∘ φ⁻¹`.

Not covered: the converse (a map preserving the form of Hamilton's equations for every `H` is
symplectic, up to the valence/scale factor), time-dependent canonical transformations and
generating functions, transformations defined only on open subsets, symplectic manifolds, and
preservation of Poisson brackets for nonlinear maps (the linear pairing version is CM-43).

Catalogue id: CM-48 (proposed).
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Phase-space gradient: the `i`-th component is the partial derivative `∂H/∂zᵢ`, the Fréchet
derivative of `H` at `z` applied to the `i`-th standard basis vector. Coordinates are
`z = (q, p)` with `q = z ∘ Sum.inl` and `p = z ∘ Sum.inr`. -/
noncomputable def phaseGrad (H : ((n ⊕ n) → ℝ) → ℝ) (z : (n ⊕ n) → ℝ) : (n ⊕ n) → ℝ :=
  fun i => fderiv ℝ H z (Pi.single i 1)

/-- `z` solves Hamilton's equations for `H` at every time:
`ż = -(J ∇H(z))`. Mathlib's `J n ℝ` is `[0, -I; I, 0]`, so `-J = [0, I; -I, 0]` and the
equation reads `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`. -/
def SolvesCanonicalHamilton (H : ((n ⊕ n) → ℝ) → ℝ) (z : ℝ → (n ⊕ n) → ℝ) : Prop :=
  ∀ t, HasDerivAt z (-(J n ℝ *ᵥ phaseGrad H (z t))) t

/-- Jacobian matrix of a phase-space map `φ` at `z`: entry `(i, j)` is `∂φᵢ/∂zⱼ`. -/
noncomputable def phaseJacobian (φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ) (z : (n ⊕ n) → ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ φ z : ((n ⊕ n) → ℝ) →ₗ[ℝ] (n ⊕ n) → ℝ)

/-- **Linear canonical transformations preserve Hamilton's equations (CM-48.1).**
If `A` is symplectic (`A J Aᵀ = J`) and `z` solves Hamilton's equations for `H`, then
`w = A z` solves Hamilton's equations for the transformed Hamiltonian `K(w) = H(A⁻¹ w)`.
No regularity of `H` is assumed beyond what the solution hypothesis already encodes. -/
theorem solvesCanonicalHamilton_linear_image {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : A ∈ symplecticGroup n ℝ) {H : ((n ⊕ n) → ℝ) → ℝ} {z : ℝ → (n ⊕ n) → ℝ}
    (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton (fun w => H (A⁻¹ *ᵥ w)) (fun t => A *ᵥ z t) :=
  sorry

/-- **Maps with symplectic Jacobian carry Hamiltonian solutions to Hamiltonian solutions
(CM-48.2).** Let `φ` be differentiable with symplectic Jacobian at every point, and let `K` be a
differentiable Hamiltonian with `K ∘ φ = H`. Then the image `φ ∘ z` of every solution `z` of
Hamilton's equations for `H` solves Hamilton's equations for `K`. -/
theorem solvesCanonicalHamilton_image_of_symplectic_jacobian
    {φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ} (hφ : Differentiable ℝ φ)
    (hSympJac : ∀ x, phaseJacobian φ x ∈ symplecticGroup n ℝ)
    {H K : ((n ⊕ n) → ℝ) → ℝ} (hK : Differentiable ℝ K) (hPull : ∀ x, K (φ x) = H x)
    {z : ℝ → (n ⊕ n) → ℝ} (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton K (φ ∘ z) :=
  sorry

/-- **Canonical C¹ diffeomorphisms preserve Hamilton's equations (CM-48.3).**
If `φ` is a C¹ diffeomorphism of `ℝ²ⁿ` (with C¹ inverse) whose Jacobian is symplectic at every
point, and `H` is a C¹ Hamiltonian, then `φ` maps every solution of Hamilton's equations for `H`
to a solution of Hamilton's equations for `K = H ∘ φ⁻¹`. -/
theorem solvesCanonicalHamilton_image_of_symplectic_diffeomorph
    (φ : ((n ⊕ n) → ℝ) ≃ ((n ⊕ n) → ℝ)) (hφ : ContDiff ℝ 1 φ) (hφSymm : ContDiff ℝ 1 φ.symm)
    (hSympJac : ∀ x, phaseJacobian φ x ∈ symplecticGroup n ℝ)
    {H : ((n ⊕ n) → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) {z : ℝ → (n ⊕ n) → ℝ}
    (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton (H ∘ φ.symm) (φ ∘ z) :=
  sorry

/-- Formalization result · The phase gradient represents the Fréchet derivative. -/
theorem fderiv_apply_eq_phaseGrad_dotProduct (H : ((n ⊕ n) → ℝ) → ℝ) (z v : (n ⊕ n) → ℝ) :
    fderiv ℝ H z v = phaseGrad H z ⬝ᵥ v := by
  sorry

/-- Formalization result · The phase gradient transforms by the transpose Jacobian. -/
theorem phaseGrad_eq_transpose_mulVec {H K : ((n ⊕ n) → ℝ) → ℝ} {z w : (n ⊕ n) → ℝ}
    {L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ} {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hChain : fderiv ℝ H z = (fderiv ℝ K w).comp L) (hMatrix : ∀ v, L v = M *ᵥ v) :
    phaseGrad H z = Mᵀ *ᵥ phaseGrad K w := by
  sorry

/-- Formalization result · A symplectic matrix preserves the canonical tensor action. -/
theorem symplectic_mulVec_J_mulVec_transpose {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : M ∈ symplecticGroup n ℝ) (g : (n ⊕ n) → ℝ) :
    M *ᵥ (J n ℝ *ᵥ (Mᵀ *ᵥ g)) = J n ℝ *ᵥ g := by
  sorry

/-- Symplectic derivative transports the Hamiltonian tangent. -/
theorem hasDerivAt_comp_of_symplectic_derivative {H K : ((n ⊕ n) → ℝ) → ℝ}
    {φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ} {L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ}
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} {z : ℝ → (n ⊕ n) → ℝ} {t : ℝ}
    (hSol : HasDerivAt z (-(J n ℝ *ᵥ phaseGrad H (z t))) t)
    (hφ : HasFDerivAt φ L (z t)) (hMatrix : ∀ v, L v = M *ᵥ v)
    (hSymp : M ∈ symplecticGroup n ℝ)
    (hChain : fderiv ℝ H (z t) = (fderiv ℝ K (φ (z t))).comp L) :
    HasDerivAt (φ ∘ z) (-(J n ℝ *ᵥ phaseGrad K (φ (z t)))) t := by
  sorry

end Coelestis.ClassicalMechanics
