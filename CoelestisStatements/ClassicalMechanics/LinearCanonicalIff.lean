import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# CM-15 · A linear change of phase-space coordinates preserves Hamilton's equations iff it is symplectic

Theory: a linear map `A` of phase space `ℝ²ⁿ` is a canonical transformation, in the sense that it
carries every solution of Hamilton's equations for every Hamiltonian `H` to a solution of
Hamilton's equations for the transformed Hamiltonian `K = H ∘ A⁻¹`, exactly when `A` is
symplectic (`A J Aᵀ = J`). It already suffices to test the linear Hamiltonians `H(z) = c ⬝ᵥ z`.

Setting: canonical phase space `ℝ²ⁿ` as `(n ⊕ n) → ℝ`, `q = z ∘ Sum.inl`, `p = z ∘ Sum.inr`.
Hamilton's equations `ż = -(J ∇H(z))` with Mathlib's `J n ℝ = [0, -I; I, 0]`, i.e.
`q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`. `phaseGradient` and `SolvesHamiltonEquations` repeat, with identical
bodies, `phaseGrad` and `SolvesCanonicalHamilton` of CM-48
(`Coelestis/ClassicalMechanics/CanonicalTransformation.lean`), so that the statement file
depends on Mathlib only. Symplectic means `A ∈ Matrix.symplecticGroup n ℝ`.

Assumptions: `A` is a real `2n × 2n` matrix with invertible determinant (`IsUnit A.det`).
`A⁻¹` is Mathlib's `Matrix.inv`, which is `0` for a singular matrix; without the determinant
hypothesis the condition is also satisfied by `A = 0`, and
`preservesHamiltonEquations_iff_symplectic_or_eq_zero` records this exact characterization.

Proof sketch. Converse: for `H(z) = c ⬝ᵥ z` the curve `z(t) = -t (J c)` solves Hamilton's
equations, and `K(w) = c ⬝ᵥ A⁻¹ w = (A⁻ᵀ c) ⬝ᵥ w` has constant gradient `A⁻ᵀ c`. The image
`A z(t) = -t (A J c)` solves Hamilton's equations for `K` only if `A J c = J A⁻ᵀ c`; uniqueness of
derivatives gives this for every `c`, so `A J = J A⁻ᵀ` and `A J Aᵀ = J (A A⁻¹)ᵀ = J`.
Forward direction: CM-48 (`solvesCanonicalHamilton_linear_image`).

Not covered: nonlinear maps (the converse for a diffeomorphism, whose Jacobian must then be
symplectic at every point), time-dependent transformations, transformations that rescale the
Hamiltonian (conformally symplectic maps `A J Aᵀ = λ J` with `K = λ H ∘ A⁻¹`), and symplectic
manifolds.

Catalogue ids: CM-15 (link to Hamilton's equations), building on CM-48.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Phase-space gradient: the `i`-th component is the partial derivative `∂H/∂zᵢ`, the Fréchet
derivative of `H` at `z` applied to the `i`-th standard basis vector (same body as CM-48's
`phaseGrad`). -/
noncomputable def phaseGradient (H : ((n ⊕ n) → ℝ) → ℝ) (z : (n ⊕ n) → ℝ) : (n ⊕ n) → ℝ :=
  fun i => fderiv ℝ H z (Pi.single i 1)

/-- `z` solves Hamilton's equations for `H` at every time: `ż = -(J ∇H(z))`, i.e.
`q̇ = ∂H/∂p`, `ṗ = -∂H/∂q` (same body as CM-48's `SolvesCanonicalHamilton`). -/
def SolvesHamiltonEquations (H : ((n ⊕ n) → ℝ) → ℝ) (z : ℝ → (n ⊕ n) → ℝ) : Prop :=
  ∀ t, HasDerivAt z (-(J n ℝ *ᵥ phaseGradient H (z t))) t

/-- The linear map `A` preserves Hamilton's equations: for every Hamiltonian `H`, it carries
every solution for `H` to a solution for the transformed Hamiltonian `K(w) = H(A⁻¹ w)`. -/
def PreservesHamiltonEquations (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Prop :=
  ∀ (H : ((n ⊕ n) → ℝ) → ℝ) (z : ℝ → (n ⊕ n) → ℝ), SolvesHamiltonEquations H z →
    SolvesHamiltonEquations (fun w => H (A⁻¹ *ᵥ w)) (fun t => A *ᵥ z t)

/-- The same condition, required only for the linear Hamiltonians `H(z) = c ⬝ᵥ z`. -/
def PreservesLinearHamiltonEquations (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Prop :=
  ∀ (c : (n ⊕ n) → ℝ) (z : ℝ → (n ⊕ n) → ℝ), SolvesHamiltonEquations (fun x => c ⬝ᵥ x) z →
    SolvesHamiltonEquations (fun w => c ⬝ᵥ (A⁻¹ *ᵥ w)) (fun t => A *ᵥ z t)

/-- **Linear Hamiltonians already detect symplecticity (CM-15, converse).** If `A` is invertible
and carries every solution of Hamilton's equations for every linear Hamiltonian `H(z) = c ⬝ᵥ z`
to a solution for `K = H ∘ A⁻¹`, then `A` is symplectic. -/
theorem symplectic_of_preservesLinearHamiltonEquations {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) (hPres : PreservesLinearHamiltonEquations A) :
    A ∈ symplecticGroup n ℝ := by
  sorry

/-- **Converse for all Hamiltonians (CM-15).** An invertible linear map that preserves
Hamilton's equations for every Hamiltonian is symplectic. -/
theorem symplectic_of_preservesHamiltonEquations {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) (hPres : PreservesHamiltonEquations A) :
    A ∈ symplecticGroup n ℝ := by
  sorry

/-- Forward direction, from CM-48: a symplectic linear map preserves Hamilton's equations for
every Hamiltonian. -/
theorem preservesHamiltonEquations_of_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : A ∈ symplecticGroup n ℝ) : PreservesHamiltonEquations A := by
  sorry

/-- **Linear canonical transformations are exactly the symplectic matrices (CM-15).**
An invertible linear change of phase-space coordinates `A` carries solutions of Hamilton's
equations for every `H` to solutions for `K = H ∘ A⁻¹` if and only if `A J Aᵀ = J`. -/
theorem preservesHamiltonEquations_iff_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) : PreservesHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ := by
  sorry

/-- **Sharper form (CM-15).** For invertible `A`, preserving Hamilton's equations for the linear
Hamiltonians alone is already equivalent to being symplectic. -/
theorem preservesLinearHamiltonEquations_iff_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) : PreservesLinearHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ := by
  sorry

/-- **Without the invertibility hypothesis (CM-15).** With Mathlib's total inverse
(`A⁻¹ = 0` for singular `A`), the condition holds exactly for symplectic `A` and for `A = 0`:
a singular `A` that preserves Hamilton's equations must vanish. -/
theorem preservesHamiltonEquations_iff_symplectic_or_eq_zero (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    PreservesHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ ∨ A = 0 := by
  sorry

end Coelestis.ClassicalMechanics
