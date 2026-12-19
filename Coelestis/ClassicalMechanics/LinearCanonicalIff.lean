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
import Coelestis.ClassicalMechanics.CanonicalTransformation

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

/-- The gradient of a linear Hamiltonian `z ↦ c ⬝ᵥ z` is `c` everywhere. -/
private theorem phaseGradient_dotProduct (c z : (n ⊕ n) → ℝ) :
    phaseGradient (fun x => c ⬝ᵥ x) z = c := by
  let ℓ : ((n ⊕ n) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => c ⬝ᵥ x
      map_add' := fun x y => dotProduct_add c x y
      map_smul' := fun r x => dotProduct_smul r c x }
  have hFun : (fun x => c ⬝ᵥ x) = (LinearMap.toContinuousLinearMap ℓ : ((n ⊕ n) → ℝ) → ℝ) :=
    rfl
  funext i
  show fderiv ℝ (fun x => c ⬝ᵥ x) z (Pi.single i 1) = c i
  rw [hFun, ContinuousLinearMap.fderiv]
  show c ⬝ᵥ Pi.single i 1 = c i
  rw [dotProduct_single, mul_one]

/-- Core of the converse: preserving Hamilton's equations for all linear Hamiltonians forces
`A J = J (A⁻¹)ᵀ` (with Mathlib's total inverse; no invertibility needed here). -/
private theorem mul_J_eq_of_preservesLinear {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hPres : PreservesLinearHamiltonEquations A) : A * J n ℝ = J n ℝ * (A⁻¹)ᵀ := by
  have hVec : ∀ c : (n ⊕ n) → ℝ, A *ᵥ (J n ℝ *ᵥ c) = J n ℝ *ᵥ ((A⁻¹)ᵀ *ᵥ c) := by
    intro c
    set v : (n ⊕ n) → ℝ := J n ℝ *ᵥ c with hv
    have hSol : SolvesHamiltonEquations (fun x => c ⬝ᵥ x) (fun t => -(t • v)) := by
      intro t
      rw [phaseGradient_dotProduct]
      have hLine := HasDerivAt.neg (HasDerivAt.smul_const (hasDerivAt_id t) v)
      rw [one_smul] at hLine
      exact hLine
    have hImage := hPres c _ hSol 0
    have hK : (fun w => c ⬝ᵥ (A⁻¹ *ᵥ w)) = fun w => ((A⁻¹)ᵀ *ᵥ c) ⬝ᵥ w := by
      funext w
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [hK, phaseGradient_dotProduct] at hImage
    have hDirect : HasDerivAt (fun t : ℝ => A *ᵥ (-(t • v))) (-(A *ᵥ v)) 0 := by
      have hLine := HasDerivAt.neg (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (A *ᵥ v))
      have hFun : (fun t : ℝ => A *ᵥ (-(t • v))) = fun t => -(id t • (A *ᵥ v)) := by
        funext t
        rw [mulVec_neg, mulVec_smul, id]
      rw [hFun]
      rw [one_smul] at hLine
      exact hLine
    exact neg_injective (hDirect.unique hImage)
  refine Matrix.ext_iff_mulVec.mpr fun c => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact hVec c

/-- **Linear Hamiltonians already detect symplecticity (CM-15, converse).** If `A` is invertible
and carries every solution of Hamilton's equations for every linear Hamiltonian `H(z) = c ⬝ᵥ z`
to a solution for `K = H ∘ A⁻¹`, then `A` is symplectic. -/
theorem symplectic_of_preservesLinearHamiltonEquations {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) (hPres : PreservesLinearHamiltonEquations A) :
    A ∈ symplecticGroup n ℝ := by
  rw [SymplecticGroup.mem_iff, mul_J_eq_of_preservesLinear hPres, Matrix.mul_assoc,
    ← transpose_mul, mul_nonsing_inv A hDet, transpose_one, Matrix.mul_one]

/-- **Converse for all Hamiltonians (CM-15).** An invertible linear map that preserves
Hamilton's equations for every Hamiltonian is symplectic. -/
theorem symplectic_of_preservesHamiltonEquations {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) (hPres : PreservesHamiltonEquations A) :
    A ∈ symplecticGroup n ℝ :=
  symplectic_of_preservesLinearHamiltonEquations hDet (fun _c z hSol => hPres _ z hSol)

/-- Forward direction, from CM-48: a symplectic linear map preserves Hamilton's equations for
every Hamiltonian. -/
theorem preservesHamiltonEquations_of_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : A ∈ symplecticGroup n ℝ) : PreservesHamiltonEquations A :=
  fun _ _ hSol => solvesCanonicalHamilton_linear_image hSymp hSol

/-- **Linear canonical transformations are exactly the symplectic matrices (CM-15).**
An invertible linear change of phase-space coordinates `A` carries solutions of Hamilton's
equations for every `H` to solutions for `K = H ∘ A⁻¹` if and only if `A J Aᵀ = J`. -/
theorem preservesHamiltonEquations_iff_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) : PreservesHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ :=
  ⟨symplectic_of_preservesHamiltonEquations hDet, preservesHamiltonEquations_of_symplectic⟩

/-- **Sharper form (CM-15).** For invertible `A`, preserving Hamilton's equations for the linear
Hamiltonians alone is already equivalent to being symplectic. -/
theorem preservesLinearHamiltonEquations_iff_symplectic {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hDet : IsUnit A.det) : PreservesLinearHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ :=
  ⟨symplectic_of_preservesLinearHamiltonEquations hDet,
    fun hSymp _c z hSol => preservesHamiltonEquations_of_symplectic hSymp _ z hSol⟩

/-- **Without the invertibility hypothesis (CM-15).** With Mathlib's total inverse
(`A⁻¹ = 0` for singular `A`), the condition holds exactly for symplectic `A` and for `A = 0`:
a singular `A` that preserves Hamilton's equations must vanish. -/
theorem preservesHamiltonEquations_iff_symplectic_or_eq_zero (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    PreservesHamiltonEquations A ↔ A ∈ symplecticGroup n ℝ ∨ A = 0 := by
  constructor
  · intro hPres
    by_cases hDet : IsUnit A.det
    · exact Or.inl (symplectic_of_preservesHamiltonEquations hDet hPres)
    · right
      have hAJ := mul_J_eq_of_preservesLinear (fun _c z hSol => hPres _ z hSol)
      rw [nonsing_inv_apply_not_isUnit A hDet, transpose_zero, Matrix.mul_zero] at hAJ
      calc A = -(A * (J n ℝ * J n ℝ)) := by rw [J_squared, Matrix.mul_neg, Matrix.mul_one, neg_neg]
        _ = 0 := by rw [← Matrix.mul_assoc, hAJ, Matrix.zero_mul, neg_zero]
  · rintro (hSymp | rfl)
    · exact preservesHamiltonEquations_of_symplectic hSymp
    · intro H z _ t
      have hConst : (fun w => H ((0 : Matrix (n ⊕ n) (n ⊕ n) ℝ)⁻¹ *ᵥ w)) = fun _ => H 0 := by
        funext w
        rw [Matrix.inv_zero, zero_mulVec]
      have hGrad : phaseGradient (fun _ : (n ⊕ n) → ℝ => H 0) ((0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ z t)
          = 0 := by
        funext i
        show fderiv ℝ (fun _ : (n ⊕ n) → ℝ => H 0) _ (Pi.single i 1) = 0
        rw [fderiv_const_apply]
        rfl
      rw [hConst, hGrad, mulVec_zero, neg_zero]
      simp only [zero_mulVec]
      exact hasDerivAt_const t 0

end Coelestis.ClassicalMechanics
