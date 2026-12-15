import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# CR-15 · Z-vector first derivatives

Let `x` be a finite real vector of external parameters and `t` a finite real vector
of internal parameters. At a reference solution of the residual equations `R(x,t) = 0`,
the residual Jacobian `A = Rₜ` is a continuous linear equivalence. For a differentiable
energy `E`, the unique multiplier `z = -Eₜ ∘ A⁻¹` solves the dual equation
`z ∘ A = -Eₜ`. In coordinates this is the transposed response equation.
The fixed-multiplier Lagrangian is `L = E + z(R)`. The dual equation cancels the
internal derivative of `L`. Along a differentiable solution branch, `L = E` locally,
so the chain rule gives the total energy derivative `Eₓ + z ∘ Rₓ` in all external
directions using the same multiplier. Strict differentiability of the residual at the
reference pair gives a local differentiable solution branch by the implicit function theorem.

The formulation covers first derivatives of arbitrary differentiable energies and
nonsingular residual equations, including nonstationary energies. It does not derive
specific electronic-structure residuals or treat singular Jacobians or higher derivatives.
-/

namespace Coelestis.Correlation

open ContinuousLinearMap Filter
open scoped Topology

variable {p n : ℕ}

/-- The multiplier solving the dual response equation for the convention `L = E + z(R)`. -/
def zVector (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (Eₜ : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  -(Eₜ.comp (A.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))

/-- The energy Lagrangian evaluated with a fixed multiplier. -/
def zVectorLagrangian (E : (Fin p → ℝ) × (Fin n → ℝ) → ℝ)
    (R : (Fin p → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (z : (Fin n → ℝ) →L[ℝ] ℝ) (q : (Fin p → ℝ) × (Fin n → ℝ)) : ℝ :=
  E q + z (R q)

/-- Nonsingularity gives a unique multiplier, determined without an external direction. -/
theorem zVector_eq_iff (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (Eₜ z : (Fin n → ℝ) →L[ℝ] ℝ) :
    z.comp (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = -Eₜ ↔ z = zVector A Eₜ := by
  constructor
  · intro hResponse
    ext y
    have h := DFunLike.congr_fun hResponse (A.symm y)
    simpa [zVector] using h
  · rintro rfl
    ext v
    simp [zVector]

variable {E : (Fin p → ℝ) × (Fin n → ℝ) → ℝ}
  {R : (Fin p → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
  {x : Fin p → ℝ} {t : Fin n → ℝ}
  {Eₓ : (Fin p → ℝ) →L[ℝ] ℝ} {Eₜ : (Fin n → ℝ) →L[ℝ] ℝ}
  {Rₓ : (Fin p → ℝ) →L[ℝ] (Fin n → ℝ)} {A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}

/-- With the Z-vector fixed, the Lagrangian derivative has zero internal block. -/
theorem zVector_lagrangian_hasFDerivAt
    (hEnergy : HasFDerivAt E (Eₓ.coprod Eₜ) (x, t))
    (hResidual : HasFDerivAt R (Rₓ.coprod (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) (x, t)) :
    HasFDerivAt (zVectorLagrangian E R (zVector A Eₜ))
      ((Eₓ + (zVector A Eₜ).comp Rₓ).coprod 0) (x, t) := by
  have h := hEnergy.add ((zVector A Eₜ).hasFDerivAt.comp (x, t) hResidual)
  have hResponse := (zVector_eq_iff A Eₜ (zVector A Eₜ)).2 rfl
  rw [comp_coprod, ← coprod_add, hResponse, add_neg_cancel] at h
  exact h

/-- The first derivative of the energy along a differentiable solution branch equals the
external derivative of the fixed-multiplier Lagrangian. -/
theorem zVector_energy_hasFDerivAt
    (hEnergy : HasFDerivAt E (Eₓ.coprod Eₜ) (x, t))
    (hResidual : HasFDerivAt R (Rₓ.coprod (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) (x, t))
    {branch : (Fin p → ℝ) → (Fin n → ℝ)} (hBase : branch x = t)
    (hBranch : DifferentiableAt ℝ branch x)
    (hConstraint : ∀ᶠ y in 𝓝 x, R (y, branch y) = 0) :
    HasFDerivAt (fun y => E (y, branch y)) (Eₓ + (zVector A Eₜ).comp Rₓ) x := by
  have hGraph := (hasFDerivAt_id x).prodMk hBranch.hasFDerivAt
  have hStationary := zVector_lagrangian_hasFDerivAt hEnergy hResidual
  rw [← hBase] at hStationary
  have hLagrangian := hStationary.comp x hGraph
  have hOnBranch : (fun y => E (y, branch y)) =ᶠ[𝓝 x]
      (fun y => zVectorLagrangian E R (zVector A Eₜ) (y, branch y)) := by
    filter_upwards [hConstraint] with y hy
    simp [zVectorLagrangian, hy]
  have hDerivative : ((Eₓ + (zVector A Eₜ).comp Rₓ).coprod
      (0 : (Fin n → ℝ) →L[ℝ] ℝ)).comp ((ContinuousLinearMap.id ℝ _).prod
        (fderiv ℝ branch x)) = Eₓ + (zVector A Eₜ).comp Rₓ := by
    ext dx
    simp
  rw [hDerivative] at hLagrangian
  exact hLagrangian.congr_of_eventuallyEq hOnBranch

/-- At a zero of a strictly differentiable residual with nonsingular internal Jacobian,
a differentiable local solution branch exists and its energy has the Z-vector derivative. -/
theorem zVector_exists_branch
    (hEnergy : HasFDerivAt E (Eₓ.coprod Eₜ) (x, t))
    (hResidual : HasStrictFDerivAt R
      (Rₓ.coprod (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) (x, t))
    (hRoot : R (x, t) = 0) :
    ∃ branch : (Fin p → ℝ) → (Fin n → ℝ),
      branch x = t ∧ DifferentiableAt ℝ branch x ∧ (∀ᶠ y in 𝓝 x, R (y, branch y) = 0) ∧
      HasFDerivAt (fun y => E (y, branch y)) (Eₓ + (zVector A Eₜ).comp Rₓ) x := by
  have hInvertible :
      ((Rₓ.coprod (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).comp
        (.inr ℝ (Fin p → ℝ) (Fin n → ℝ))).IsInvertible := by
    simpa only [coprod_comp_inr] using
      (show (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).IsInvertible from ⟨A, rfl⟩)
  let branch := hResidual.implicitFunctionOfProdDomain hInvertible
  have hBase : branch x = t :=
    ((hResidual.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      hInvertible).self_of_nhds).mp rfl
  have hBranch : DifferentiableAt ℝ branch x :=
    (hResidual.hasStrictFDerivAt_implicitFunctionOfProdDomain hInvertible).differentiableAt
  have hConstraint : ∀ᶠ y in 𝓝 x, R (y, branch y) = 0 := by
    simpa only [hRoot] using hResidual.eventually_apply_implicitFunctionOfProdDomain hInvertible
  exact ⟨branch, hBase, hBranch, hConstraint,
    zVector_energy_hasFDerivAt hEnergy hResidual.hasFDerivAt hBase hBranch hConstraint⟩

end Coelestis.Correlation
