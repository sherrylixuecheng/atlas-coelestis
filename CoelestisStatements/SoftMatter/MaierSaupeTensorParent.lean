import CoelestisStatements.SoftMatter.MaierSaupeSphereTransition
import CoelestisStatements.SoftMatter.MaierSaupeEigenPairIdentity
import Mathlib.Analysis.Matrix.Spectrum

/-!
# PS-14 · Full tensor Maier–Saupe energy on the unit sphere

The standard spherical orientation law is embedded into Euclidean space.
The interaction is the double average of the squared pairwise inner
product. Its reduction to the squared second-moment tensor gives the
finite-dimensional molecular field. The Gibbs equality criterion
identifies global density minimizers at the field of their own tensor.
An eigenframe self-consistent triple on this concrete sphere cannot have
three distinct eigenvalues, without additional measure hypotheses.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace BigOperators

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- Standard spherical probability, included in the ambient Euclidean space. -/
noncomputable def maierSaupeTensorLaw : Measure E :=
  maierSaupeSphereLaw.map (Subtype.val : MaierSaupeSphere → E)

/-- The uncentered second-moment matrix of a density. -/
noncomputable def maierSaupeTensorMoment (f : E → ℝ) : Mat :=
  fun i j => ∫ x, f x * (x i * x j) ∂maierSaupeTensorLaw

/-- The squared-dot-product Maier–Saupe pair interaction after averaging. -/
noncomputable def maierSaupeTensorInteraction (f : E → ℝ) : ℝ :=
  ∫ x, (∫ y, f x * f y * ⟪x, y⟫_ℝ ^ 2 ∂maierSaupeTensorLaw) ∂maierSaupeTensorLaw

/-- Tensor free energy in the uncentered second-moment convention. -/
noncomputable def maierSaupeTensorEnergy (α : ℝ) (f : E → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂maierSaupeTensorLaw) -
    α / 2 * maierSaupeTensorInteraction f

/-- The complete Frobenius-square of a real matrix. -/
noncomputable def maierSaupeTensorSquare (A : Mat) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

/-- The tensor field acting on one orientation. -/
noncomputable def maierSaupeTensorField (α : ℝ) (A : Mat) (x : E) : ℝ :=
  α * ∑ i, ∑ j, A i j * (x i * x j)

/-- The partition function for an arbitrary tensor field. -/
noncomputable def maierSaupeTensorZ (α : ℝ) (A : Mat) : ℝ :=
  ∫ x, Real.exp (maierSaupeTensorField α A x) ∂maierSaupeTensorLaw

/-- The normalized Gibbs density of a tensor field. -/
noncomputable def maierSaupeTensorGibbs (α : ℝ) (A : Mat) (x : E) : ℝ :=
  Real.exp (maierSaupeTensorField α A x) / maierSaupeTensorZ α A

/-- The dual tensor potential, with Frobenius penalty and logarithmic partition function. -/
noncomputable def maierSaupeTensorPotential (α : ℝ) (A : Mat) : ℝ :=
  α / 2 * maierSaupeTensorSquare A - Real.log (maierSaupeTensorZ α A)

/-- Admissible probability densities for the full spherical interaction. -/
def IsMaierSaupeTensorDensity (f : E → ℝ) : Prop :=
  (∀ᵐ x ∂maierSaupeTensorLaw, 0 ≤ f x) ∧
    Integrable f maierSaupeTensorLaw ∧
    (∫ x, f x ∂maierSaupeTensorLaw) = 1 ∧
    Integrable (fun x => f x * Real.log (f x)) maierSaupeTensorLaw

/-- Global equilibria for the full pair interaction. -/
def IsMaierSaupeTensorMinimizer (α : ℝ) (f : E → ℝ) : Prop :=
  IsMaierSaupeTensorDensity f ∧ ∀ g, IsMaierSaupeTensorDensity g →
    maierSaupeTensorEnergy α f ≤ maierSaupeTensorEnergy α g

/-- For the actual sphere probability law, positive-coupling eigenframe
self-consistency excludes three pairwise distinct eigenvalues. -/
theorem maierSaupe_sphere_eigen_uniaxial (α : ℝ) (hα : 0 < α) (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3,
      ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂maierSaupeTensorLaw =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂maierSaupeTensorLaw) :
    lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2 := by
  sorry

/-- The full squared-dot-product pair energy is the Frobenius square
of the second-moment matrix. -/
theorem maierSaupe_tensor_interaction_eq (f : E → ℝ) (hf : Integrable f maierSaupeTensorLaw) :
    maierSaupeTensorInteraction f = maierSaupeTensorSquare (maierSaupeTensorMoment f) := by
  sorry

/-- A global minimizer of the full orientational pair energy is a
self-consistent tensor Gibbs density, whose tensor globally minimizes
the dual potential. Conversely these two criteria imply global minimality. -/
theorem maierSaupe_tensor_minimizer_iff (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorDensity f) :
    IsMaierSaupeTensorMinimizer α f ↔
      (∀ A : Mat, maierSaupeTensorPotential α (maierSaupeTensorMoment f) ≤
        maierSaupeTensorPotential α A) ∧
      f =ᵐ[maierSaupeTensorLaw] maierSaupeTensorGibbs α (maierSaupeTensorMoment f) := by
  sorry

/-- Every global minimizer of the full squared-dot-product interaction
has an orthogonal eigenframe with at least two equal tensor eigenvalues. -/
theorem maierSaupe_tensor_global_minimizer_uniaxial (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorMinimizer α f) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (lam : Fin 3 → ℝ),
      (∀ x : E, ∀ i : Fin 3,
        L ((maierSaupeTensorMoment f).toEuclideanLin x) i = lam i * L x i) ∧
      (lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2) := by
  sorry

/-- The full tensor spherical free energy attains its global minimum
at every positive coupling. -/
theorem maierSaupe_tensor_exists_minimizer (α : ℝ) (hα : 0 < α) :
    ∃ f : E → ℝ, IsMaierSaupeTensorMinimizer α f := by
  sorry

end Coelestis.SoftMatter
