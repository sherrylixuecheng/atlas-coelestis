import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# First variation of isotropic elastic energy (EA-30)

Along the affine line of displacements u + t v, the divergence and linear
strain vary affinely. Their quadratic Lamé energy has a constant, a linear,
and a quadratic coefficient. Integrability of all three coefficients gives
the directional derivative of the integrated potential energy, including load work.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Finset

/-- Bilinear density of isotropic elastic strain energy, given the divergences and strains. -/
def lameDensity {n : ℕ} (lam μ d e : ℝ) (S T : Fin n → Fin n → ℝ) : ℝ :=
  lam * (d * e) + 2 * μ * ∑ i, ∑ j, S i j * T i j

/-- The integrated isotropic elastic energy has the expected first variation. -/
theorem isotropic_energy_first_variation {X : Type*} [MeasurableSpace X] {n : ℕ} (M : Measure X)
    (lam μ : ℝ) (du dv workU workV : X → ℝ) (S T : X → Fin n → Fin n → ℝ)
    (h0 : Integrable (fun x => lameDensity lam μ (du x) (du x) (S x) (S x) / 2 - workU x) M)
    (h1 : Integrable (fun x => lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x) M)
    (h2 : Integrable (fun x => lameDensity lam μ (dv x) (dv x) (T x) (T x) / 2) M) :
    HasDerivAt (fun t : ℝ => ∫ x,
      lameDensity lam μ (du x + t * dv x) (du x + t * dv x)
        (fun i j => S x i j + t * T x i j) (fun i j => S x i j + t * T x i j) / 2 -
        (workU x + t * workV x) ∂M)
      (∫ x, (lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x) ∂M) 0 := by
  let f₀ := fun x => lameDensity lam μ (du x) (du x) (S x) (S x) / 2 - workU x
  let f₁ := fun x => lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x
  let f₂ := fun x => lameDensity lam μ (dv x) (dv x) (T x) (T x) / 2
  have hSplit (t : ℝ) (x : X) :
      lameDensity lam μ (du x + t * dv x) (du x + t * dv x)
        (fun i j => S x i j + t * T x i j) (fun i j => S x i j + t * T x i j) / 2 -
        (workU x + t * workV x) = f₀ x + t * f₁ x + t ^ 2 * f₂ x := by
    have hMatrix : (∑ i, ∑ j, (S x i j + t * T x i j) * (S x i j + t * T x i j)) =
        (∑ i, ∑ j, S x i j * S x i j) +
        (2 * t) * (∑ i, ∑ j, S x i j * T x i j) +
        t ^ 2 * (∑ i, ∑ j, T x i j * T x i j) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [f₀, f₁, f₂, lameDensity, hMatrix]
    ring
  have hInt (t : ℝ) :
      (∫ x, (f₀ x + t * f₁ x + t ^ 2 * f₂ x) ∂M) =
        (∫ x, f₀ x ∂M) + t * (∫ x, f₁ x ∂M) + t ^ 2 * (∫ x, f₂ x ∂M) := by
    have h01 : Integrable (fun x => f₀ x + t * f₁ x) M :=
      (show Integrable f₀ M from h0).add ((show Integrable f₁ M from h1).const_mul t)
    have h2' : Integrable (fun x => t ^ 2 * f₂ x) M :=
      (show Integrable f₂ M from h2).const_mul (t ^ 2)
    rw [integral_add h01 h2',
      integral_add (show Integrable f₀ M from h0) ((show Integrable f₁ M from h1).const_mul t)]
    simp only [integral_const_mul]
  simp_rw [hSplit, hInt]
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, f₁ x ∂M)).const_add
    (∫ x, f₀ x ∂M)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, f₂ x ∂M)))
  simpa [Pi.add_def] using h

end Coelestis.Elasticity
