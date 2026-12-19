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
  sorry

end Coelestis.Elasticity
