import CoelestisStatements.Nonequilibrium.BoltzmannCollisionEntropy
import Mathlib

/-!
# NE-19 · From the tagged-particle collision term to dissipation

On a collision space assume measure-preserving exchanges of the incoming
particles and of the incoming and outgoing pairs. The tagged density and its
partner are positive, and the pair product transforms according to microscopic
reversibility. Averaging the unsymmetrized entropy derivative twice produces
the factor 1/4 and the sign. The kinetic chain rule, collision-space construction
and classification of equilibrium distributions remain separate.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Collision contribution from a single tagged incoming velocity. -/
noncomputable def taggedH (K a b f : Ω → ℝ) (x : Ω) : ℝ :=
  K x * (b x - a x) * (1 + Real.log (f x))

theorem collision_symmetrization (μ : Measure Ω) (S R : Ω ≃ᵐ Ω)
    (hS : MeasurePreserving S μ μ) (hR : MeasurePreserving R μ μ)
    (K f g b : Ω → ℝ) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hKS : ∀ x, K (S x) = K x) (hKR : ∀ x, K (R x) = K x)
    (hfg : ∀ x, f (S x) = g x) (hgf : ∀ x, g (S x) = f x)
    (hbs : ∀ x, b (S x) = b x)
    (har : ∀ x, f (R x) * g (R x) = b x) (hbr : ∀ x, b (R x) = f x * g x)
    (hint : Integrable (taggedH K (fun x => f x * g x) b f) μ) :
    (∫ x, taggedH K (fun y => f y * g y) b f x ∂μ) =
      -collisionEntropyDissipation μ K (fun y => f y * g y) b := by
  sorry

end Coelestis.Nonequilibrium
