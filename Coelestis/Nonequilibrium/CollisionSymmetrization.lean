import Coelestis.Nonequilibrium.BoltzmannCollisionEntropy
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
  let a (x : Ω) := f x * g x
  let tagged := taggedH K a b f
  have htagged : Integrable tagged μ := hint
  have hSR : MeasurePreserving (S ∘ R) μ μ := hS.comp hR
  have incoming (x : Ω) :
      tagged x + (tagged ∘ S) x = K x * (b x - a x) * (2 + Real.log (a x)) := by
    simp only [tagged, taggedH, Function.comp_apply, a, hKS, hbs, hfg, hgf,
      Real.log_mul (hf x).ne' (hg x).ne']
    ring
  have outgoing (x : Ω) :
      (tagged ∘ R) x + (tagged ∘ (S ∘ R)) x =
        K x * (a x - b x) * (2 + Real.log (b x)) := by
    change tagged (R x) + (tagged ∘ S) (R x) = _
    rw [incoming, hKR]
    simp only [a, har, hbr]
  -- Pair the four pullbacks by whether the collision direction is reversed.
  have haverage (x : Ω) :
      ((tagged x + (tagged ∘ S) x) + ((tagged ∘ R) x + (tagged ∘ (S ∘ R)) x)) / 4 =
        -(K x * collisionEntropyPair (a x) (b x)) / 4 := by
    rw [incoming, outgoing, collisionEntropyPair]
    ring
  have hswap := hS.integrable_comp_of_integrable htagged
  have hreverse := hR.integrable_comp_of_integrable htagged
  have hswapReverse := hSR.integrable_comp_of_integrable htagged
  have hswapIntegral : ∫ x, (tagged ∘ S) x ∂μ = ∫ x, tagged x ∂μ :=
    hS.integral_comp' tagged
  have hreverseIntegral : ∫ x, (tagged ∘ R) x ∂μ = ∫ x, tagged x ∂μ :=
    hR.integral_comp' tagged
  have hdouble : ∫ x, (tagged ∘ (S ∘ R)) x ∂μ = ∫ x, tagged x ∂μ :=
    hSR.integral_comp' (f := R.trans S) tagged
  change (∫ x, tagged x ∂μ) = -collisionEntropyDissipation μ K a b
  calc
    _ = ∫ x, ((tagged x + (tagged ∘ S) x) +
        ((tagged ∘ R) x + (tagged ∘ (S ∘ R)) x)) / 4 ∂μ := by
      rw [integral_div]
      have hsum := integral_add (htagged.add hswap) (hreverse.add hswapReverse)
      simp only [Pi.add_apply] at hsum
      rw [hsum,
        integral_add htagged hswap, integral_add hreverse hswapReverse,
        hswapIntegral, hreverseIntegral, hdouble]
      ring
    _ = _ := by
      simp_rw [haverage]
      rw [integral_div, integral_neg, collisionEntropyDissipation, neg_div]

end Coelestis.Nonequilibrium
