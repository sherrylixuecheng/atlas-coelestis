import BoltzmannGaussian.RawCollisionGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Raw Grad-cutoff collision operator

The operator is defined directly as an iterated velocity/direction integral in
the reflection parametrization.  This module proves the pointwise equilibrium
and perturbation algebra before any kernel representation is introduced.
-/

open MeasureTheory

noncomputable section

namespace BoltzmannGaussian

/-- Raw Grad collision rate after selecting an angular density. -/
noncomputable def collisionRate (γ : ℝ) (β : Direction3 → ℝ)
    (v vstar : Velocity3) (ω : Direction3) : ℝ :=
  ‖v - vstar‖ ^ γ * β ω

/-- Bilinear gain-minus-loss increment at one collision configuration. -/
noncomputable def collisionIncrement (F G : Velocity3 → ℝ)
    (v vstar : Velocity3) (ω : Direction3) : ℝ :=
  F (postVelocity v vstar ω) * G (postPartnerVelocity v vstar ω) - F v * G vstar

/-- Raw collision integrand. -/
noncomputable def rawCollisionIntegrand (γ : ℝ) (β : Direction3 → ℝ)
    (F G : Velocity3 → ℝ) (v vstar : Velocity3) (ω : Direction3) : ℝ :=
  collisionRate γ β v vstar ω * collisionIncrement F G v vstar ω

/-- Iterated raw collision operator. No kernel representation or sign split is
built into this definition. -/
noncomputable def rawCollisionOperator
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (F G : Velocity3 → ℝ) (v : Velocity3) : ℝ :=
  ∫ vstar, ∫ ω, rawCollisionIntegrand γ β F G v vstar ω ∂μω ∂μv

/-- The centered Maxwellian collision increment vanishes pointwise. -/
theorem collisionIncrement_centeredMaxwellian
    (v vstar : Velocity3) (ω : Direction3) :
    collisionIncrement centeredMaxwellian centeredMaxwellian v vstar ω = 0 := by
  unfold collisionIncrement
  rw [centeredMaxwellian_product_invariant]
  ring

/-- Hence the complete raw integrand vanishes pointwise, independently of the
angular kernel and potential exponent. -/
theorem rawCollisionIntegrand_centeredMaxwellian
    (γ : ℝ) (β : Direction3 → ℝ) (v vstar : Velocity3) (ω : Direction3) :
    rawCollisionIntegrand γ β centeredMaxwellian centeredMaxwellian v vstar ω = 0 := by
  simp [rawCollisionIntegrand, collisionIncrement_centeredMaxwellian]

/-- The raw collision operator annihilates the centered Maxwellian. -/
theorem rawCollisionOperator_centeredMaxwellian
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (v : Velocity3) :
    rawCollisionOperator μv μω γ β centeredMaxwellian centeredMaxwellian v = 0 := by
  simp [rawCollisionOperator, rawCollisionIntegrand_centeredMaxwellian]

/-- Exact pointwise perturbation expansion of the bilinear collision increment. -/
theorem collisionIncrement_perturbation_expand
    (M g : Velocity3 → ℝ) (δ : ℝ) (v vstar : Velocity3) (ω : Direction3) :
    collisionIncrement (fun x => M x + δ * g x) (fun x => M x + δ * g x) v vstar ω =
      collisionIncrement M M v vstar ω +
      δ * (collisionIncrement M g v vstar ω + collisionIncrement g M v vstar ω) +
      δ ^ 2 * collisionIncrement g g v vstar ω := by
  unfold collisionIncrement
  ring

/-- Exact pointwise perturbation expansion including the raw collision rate. -/
theorem rawCollisionIntegrand_perturbation_expand
    (γ : ℝ) (β : Direction3 → ℝ) (M g : Velocity3 → ℝ) (δ : ℝ)
    (v vstar : Velocity3) (ω : Direction3) :
    rawCollisionIntegrand γ β (fun x => M x + δ * g x) (fun x => M x + δ * g x)
      v vstar ω =
      rawCollisionIntegrand γ β M M v vstar ω +
      δ * (rawCollisionIntegrand γ β M g v vstar ω +
        rawCollisionIntegrand γ β g M v vstar ω) +
      δ ^ 2 * rawCollisionIntegrand γ β g g v vstar ω := by
  unfold rawCollisionIntegrand
  rw [collisionIncrement_perturbation_expand]
  ring

/-- Product-measure form of the raw collision operator, convenient for Fubini
and perturbation algebra. -/
noncomputable def rawCollisionOperatorProduct
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (F G : Velocity3 → ℝ) (v : Velocity3) : ℝ :=
  ∫ p : Velocity3 × Direction3,
    rawCollisionIntegrand γ β F G v p.1 p.2 ∂(μv.prod μω)

/-- The product-measure raw operator also annihilates the centered Maxwellian. -/
theorem rawCollisionOperatorProduct_centeredMaxwellian
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (v : Velocity3) :
    rawCollisionOperatorProduct μv μω γ β centeredMaxwellian centeredMaxwellian v = 0 := by
  simp [rawCollisionOperatorProduct, rawCollisionIntegrand_centeredMaxwellian]

/-- Integrated perturbation expansion under explicit integrability hypotheses. -/
theorem rawCollisionOperatorProduct_perturbation_expand
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (M g : Velocity3 → ℝ) (δ : ℝ) (v : Velocity3)
    (hMM : Integrable (fun p : Velocity3 × Direction3 =>
      rawCollisionIntegrand γ β M M v p.1 p.2) (μv.prod μω))
    (hMg : Integrable (fun p : Velocity3 × Direction3 =>
      rawCollisionIntegrand γ β M g v p.1 p.2) (μv.prod μω))
    (hgM : Integrable (fun p : Velocity3 × Direction3 =>
      rawCollisionIntegrand γ β g M v p.1 p.2) (μv.prod μω))
    (hgg : Integrable (fun p : Velocity3 × Direction3 =>
      rawCollisionIntegrand γ β g g v p.1 p.2) (μv.prod μω)) :
    rawCollisionOperatorProduct μv μω γ β
      (fun x => M x + δ * g x) (fun x => M x + δ * g x) v =
      rawCollisionOperatorProduct μv μω γ β M M v +
      δ * (rawCollisionOperatorProduct μv μω γ β M g v +
        rawCollisionOperatorProduct μv μω γ β g M v) +
      δ ^ 2 * rawCollisionOperatorProduct μv μω γ β g g v := by
  unfold rawCollisionOperatorProduct
  simp_rw [rawCollisionIntegrand_perturbation_expand]
  rw [integral_add]
  · rw [integral_add]
    · rw [integral_const_mul, integral_add hMg hgM, integral_const_mul]
    · exact hMM
    · exact (hMg.add hgM).const_mul δ
  · exact hMM.add ((hMg.add hgM).const_mul δ)
  · exact hgg.const_mul (δ ^ 2)

/-- Fubini identifies the product-measure and iterated raw operators. -/
theorem rawCollisionOperatorProduct_eq_iterated
    (μv : Measure Velocity3) (μω : Measure Direction3)
    [SFinite μv] [SFinite μω]
    (γ : ℝ) (β : Direction3 → ℝ) (F G : Velocity3 → ℝ) (v : Velocity3)
    (hInt : Integrable (fun p : Velocity3 × Direction3 =>
      rawCollisionIntegrand γ β F G v p.1 p.2) (μv.prod μω)) :
    rawCollisionOperatorProduct μv μω γ β F G v =
      rawCollisionOperator μv μω γ β F G v := by
  unfold rawCollisionOperatorProduct rawCollisionOperator
  exact integral_prod _ hInt

end BoltzmannGaussian
