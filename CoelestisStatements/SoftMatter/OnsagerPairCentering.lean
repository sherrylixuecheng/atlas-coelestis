import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# PS-13 · Centered interaction energy relative to isotropy

On a probability orientation space, take an integrable unit-mass
density and a bounded measurable symmetric excluded-volume kernel
whose row average is the constant `m`. The physical pair energy
relative to the density 1 equals the interaction of the density
deviation with itself against the centered kernel `K - m`.
Fubini cancels the two linear terms and the mass constraint cancels
the constant-kernel quadratic term. This relates the usual pair
energy to the centered functional used in the global threshold
argument.

The constant spherical marginal and the other assumptions must be
verified when applying this result to a specific kernel. This step
does not establish minimizer existence or symmetry breaking.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.SoftMatter

theorem onsager_pair_energy_centered {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : X × X → ℝ) (f : X → ℝ) (m B : ℝ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B)
    (hSymm : ∀ x y, K (x, y) = K (y, x))
    (hRow : ∀ x, (∫ y, K (x, y) ∂μ) = m)
    (hf : Integrable f μ) (hNorm : (∫ x, f x ∂μ) = 1) :
    (∫ z, K z * (f z.1 * f z.2) ∂(μ.prod μ)) - m =
      ∫ z, (K z - m) * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ) := sorry

end Coelestis.SoftMatter
