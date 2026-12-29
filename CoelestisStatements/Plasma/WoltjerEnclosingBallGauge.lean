import CoelestisStatements.Plasma.WoltjerWeakGauge
import CoelestisStatements.Plasma.WoltjerLevelSetCurl

/-!
# PL-12 · Weak potentials by extension to an enclosing ball

A classical solenoidal tangent field extended by zero belongs to the
closed curl space of a ball containing the entire closed domain.
Curl-free dual tests on the ball can be mollified inside a smaller
ball containing the field. The local scalar primitive is then used
as a smooth ambient divergence test on the original domain.

An enclosing-ball weak curl inverse therefore supplies a weak potential
on the original domain without any cut or potential input. This serves
the potential-existence role in Faraco and Lindberg, Proposition 3.4
(arXiv:1806.09526), in the square-integrable weak class.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set Space
open scoped ContDiff RealInnerProductSpace Topology

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

theorem woltjer_enclosing_ball_zero_extension_admissible (Ω : Set Point) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hInside : Ω ⊆ ball (0 : Point) r)
    (B : Field) (hB : Continuous B)
    (hSol : ∀ u : Point → ℝ, ContDiff ℝ 1 u → (∫ x in Ω, ⟪Space.grad u x, B x⟫) = 0)
    (Bl : WoltjerDomainL2 (ball (0 : Point) R))
    (hBl : (Bl : Field) =ᵐ[volume.restrict (ball (0 : Point) R)] Ω.indicator B) :
    Bl ∈ woltjerDomainCurlSpace (ball (0 : Point) R) := by
  sorry

theorem woltjer_regular_level_exists_weak_vector_potential (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (B : Field) (hB : ContDiff ℝ 1 B)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (Bl : WoltjerDomainL2 {x | 0 < ρ x}) (hRep : (Bl : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B) :
    ∃ A : WoltjerDomainL2 {x | 0 < ρ x}, WoltjerWeakVectorPotential {x | 0 < ρ x} A Bl := by
  sorry

/-- Gauge independence tests admissibility on any regular bounded level
domain. The weak potentials quantified here exist by the enclosing-ball
construction. -/
theorem woltjer_regular_level_admissible_iff_gauge_independent (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (B : Field) (hB : ContDiff ℝ 1 B)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (Bl : WoltjerDomainL2 {x | 0 < ρ x}) (hRep : (Bl : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B) :
    let Ω : Set Point := {x | 0 < ρ x}
    Bl ∈ woltjerDomainCurlSpace Ω ↔
      ∀ A P : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω A Bl →
        WoltjerWeakVectorPotential Ω P Bl → ⟪A, Bl⟫ = ⟪P, Bl⟫ := by
  sorry

end Coelestis.Plasma
