import CoelestisStatements.Plasma.WoltjerBiotSavartL2
import CoelestisStatements.Plasma.WoltjerBoundedDomainBiotSavart
import CoelestisStatements.Plasma.WoltjerSignedCompactMinimum

/-!
# PL-12 · Bounded-domain fixed-helicity weak minima

On a bounded open set, use the closed (L^2) span of curls of smooth
interior test potentials. The helicity is the pairing with the
unit-permeability Biot–Savart field. At any feasible nonzero signed
helicity, the squared (L^2) norm attains its minimum. Every minimizing
field is weakly Beltrami with constant squared norm divided by helicity.
The compact symmetric Biot–Savart realization and its exact weak
inverse after compression feed the signed spectral variational theorem.

The identification of this closed space by boundary traces and
topological cut fluxes, and ideal-evolution helicity conservation on a
bounded domain, are separate.

References: Woltjer, PNAS 44, 489–491 (1958), doi:10.1073/pnas.44.6.489;
Cantarella et al., J. Math. Phys. 41, 5615–5641 (2000), doi:10.1063/1.533429.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Space
open scoped RealInnerProductSpace NNReal

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- Helicity given by the unit-permeability Biot–Savart pairing. -/
noncomputable def woltjerBoundedHelicity (Ω : Set Point) (B : WoltjerDomainL2 Ω) : ℝ :=
  ∫ x in Ω, ⟪Coelestis.Electromagnetism.biotSavartField 1 Ω (B : Field) x, B x⟫

/-- Attainment at feasible nonzero helicity, and the weak Beltrami identity
for every minimizer in the closed span of interior test curls. -/
theorem woltjer_bounded_domain_weak_minimum (Ω : Set Point) (hΩ : IsOpen Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) (h : ℝ) (hh : h ≠ 0)
    (hFeasible : ∃ B : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω B = h) :
    let IsMinimum := fun B : woltjerDomainCurlSpace Ω =>
      woltjerBoundedHelicity Ω B = h ∧
        ∀ C : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω C = h → ‖B‖ ^ 2 ≤ ‖C‖ ^ 2
    (∃ B, IsMinimum B) ∧
      ∀ B, IsMinimum B → ∀ φ : WoltjerDomainTest Ω,
        (∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
          (‖B‖ ^ 2 / h) * ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, (φ : Field) x⟫ := by
  sorry

end Coelestis.Plasma
