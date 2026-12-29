import CoelestisStatements.AdvancedQuantum.AharonovBohmCartesianGaugeCore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# QA-11 · Symmetric magnetic momentum pairing on the punctured core

For the actual Cartesian Aharonov–Bohm covector, each directional
momentum has a symmetric complex pairing on smooth compactly supported
functions with topological support away from the origin. Real-direction
integration by parts treats the derivative. The potential is real,
which makes its multiplication pairing Hermitian. The cutoff implicit
in the domain keeps all products continuous and compactly supported.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The momentum maps the core into itself, so the same pairing applies
twice to the magnetic kinetic expression. This module treats the
differential expressions on the common punctured core.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The real magnetic potential and real-direction derivative give a symmetric pairing. -/
theorem ab_cartesian_momentum_symmetric (α : ℝ) (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) (v : ℂ) :
    (∫ z : ℂ, conj (abCartesianMomentum α ψ z v) * φ z) =
      ∫ z : ℂ, conj (ψ z) * abCartesianMomentum α φ z v := by
  sorry

/-- Differentiation and multiplication by the magnetic potential preserve the punctured core. -/
theorem ab_cartesian_momentum_preserves_core (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (v : ℂ) :
    abCartesianCore (fun z => abCartesianMomentum α ψ z v) := by
  sorry

theorem ab_cartesian_kinetic_symmetric (α : ℝ) (ψ φ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) :
    (∫ z : ℂ, conj (abCartesianKinetic α ψ z) * φ z) =
      ∫ z : ℂ, conj (ψ z) * abCartesianKinetic α φ z := by
  sorry

end Coelestis.AdvancedQuantum
