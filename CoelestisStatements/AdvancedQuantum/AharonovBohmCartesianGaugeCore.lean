import CoelestisStatements.AdvancedQuantum.AharonovBohmPolarGauge
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# QA-11 · Integer flux covariance on the punctured Cartesian plane

Identify the plane with `ℂ` over `ℝ`. In units with ħ = 1, the convention is
`Π_v(α) = -i ∂_v - α Im(conj z * v)/|z|²`. The single-valued phase
`(z/|z|)^m` shifts the flux from `α` to `α + m`. Its derivative comes
from the radial norm derivative and the real/imaginary decomposition of
`conj z * v`. The product rule gives covariance of each momentum and
hence of their squared sum. The multiplier and its inverse preserve
smooth compactly supported wave functions away from the puncture, and
the associated kinetic energy is invariant.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The choice of closed operator domain at the
puncture and the derivation of planar scattering from that operator
remain separate questions. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The single-valued integer winding multiplier, evaluated off the puncture. -/
noncomputable def abCartesianGaugePhase (m : ℤ) (z : ℂ) : ℂ :=
  (z / (‖z‖ : ℂ)) ^ m

/-- The unit-flux magnetic covector at `z` in the real direction `v`. -/
noncomputable def abCartesianPotential (z v : ℂ) : ℝ :=
  (conj z * v).im / ‖z‖ ^ 2

/-- The magnetic momentum in real direction `v`. -/
noncomputable def abCartesianMomentum (α : ℝ) (ψ : ℂ → ℂ) (z v : ℂ) : ℂ :=
  -I * fderiv ℝ ψ z v - (α : ℂ) * (abCartesianPotential z v : ℂ) * ψ z

/-- Twice the unit-mass kinetic expression in the two orthogonal unit directions. -/
noncomputable def abCartesianKinetic (α : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  abCartesianMomentum α (fun w => abCartesianMomentum α ψ w 1) z 1 +
    abCartesianMomentum α (fun w => abCartesianMomentum α ψ w I) z I

/-- Smooth compactly supported functions whose support avoids the puncture. -/
def abCartesianCore (ψ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ

/-- The integrated kinetic energy numerator over the punctured plane. -/
noncomputable def abCartesianEnergy (α : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  ∫ z in ({0}ᶜ : Set ℂ),
    ‖abCartesianMomentum α ψ z 1‖ ^ 2 + ‖abCartesianMomentum α ψ z I‖ ^ 2

theorem ab_cartesian_gauge_norm (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖abCartesianGaugePhase m z‖ = 1 := by
  sorry

/-- In polar coordinates the global Cartesian phase is the established angular mode. -/
theorem ab_cartesian_gauge_polar (m : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    abCartesianGaugePhase m ((r : ℂ) * exp ((θ : ℂ) * I)) = abRingMode m θ := by
  sorry

theorem ab_cartesian_momentum_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    {z : ℂ} (hz : z ≠ 0) (v : ℂ) (hψ : DifferentiableAt ℝ ψ z) :
    abCartesianMomentum (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) z v =
      abCartesianGaugePhase m z * abCartesianMomentum α ψ z v := by
  sorry

/-- The multiplier maps the smooth compact core into itself. -/
theorem ab_cartesian_gauge_core (m : ℤ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    abCartesianCore (fun z => abCartesianGaugePhase m z * ψ z) := by
  sorry

/-- The opposite winding is the inverse on the same core. -/
theorem ab_cartesian_gauge_inverse (m : ℤ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    (fun z => abCartesianGaugePhase (-m) z * (abCartesianGaugePhase m z * ψ z)) = ψ := by
  sorry

theorem ab_cartesian_kinetic_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) {z : ℂ} (hz : z ≠ 0) :
    abCartesianKinetic (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) z =
      abCartesianGaugePhase m z * abCartesianKinetic α ψ z := by
  sorry

/-- Compact core wave functions have finite integrated kinetic energy. -/
theorem ab_cartesian_energy_integrable (α : ℝ) (ψ : ℂ → ℂ) (hψ : abCartesianCore ψ) :
    IntegrableOn (fun z => ‖abCartesianMomentum α ψ z 1‖ ^ 2 +
      ‖abCartesianMomentum α ψ z I‖ ^ 2) ({0}ᶜ : Set ℂ) := by
  sorry

theorem ab_cartesian_energy_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) :
    abCartesianEnergy (α + (m : ℝ)) (fun w => abCartesianGaugePhase m w * ψ w) =
      abCartesianEnergy α ψ := by
  sorry

end Coelestis.AdvancedQuantum
