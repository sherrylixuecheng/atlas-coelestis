import CoelestisStatements.QuantumFieldTheory.WignerMassiveShellParent
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent
import CoelestisStatements.QuantumFieldTheory.WignerPoincareStrongContinuityParent
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# QF-02 · The invariant measure of the future massive shell

The spatial derivative of the actual spin action has determinant equal to
the outgoing energy divided by the incoming energy. In the change of
variables against the weighted Euclidean measure this cancels the energy
in its density. Positive mass permits the Jacobian argument at the origin.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MatrixGroups Lorentz Lorentz.Vector Lorentz.SL2C MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Spin" => SL(2, ℂ)

/-- Lorentz-invariant positive-energy mass-shell measure in spatial coordinates. -/
noncomputable def wignerMassiveMeasure (m : ℝ) : Measure V3 :=
  volume.withDensity fun p => ENNReal.ofReal (1 / (2 * wignerMassiveEnergy m p))


/-- The actual massive spin action is jointly continuous, also at rest. -/
theorem wigner_massive_spin_action_continuous (m : ℝ) :
    Continuous (fun z : Spin × V3 => wignerMassiveSpatialAction m z.1 z.2) := by
  sorry

/-- The exact spatial Jacobian of the massive chart action is the ratio of energies. -/
theorem wigner_massive_spatial_jacobian {m : ℝ} (hm : 0 < m) (g : Spin) (p : V3) :
    ∃ L : V3 →L[ℝ] V3, HasFDerivAt (wignerMassiveSpatialAction m g) L p ∧
      L.det = wignerMassiveEnergy m (wignerMassiveSpatialAction m g p) / wignerMassiveEnergy m p := by
  sorry

/-- The measure with density 1/(2E) is preserved by the actual massive spin action. -/
theorem wigner_massive_measure_preserved {m : ℝ} (hm : 0 < m) (g : Spin) :
    MeasurePreserving (wignerMassiveSpatialAction m g)
      (wignerMassiveMeasure m) (wignerMassiveMeasure m) := by
  sorry

end Coelestis.QuantumFieldTheory
