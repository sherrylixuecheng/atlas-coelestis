import CoelestisStatements.QuantumFieldTheory.MassiveLittleGroup
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenSpinCoverParent
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# QF-02 · The future massive momentum orbit and the standard spin boost

The spatial coordinates are in Atlas order (z, x, y). The chart is equivariant
for the actual Physlib spin covering. The normalized positive Hermitian
square root of the momentum matrix lifts the standard boost from rest and
depends continuously on spatial momentum. The mass is strictly positive.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MatrixGroups Lorentz Lorentz.Vector Lorentz.SL2C
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Spin" => SL(2, ℂ)

/-- Energy in the future mass shell, in units with light speed one. -/
noncomputable def wignerMassiveEnergy (m : ℝ) (p : V3) : ℝ :=
  Real.sqrt (m ^ 2 + ‖p‖ ^ 2)

/-- The positive-energy chart of the real four-momentum shell. -/
noncomputable def wignerMassiveMomentum (m : ℝ) (p : V3) : Lorentz.Vector 3 :=
  ⟨Sum.elim (fun _ => wignerMassiveEnergy m p) ![p 1, p 2, p 0]⟩

/-- The induced spin action in spatial coordinates. -/
noncomputable def wignerMassiveSpatialAction (m : ℝ) (g : Spin) (p : V3) : V3 :=
  WithLp.toLp 2 (fun j => (toLorentzGroup g • wignerMassiveMomentum m p)
    (weinbergWittenSpinIndices j.succ))

/-- Matrix of the rotation-free boost, with Pauli signs as in Physlib. -/
noncomputable def wignerMassiveBoostMatrix (m : ℝ) (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := wignerMassiveEnergy m p + m
  let D := Real.sqrt (2 * m * t)
  !![↑((t - p 0) / D), ⟨-p 1 / D, p 2 / D⟩;
    ⟨-p 1 / D, -p 2 / D⟩, ↑((t + p 0) / D)]








/-- Spatial parametrization of the full future mass shell, invariant under the spin cover. -/
theorem wigner_massive_shell_equivariance {m : ℝ} (hm : 0 < m) :
    (∀ p : V3, 0 < (wignerMassiveMomentum m p).timeComponent ∧
      ⟪wignerMassiveMomentum m p, wignerMassiveMomentum m p⟫ₘ = m ^ 2) ∧
    (∀ v : Lorentz.Vector 3, 0 < v.timeComponent → ⟪v, v⟫ₘ = m ^ 2 →
      ∃! p : V3, wignerMassiveMomentum m p = v) ∧
    ∀ (g : Spin) (p : V3), wignerMassiveMomentum m (wignerMassiveSpatialAction m g p) =
      toLorentzGroup g • wignerMassiveMomentum m p := by
  sorry

/-- The actual action admits a continuous, explicitly normalized Hermitian section from rest. -/
theorem wigner_massive_standard_boost_section {m : ℝ} (hm : 0 < m) :
    ∃ b : V3 → Spin, Continuous b ∧
      (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
      (∀ p : V3, (b p).valᴴ = (b p).val) ∧
      ∀ p : V3, wignerMassiveSpatialAction m (b p) 0 = p := by
  sorry

/-- The spatial chart carries the actual spin-group action, and the standard
boost reaches every future momentum from the rest point. -/
theorem wigner_massive_spin_orbit {m : ℝ} (hm : 0 < m) :
    ∃ action : MulAction Spin V3,
      letI := action
      (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
      ∃ b : V3 → Spin, Continuous b ∧ ∀ p : V3, b p • (0 : V3) = p := by
  sorry

end Coelestis.QuantumFieldTheory
