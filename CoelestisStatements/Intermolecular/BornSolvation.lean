import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Stoodfast.Physics.Electromagnetism.Electrostatics

/-!
# Born solvation energy (IM-07)

Born (1920) modelled an ion as a conducting sphere of radius `a` carrying charge `q`, immersed in
a uniform dielectric continuum of relative permittivity `ε`. The vacuum permittivity is `ε₀`.
Outside the sphere the field is the Coulomb field `E(r) = q / (4π ε₀ ε r²)`, and inside the
conductor it vanishes. The electrostatic self-energy is the field energy stored outside the
sphere,

  `W(ε) = ∫_a^∞ (ε₀ ε / 2) E(r)² 4π r² dr`,

an improper integral, written here as a Lebesgue integral over the half-line `Ioi a`. Its value
is `W(ε) = q² / (8π ε₀ ε a)`. The Born solvation free energy is the work of moving the ion from
vacuum (`ε = 1`) into the dielectric:

  `ΔG_solv = W(ε) − W(1) = −(q² / (8π ε₀ a)) (1 − 1/ε)`.

It is negative exactly when the ion is charged and `ε > 1`, and it decreases as `ε` grows.

Setting and assumptions: SI-style units with `ε₀ > 0`, radius `a > 0`, relative permittivity
`ε ≥ 1`; any real charge `q`. The Coulomb field is the vendored
`Stoodfast.Physics.EM.coulombField` with absolute permittivity `ε₀ ε`.

Not covered:
* the solvent is a linear, isotropic, homogeneous dielectric continuum (no molecular structure,
  no nonlocal or frequency-dependent response);
* no dielectric saturation near the ion, and no electrostriction;
* the cavity radius `a` is an input; how to choose it (ionic, Born or empirically fitted radii)
  is outside the model, as are non-electrostatic (cavitation, dispersion) contributions and the
  entropy/enthalpy split of `ΔG_solv`.
-/

open MeasureTheory Set Real

namespace Coelestis.Intermolecular

/-- Radial integrand of the field energy outside the ion: the energy density
`(ε₀ ε / 2) E(r)²` times the area `4π r²` of the spherical shell at radius `r`. -/
noncomputable def bornFieldEnergyDensity (q ε₀ ε r : ℝ) : ℝ :=
  (ε₀ * ε / 2) * Stoodfast.Physics.EM.coulombField q (ε₀ * ε) r ^ 2 * (4 * π * r ^ 2)

/-- Electrostatic self-energy of a charged conducting sphere of radius `a` in a dielectric of
relative permittivity `ε`: the field energy `∫_a^∞ (ε₀ ε / 2) E(r)² 4π r² dr`. -/
noncomputable def bornSelfEnergy (q ε₀ ε a : ℝ) : ℝ :=
  ∫ r in Ioi a, bornFieldEnergyDensity q ε₀ ε r

/-- Born solvation free energy: the self-energy in the dielectric minus that in vacuum. -/
noncomputable def bornSolvationEnergy (q ε₀ ε a : ℝ) : ℝ :=
  bornSelfEnergy q ε₀ ε a - bornSelfEnergy q ε₀ 1 a

/-- The field-energy integrand is integrable on the exterior `(a, ∞)` of the ion. -/
theorem bornFieldEnergyDensity_integrableOn (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀)
    (hε : 1 ≤ ε) (ha : 0 < a) :
    IntegrableOn (bornFieldEnergyDensity q ε₀ ε) (Ioi a) := by
  sorry

/-- **Born self-energy.** The field energy outside the sphere is `q² / (8π ε₀ ε a)`. -/
theorem bornSelfEnergy_eq (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε) (ha : 0 < a) :
    bornSelfEnergy q ε₀ ε a = q ^ 2 / (8 * π * ε₀ * ε * a) := by
  sorry

/-- **Born solvation energy.** `ΔG_solv = −(q² / (8π ε₀ a)) (1 − 1/ε)`. -/
theorem bornSolvationEnergy_eq (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε) (ha : 0 < a) :
    bornSolvationEnergy q ε₀ ε a = -(q ^ 2 / (8 * π * ε₀ * a)) * (1 - 1 / ε) := by
  sorry

/-- Solvation is favourable (`ΔG_solv < 0`) exactly when the ion is charged and the medium is
more polarizable than vacuum (`ε > 1`). -/
theorem bornSolvationEnergy_neg_iff (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε)
    (ha : 0 < a) :
    bornSolvationEnergy q ε₀ ε a < 0 ↔ 1 < ε ∧ q ≠ 0 := by
  sorry

/-- `ΔG_solv` is antitone in `ε` on `[1, ∞)`: larger relative permittivity lowers the predicted energy. -/
theorem bornSolvationEnergy_antitoneOn (q : ℝ) {ε₀ a : ℝ} (hε₀ : 0 < ε₀) (ha : 0 < a) :
    AntitoneOn (fun ε => bornSolvationEnergy q ε₀ ε a) (Ici 1) := by
  sorry

/-- For a charged ion `ΔG_solv` is strictly decreasing in `ε` on `[1, ∞)`. -/
theorem bornSolvationEnergy_strictAntiOn {q ε₀ a : ℝ} (hq : q ≠ 0) (hε₀ : 0 < ε₀) (ha : 0 < a) :
    StrictAntiOn (fun ε => bornSolvationEnergy q ε₀ ε a) (Ici 1) := by
  sorry

end Coelestis.Intermolecular
