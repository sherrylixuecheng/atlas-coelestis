import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import CoelestisStatements.NuclearPhysics.ElasticElectronPhaseSpace
import CoelestisStatements.NuclearPhysics.BohrWheelerCoulombCoefficient

/-!
# NP-21 · Cartesian final-state phase space in the laboratory

The incoming massless lepton travels along the third spatial coordinate and the target
of mass `M > 0` is at rest. The outgoing lepton momentum `q` has energy `‖q‖`, and the
outgoing target momentum `p` has energy `√(M² + ‖p‖²)`. Use the two standard on-shell final
leg factors `d³pᵢ / (2Eᵢ(2π)³)` and the overall `(2π)⁴` from conservation of four-momentum.
Spatial conservation uses the exact Dirac measure pulled back by the affine reflection
`p ↦ k − q − p`. In the lab the energy constraint is regularized by the normalized box
of width `2ε`.

Integrating the recoil Dirac measure and using the Euclidean polar disintegration of volume
produces `labPhaseSpaceBox` as the angular density at each `ε > 0`, tested against arbitrary
measurable nonnegative functions on directions. The radial shell limit can then be taken
by NP-21.11. The energy constraint also bounds the radial support uniformly in direction.
Dominated convergence then gives the integrated shell limit against every nonnegative
measurable angular weight with finite surface integral. The on-shell leg factors are inputs,
and the energy regulator is defined in the lab frame.

Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.NuclearPhysics

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Scattering variable for a unit direction `ω` and a beam along coordinate 2. -/
noncomputable def labHalfAngleSq (ω : V3) : ℝ := (1 - ω 2) / 2

/-- Positive on-shell energy of a recoil particle with spatial momentum `p`. -/
noncomputable def labCartesianTargetEnergy (M : ℝ) (p : V3) : ℝ :=
  Real.sqrt (M ^ 2 + ‖p‖ ^ 2)

/-- Normalized laboratory box on energy defect. -/
noncomputable def labEnergyBox (ε d : ℝ) : ℝ :=
  if |d| < ε then (2 * ε)⁻¹ else 0

/-- Cartesian two-particle phase space at finite energy regulator, integrated against a
nonnegative angular weight. The spatial four-momentum constraint uses the pushforward
of the residual zero Dirac measure under the inverse affine reflection. -/
noncomputable def labCartesianPhaseSpaceBox (M E ε : ℝ) (W : V3 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : V3, ∫⁻ p : V3,
    ENNReal.ofReal ((2 * Real.pi) ^ 4 *
      labEnergyBox ε (‖q‖ + labCartesianTargetEnergy M p - (E + M)) /
      (((2 * Real.pi) ^ 3 * (2 * ‖q‖)) *
        ((2 * Real.pi) ^ 3 * (2 * labCartesianTargetEnergy M p)))) *
      W (‖q‖⁻¹ • q)
    ∂(Measure.map (fun r : V3 => EuclideanSpace.single 2 E - q - r) (Measure.dirac 0))

/-- At positive regulator, exact elimination of the spatial recoil and spherical
disintegration give the existing radial box as the angular density of Cartesian phase space. -/
theorem lab_cartesian_phase_space_box_eq_radial (M E ε : ℝ) (hM : 0 < M) (hε : 0 < ε)
    (W : V3 → ℝ≥0∞) (hW : Measurable W) :
    labCartesianPhaseSpaceBox M E ε W =
      ∫⁻ ω, (ENNReal.ofReal (labPhaseSpaceBox M E (labHalfAngleSq ω) ε)) * W ω
        ∂sphereMeasure := by
  sorry

/-- The laboratory radial box density has a direction-independent upper bound for
`0 < ε ≤ M/2`, including the forward and backward directions. -/
theorem lab_phase_space_box_uniform_bound (M E s ε : ℝ) (hM : 0 < M) (hE : 0 < E)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) (hSmall : ε ≤ M / 2) :
    labPhaseSpaceBox M E s ε ≤
      (E + 2 * M) / (16 * Real.pi ^ 2 * M) * ((2 * E + 3 * M) / M) := by
  sorry

/-- The spatially constrained Cartesian phase space converges against every measurable
nonnegative angular weight of finite surface integral to the recoil density on the sphere. -/
theorem lab_cartesian_phase_space_box_tendsto (M E : ℝ) (hM : 0 < M) (hE : 0 < E)
    (W : V3 → ℝ≥0∞) (hW : Measurable W) (hInt : (∫⁻ ω, W ω ∂sphereMeasure) ≠ ∞) :
    Tendsto (fun ε => labCartesianPhaseSpaceBox M E ε W) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal ((E / (1 + 2 * E * labHalfAngleSq ω / M)) ^ 2 /
        (16 * Real.pi ^ 2 * M * E)) * W ω ∂sphereMeasure)) := by
  sorry

end Coelestis.NuclearPhysics
