import CoelestisStatements.Intermolecular.BornSolvation
import CoelestisStatements.Intermolecular.OnsagerReactionField

/-!
# COSMO dielectric scaling (IM-10) (statement)

In the conductor-like screening model (COSMO) of Klamt and Schüürmann (1993) the solute sits in a
cavity whose surface is first treated as a perfect conductor (`ε = ∞`); the screening charges of a
real dielectric of relative permittivity `ε` are then approximated by scaling the conductor
charges with

  `f(ε) = (ε − 1) / (ε + x)`,

where `x ≥ 0` is an empirical offset. This file proves the algebraic facts that make this scaling
an interpolation between the classical continuum results:

* `x = 0` gives the Born factor `1 − 1/ε` exactly, and the Born solvation energy of IM-07 is
  `ΔG_solv = −(q² / (8π ε₀ a)) · f₀(ε)`;
* `x = ½` gives the Onsager dipole factor `2(ε − 1)/(2ε + 1)` exactly, and the Onsager
  reaction-field coefficient of IM-09 is `R = f_{1/2}(ε) · μ / (4π ε₀ a³)`;
* `f(1) = 0` (no screening in vacuum);
* for `x ≥ 0`, `f` is strictly increasing on `ε ≥ 1` (its derivative is `(1 + x)/(ε + x)²`);
* `f(ε) → 1` as `ε → ∞` (the conductor limit, which is what COSMO computes first);
* for `ε ≥ 1` the two classical choices differ by
  `f₀(ε) − f_{1/2}(ε) = (ε − 1) / (2ε² + ε)`, and `|f₀(ε) − f_{1/2}(ε)| ≤ 1/(2ε)`.

Setting and assumptions: `ε` and `x` are real numbers; the domain `ε ≥ 1`, `x ≥ 0` is stated
where it is needed (then `ε + x > 0`). The definitions of the Born and Onsager quantities are
reused from `Coelestis.Intermolecular.BornSolvation` (IM-07) and
`Coelestis.Intermolecular.OnsagerReactionField` (IM-09).

Not covered:
* the COSMO boundary-element problem itself (cavity construction, surface segmentation, the
  conductor screening charges `q* = −A⁻¹ Φ`, outlying charge corrections), its energy gradient,
  and COSMO-RS;
* any claim about how good the scaling is for a real solute and cavity, or which `x` to choose;
  only the two exact classical limits (Born for a point charge, Onsager for a point dipole in a
  sphere) and the size of their difference are proved.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Intermolecular/COSMOScaling.lean` under the same names.
-/

open Filter Topology Set Real

namespace Coelestis.Intermolecular

/-- COSMO dielectric scaling function `f_x(ε) = (ε − 1)/(ε + x)`; Klamt and Schüürmann use
`x = ½`, and `x = 0` is also common. -/
noncomputable def cosmoScaling (x ε : ℝ) : ℝ :=
  (ε - 1) / (ε + x)

/-- With `x = 0` the scaling is the Born factor `1 − 1/ε`. -/
theorem cosmoScaling_zero {ε : ℝ} (hε : ε ≠ 0) : cosmoScaling 0 ε = 1 - 1 / ε := by
  sorry

/-- With `x = 0` the scaling reproduces the Born solvation energy of IM-07 exactly:
`ΔG_solv = −(q² / (8π ε₀ a)) · f₀(ε)`. -/
theorem bornSolvationEnergy_eq_cosmoScaling (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε)
    (ha : 0 < a) :
    bornSolvationEnergy q ε₀ ε a = -(q ^ 2 / (8 * π * ε₀ * a)) * cosmoScaling 0 ε := by
  sorry

/-- With `x = ½` the scaling is the Onsager dipole factor `2(ε − 1)/(2ε + 1)`. -/
theorem cosmoScaling_half {ε : ℝ} (hε : 2 * ε + 1 ≠ 0) :
    cosmoScaling (1 / 2) ε = 2 * (ε - 1) / (2 * ε + 1) := by
  sorry

/-- With `x = ½` the scaling reproduces the Onsager reaction-field coefficient of IM-09 exactly:
`R = f_{1/2}(ε) · μ / (4π ε₀ a³)`. -/
theorem onsagerReactionCoeff_eq_cosmoScaling (μ : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (ha : 0 < a) :
    onsagerReactionCoeff μ ε₀ ε a = cosmoScaling (1 / 2) ε * (μ / (4 * π * ε₀ * a ^ 3)) := by
  sorry

/-- No screening in vacuum: `f_x(1) = 0`. -/
theorem cosmoScaling_one (x : ℝ) : cosmoScaling x 1 = 0 := by
  sorry

/-- For `x ≥ 0`, the scaling is strictly increasing in `ε` on `[1, ∞)`. -/
theorem cosmoScaling_strictMonoOn {x : ℝ} (hx : 0 ≤ x) :
    StrictMonoOn (cosmoScaling x) (Ici 1) := by
  sorry

/-- **Conductor limit.** `f_x(ε) → 1` as `ε → ∞`, for every offset `x`. -/
theorem cosmoScaling_tendsto_one (x : ℝ) :
    Tendsto (cosmoScaling x) atTop (𝓝 1) := by
  sorry

/-- For `ε ≥ 1` the Born and Onsager scalings differ by exactly `(ε − 1)/(2ε² + ε)`. -/
theorem cosmoScaling_zero_sub_half {ε : ℝ} (hε : 1 ≤ ε) :
    cosmoScaling 0 ε - cosmoScaling (1 / 2) ε = (ε - 1) / (2 * ε ^ 2 + ε) := by
  sorry

/-- For `ε ≥ 1` the Born (`x = 0`) and Onsager (`x = ½`) scalings differ by at most `1/(2ε)`. -/
theorem abs_cosmoScaling_zero_sub_half_le {ε : ℝ} (hε : 1 ≤ ε) :
    |cosmoScaling 0 ε - cosmoScaling (1 / 2) ε| ≤ 1 / (2 * ε) := by
  sorry

end Coelestis.Intermolecular
