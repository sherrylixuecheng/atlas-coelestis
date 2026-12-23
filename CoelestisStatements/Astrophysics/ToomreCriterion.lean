import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# AC-37 · Toomre criterion for a thin rotating gas disk

Theory: axisymmetric tightly wound (WKB) perturbations of a thin, rotating, self-gravitating gas
disk obey the dispersion relation `ω² = κ² − 2πGΣ|k| + c_s²k²`, with epicyclic frequency `κ`,
surface density `Σ`, sound speed `c_s` and radial wavenumber `k`. The disk is locally stable
(`ω² > 0` for every `k`) exactly when Toomre's parameter `Q = c_s κ / (πGΣ)` exceeds `1`.

Setting and assumptions: the dispersion relation is taken as the model (definition
`toomreDispersion`); it is not derived from the fluid and Poisson equations. Physical
assumptions are explicit hypotheses: `0 < c_s` (`hSound`), `0 < G` (`hGrav`), `0 < Σ`
(`hDensity`) and `0 ≤ κ` (`hEpicyclic`).
Version: gas disk (`c_s`), axisymmetric WKB modes, all real wavenumbers `k`. Results: the
equivalence `(∀ k, ω²(k) > 0) ↔ Q > 1`, and at marginal stability `Q = 1` the mode
`k = πGΣ/c_s²` is neutral (`ω² = 0`).
Proof sketch: in `x = |k|`, `ω² = (c_s x − πGΣ/c_s)² + κ² − (πGΣ/c_s)²`; its minimum
`κ² − (πGΣ/c_s)²` is attained at `|k| = πGΣ/c_s²`, and it is positive iff `c_s κ > πGΣ`.
Not covered: the derivation of the dispersion relation, stellar disks (Toomre's `3.36` constant
for a Schwarzschild velocity distribution), non-axisymmetric or global modes, finite thickness.
References: Toomre (1964), doi:10.1086/147861; Goldreich and Lynden-Bell (1965),
doi:10.1093/mnras/130.2.97.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- WKB dispersion relation of axisymmetric perturbations of a thin gas disk:
`ω²(k) = κ² − 2πGΣ|k| + c_s²k²`. -/
noncomputable def toomreDispersion (cs κ G surfDensity k : ℝ) : ℝ :=
  κ ^ 2 - 2 * Real.pi * G * surfDensity * |k| + cs ^ 2 * k ^ 2

/-- Toomre's stability parameter for a gas disk, `Q = c_s κ / (πGΣ)`. -/
noncomputable def toomreQ (cs κ G surfDensity : ℝ) : ℝ :=
  cs * κ / (Real.pi * G * surfDensity)

/-- Toomre criterion: every axisymmetric mode is stable (`ω² > 0` for all `k`) iff `Q > 1`. -/
theorem toomre_stable_iff {cs κ G surfDensity : ℝ} (hSound : 0 < cs) (hGrav : 0 < G)
    (hDensity : 0 < surfDensity) (hEpicyclic : 0 ≤ κ) :
    (∀ k : ℝ, 0 < toomreDispersion cs κ G surfDensity k) ↔
      1 < toomreQ cs κ G surfDensity := by
  sorry

/-- Marginal stability: at `Q = 1` the wavenumber `k = πGΣ/c_s²` is a neutral mode. -/
theorem toomre_marginal_neutral_mode {cs κ G surfDensity : ℝ} (hSound : 0 < cs)
    (hGrav : 0 < G) (hDensity : 0 < surfDensity)
    (hMarginal : toomreQ cs κ G surfDensity = 1) :
    toomreDispersion cs κ G surfDensity (Real.pi * G * surfDensity / cs ^ 2) = 0 := by
  sorry

end Coelestis.Astrophysics
