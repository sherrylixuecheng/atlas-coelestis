import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium
import ChemPaperLib.Thermodynamics.IdealSolutionMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EG-07 · Köhler theory of cloud-droplet activation (statement)

**Theory.** (Köhler 1936.) A cloud droplet forms on a soluble aerosol particle. Two effects set the
water vapour pressure over a solution droplet of radius `r`: curvature raises it (Kelvin equation,
PT-01, `p₀ exp(2 γ v_m / (r R T))`) and the dissolved solute lowers it (Raoult's law, TH-08, factor
`x_w`, the water mole fraction). The equilibrium saturation ratio `S = p / p₀` is therefore
`ln S = A / r + ln x_w`, with `A = 2 γ v_m / (R T)`. With `n_w = (4/3) π r³ / v_m` moles of water and
`n_s` moles of solute, `x_w = 1 / (1 + B / r³)`, `B = 3 n_s v_m / (4 π)`, so exactly
`ln S = A / r - ln(1 + B / r³)`, and in the dilute limit the familiar Köhler curve
`ln S = A / r - B / r³`.
For `A, B > 0` this log-saturation curve has a single maximum, at the critical radius
`r_c = √(3 B / A)`, with critical log-saturation `L_c = ln S_c = √(4 A³ / (27 B))`. Here `S` is the
saturation ratio `p / p₀`, so the critical saturation ratio is `S_c = exp L_c`; if supersaturation is
written as the excess `s = S - 1`, its threshold is `S_c - 1`. The curve rises on `(0, r_c]` and falls
on `[r_c, ∞)`. A droplet in an environment with saturation ratio `S > S_c` can find no equilibrium
and grows without bound (activation).

**Setting.** Real numbers. Spherical droplet, constant temperature, surface tension `γ` and molar
volume `v_m` of water (incompressible), a fixed amount `n_s` of fully dissolved ideal solute, droplet
volume equal to the water volume. The Kelvin factor is Stoodfast's `kelvinPressure` (the form also used
in PT-01.11) and the Raoult factor is FormalChem's `moleFraction` (TH-08), both from `vendor/`.
`p₀` is the flat-surface vapour pressure of pure water. The analysis of the maximum and the activation
theorem use the dilute curve `A / r - B / r³` with `A, B` as free positive parameters, as in the catalogue
entry; `kohler_dilute_error` bounds its distance from the exact curve by `(B / r³)²`.
Activation is stated for a droplet growing by the diffusional (Maxwell) law
`r dr/dt = D(t) (S - S_eq(r))` with any growth coefficient bounded below, `D(t) ≥ D₀ > 0`, and a constant
environmental saturation ratio `S`; the growth law is an explicit hypothesis, not derived.

**Not covered here.** Surface-active organics (size-dependent `γ`), partial solubility and
non-ideal (activity-coefficient) solutions, the volume of the solute and dissociation (van 't Hoff
factor, absorbed into `n_s`), the critical point of the exact (non-dilute) curve, the stable haze
equilibrium for `S < S_c`, the derivation of the growth law (vapour diffusion, latent heat), finite
vapour supply (`S` changing as droplets grow), and growth kinetics generally.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Environmental/KohlerActivation.lean` under the same names.
Catalogue id EG-07 (propositions EG-07.1–EG-07.10).
-/

namespace Coelestis.Environmental

open Real Set Filter Topology
open ChemPaperLib.Thermodynamics.IdealSolutionMixing (moleFraction)


/-- Kelvin (curvature) coefficient `A = 2 γ v_m / (R T)` of the Köhler curve: `γ` the surface tension
of the droplet, `v_m` the molar volume of liquid water, `R T` the molar thermal energy. -/
noncomputable def kohlerA (γ Vm R T : ℝ) : ℝ := 2 * γ * Vm / (R * T)

/-- Raoult (solute) coefficient `B = 3 n_s v_m / (4 π)` of the Köhler curve: `n_s` moles of fully
dissolved, non-dissociating solute (multiply by the van 't Hoff factor for a dissociating salt). -/
noncomputable def kohlerB (ns Vm : ℝ) : ℝ := 3 * ns * Vm / (4 * π)

/-- Moles of water `n_w = (4/3) π r³ / v_m` in a spherical droplet of radius `r`, taking the droplet
volume to be the water volume (solute volume neglected). -/
noncomputable def dropletWaterAmount (Vm r : ℝ) : ℝ := 4 / 3 * π * r ^ 3 / Vm

/-- The Köhler curve in its standard dilute form: equilibrium `ln S(r) = A / r - B / r³`. -/
noncomputable def kohlerLogSaturation (A B r : ℝ) : ℝ := A / r - B / r ^ 3

/-- Critical (activation) radius `r_c = √(3 B / A)`. -/
noncomputable def kohlerCriticalRadius (A B : ℝ) : ℝ := √(3 * B / A)

/-- Critical log-supersaturation `ln S_c = √(4 A³ / (27 B))`. -/
noncomputable def kohlerCriticalLogSaturation (A B : ℝ) : ℝ := √(4 * A ^ 3 / (27 * B))

/-- **Kelvin + Raoult give the exact Köhler equation.** If the equilibrium vapour pressure over the
droplet is the Raoult factor (water mole fraction `x_w = n_w / (n_w + n_s)`, FormalChem `moleFraction`)
times the Kelvin pressure `p₀ exp(2 γ v_m / (r R T))` (Stoodfast `kelvinPressure`), then the
saturation ratio `S = p / p₀` obeys `ln S = A / r - ln(1 + B / r³)`. -/
theorem log_kohlerSaturation_eq {p p₀ γ Vm R T ns r : ℝ} (hp₀ : 0 < p₀) (hVm : 0 < Vm)
    (hns : 0 ≤ ns) (hr : 0 < r)
    (hEq : p = moleFraction ![dropletWaterAmount Vm r, ns] 0 *
      Stoodfast.Physics.Thermo.kelvinPressure p₀ γ Vm r R T) :
    log (p / p₀) = kohlerA γ Vm R T / r - log (1 + kohlerB ns Vm / r ^ 3) := by
  sorry

/-- **Dilute limit `ln S ≈ A / r - B / r³`.** For `B ≥ 0` and `r > 0` the exact log-saturation
`A / r - ln(1 + B / r³)` lies above the dilute Köhler curve by at least `0` and at most `(B / r³)²`. -/
theorem kohler_dilute_error {A B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    0 ≤ (A / r - log (1 + B / r ^ 3)) - kohlerLogSaturation A B r ∧
    (A / r - log (1 + B / r ^ 3)) - kohlerLogSaturation A B r ≤ (B / r ^ 3) ^ 2 := by
  sorry

/-- `d(ln S)/dr = -A / r² + 3 B / r⁴` for `r ≠ 0`. -/
theorem hasDerivAt_kohlerLogSaturation (A B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kohlerLogSaturation A B) (-A / r ^ 2 + 3 * B / r ^ 4) r := by
  sorry

/-- The critical radius is positive. -/
theorem kohlerCriticalRadius_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < kohlerCriticalRadius A B := by
  sorry

/-- For `A, B > 0` the only stationary radius `r > 0` of the Köhler curve is `r_c = √(3 B / A)`. -/
theorem deriv_kohlerLogSaturation_eq_zero_iff {A B r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) :
    -A / r ^ 2 + 3 * B / r ^ 4 = 0 ↔ r = kohlerCriticalRadius A B := by
  sorry

/-- The Köhler curve rises strictly on `(0, r_c]` (stable, haze side). -/
theorem kohlerLogSaturation_strictMonoOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (kohlerLogSaturation A B) (Ioc 0 (kohlerCriticalRadius A B)) := by
  sorry

/-- The Köhler curve falls strictly on `[r_c, ∞)` (unstable, activated side). -/
theorem kohlerLogSaturation_strictAntiOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictAntiOn (kohlerLogSaturation A B) (Ici (kohlerCriticalRadius A B)) := by
  sorry

/-- **Unique maximum.** For `A, B > 0`, every radius `r > 0` other than `r_c` has
`ln S(r) < ln S(r_c)`. -/
theorem kohlerLogSaturation_lt_critical {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hne : r ≠ kohlerCriticalRadius A B) :
    kohlerLogSaturation A B r < kohlerLogSaturation A B (kohlerCriticalRadius A B) := by
  sorry

/-- **Critical supersaturation.** `ln S(r_c) = √(4 A³ / (27 B))`. -/
theorem kohlerLogSaturation_criticalRadius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    kohlerLogSaturation A B (kohlerCriticalRadius A B) = kohlerCriticalLogSaturation A B := by
  sorry

/-- The equilibrium saturation ratio `S(r) = exp(A / r - B / r³)` itself has its unique maximum
`S_c = exp √(4 A³ / (27 B))` at `r_c`. -/
theorem kohlerSaturation_lt_critical {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hne : r ≠ kohlerCriticalRadius A B) :
    exp (kohlerLogSaturation A B r) < exp (kohlerCriticalLogSaturation A B) := by
  sorry

/-- **Activation.** A droplet grows by the diffusional (Maxwell) law
`r dr/dt = D(t) (S - S_eq(r))` with `S_eq(r) = exp(A / r - B / r³)`, a growth coefficient
`D(t) ≥ D₀ > 0`, and positive radius for `t ≥ 0`. If the environmental saturation ratio is
constant and exceeds the critical value, `S > S_c`, then `r(t) → ∞`. -/
theorem kohler_activation {A B S D0 : ℝ} {r D : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : exp (kohlerCriticalLogSaturation A B) < S) (hD0 : 0 < D0) (hD : ∀ t, 0 ≤ t → D0 ≤ D t)
    (hpos : ∀ t, 0 ≤ t → 0 < r t)
    (hGrowth : ∀ t, 0 ≤ t →
      HasDerivAt r (D t * (S - exp (kohlerLogSaturation A B (r t))) / r t) t) :
    Tendsto r atTop atTop := by
  sorry

end Coelestis.Environmental
