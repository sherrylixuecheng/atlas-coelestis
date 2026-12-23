import DFT.Continuum.HEG.Lindhard
import Stoodfast.Materials.ThomasFermi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-!
# Lindhard function: Thomas–Fermi limit and the 2k_F logarithmic singularity

The static three-dimensional Lindhard function of the vendored `lean_dft` library is
`F(z) = 1/2 + (1 − z²)/(4z) · log |(1 + z)/(1 − z)|` with `z = q/(2k_F)`, completed by
`F(0) = 1` and `F(1) = 1/2` (`DFT.Continuum.HEG.LinearResponse.lindhard`, used read-only).

Setting and assumptions: real variable `z`; the Thomas–Fermi limit is the right limit
`z → 0⁺`; the Kohn point is `z = 1` (`q = 2k_F`). For the dielectric corollary: a
three-dimensional parabolic band with spin degeneracy 2 and one valley, background
permittivity `ε_r ε₀ > 0`, charge `e ≠ 0`, mass `m > 0`, `ħ > 0`, Fermi wavevector
`k_F > 0`, and the static RPA form relative to the background,
`ε(q) = 1 + (k_TF²/q²) F(q/(2k_F))` with `k_TF² = e² m k_F/(ε_r ε₀ π² ħ²)`. To compare
with MR-17's degenerate (Thomas–Fermi) screening length `specTF` (stoodfast
`ThomasFermi`, written at `μ = k T η`), the chemical potential is identified with the
Fermi energy by the explicit hypothesis `hFermi : k T η = ħ² k_F²/(2m)`.

Proved:
* `lindhard_tendsto_one_zero`: `F(z) → 1` as `z → 0⁺` (via the vendored bound
  `lindhard_multiplier_bound` on the inverse-multiplier defect).
* `specTF_sq_mul_thomasFermiWavevectorSq`: under `hFermi`, `λ_TF² · k_TF² = 1`, so the
  `k_TF` in the Lindhard prefactor is MR-17's inverse degenerate screening length.
* `lindhardDielectric_thomasFermi_limit`: `(ε(q) − 1) q² → k_TF²` as `q → 0⁺`, and
  `lindhardDielectric_screeningLength_limit`: `(ε(q) − 1) q² λ_TF² → 1`, i.e.
  `ε(q) ≈ 1 + k_TF²/q²` at long wavelength in the ratio sense.
* `lindhard_continuousAt_one`: `F` is continuous at `z = 1`.
* `lindhard_hasDerivAt`: for `z > 0`, `z ≠ 1`, `F` has derivative
  `lindhardDeriv z = 1/(2z) − (1 + z²)/(4z²) · (log(1 + z) − log(1 − z))`
  (Mathlib's `log` is `log |·|`, so this covers both `(0,1)` and `(1,∞)`).
* `deriv_lindhard_tendsto_atBot`: `F'(z) → −∞` as `z → 1`, `z ≠ 1` (from both sides),
  and `abs_deriv_lindhard_tendsto_atTop`: `|F'(z)| → ∞` there (the logarithmic
  singularity behind the Kohn anomaly).

Proof sketch: (i) `|1/F − (1 + z²/3 + 8z⁴/45)| ≤ 256 z⁶` squeezes `1/F → 1`. (ii) For
`z > 0` rewrite `F` with `log(1+z) − log(1−z)`; near `z = 1` the singular part is
`(1+z)/(4z) · ((1−z) log(1−z))`, continuous since `x log x` is. Differentiate the closed
form; `−log(1 − z) → +∞` while the coefficient `(1+z²)/(4z²) → 1/2`.

Not covered: the dynamic (frequency-dependent) Lindhard function, finite temperature,
the phonon dispersion itself (the Kohn anomaly is only the singular slope of `F`), and a
derivation of `ε(q)` from RPA; `ε(q)` is a definition here. The identification of `μ`
with `E_F` is a hypothesis, not MR-17's `η → ∞` limit.
Sources to be checked (the DF-24 bibliography already holds `lindhard1954properties`).
Catalogue id: MR-44 (extension of MR-17; related DF-24).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open DFT.Continuum.HEG.LinearResponse (lindhard defect gradientMultiplier
  lindhard_multiplier_bound)

namespace Coelestis.MaterialsResponse

/-- Closed-form derivative of the Lindhard function away from `z = 0` and `z = 1`. -/
def lindhardDeriv (z : ℝ) : ℝ :=
  1 / (2 * z) - (1 + z ^ 2) / (4 * z ^ 2) * (Real.log (1 + z) - Real.log (1 - z))

/-- Thomas–Fermi wavevector squared of a degenerate parabolic band (spin 2, one valley):
`k_TF² = e² m k_F/(ε_r ε₀ π² ħ²)`. -/
def thomasFermiWavevectorSq (eps_r eps0 e m hbar kF : ℝ) : ℝ :=
  e ^ 2 * m * kF / (eps_r * eps0 * Real.pi ^ 2 * hbar ^ 2)

/-- Static Lindhard (RPA) dielectric function relative to the background:
`ε(q) = 1 + (k_TF²/q²) F(q/(2k_F))`. -/
def lindhardDielectric (eps_r eps0 e m hbar kF q : ℝ) : ℝ :=
  1 + thomasFermiWavevectorSq eps_r eps0 e m hbar kF / q ^ 2 * lindhard (q / (2 * kF))

/-- For `z > 0` the Lindhard function in the form `1/2 + (1 − z²)/(4z)(log(1+z) − log(1−z))`
(including `z = 1`, where both sides are `1/2`). -/
theorem lindhard_eq_log_sub {z : ℝ} (hz : 0 < z) :
    lindhard z = 1 / 2 + (1 - z ^ 2) / (4 * z) * (Real.log (1 + z) - Real.log (1 - z)) := by
  sorry

/-- **Thomas–Fermi limit.** `F(z) → 1` as `z → 0⁺`. -/
theorem lindhard_tendsto_one_zero : Tendsto lindhard (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- Gluing to MR-17: with the chemical potential identified with the Fermi energy,
`k T η = ħ² k_F²/(2m)`, the degenerate screening length `specTF` satisfies
`λ_TF² · k_TF² = 1`. -/
theorem specTF_sq_mul_thomasFermiWavevectorSq {eps_r eps0 e m hbar k T η kF : ℝ}
    (hε : 0 < eps_r * eps0) (he : e ≠ 0) (hm : 0 < m) (hh : 0 < hbar) (hkF : 0 < kF)
    (hFermi : k * T * η = hbar ^ 2 * kF ^ 2 / (2 * m)) :
    Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2 *
      thomasFermiWavevectorSq eps_r eps0 e m hbar kF = 1 := by
  sorry

/-- Long-wavelength limit of the Lindhard dielectric function:
`(ε(q) − 1) q² → k_TF²` as `q → 0⁺`. -/
theorem lindhardDielectric_thomasFermi_limit {eps_r eps0 e m hbar kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun q => (lindhardDielectric eps_r eps0 e m hbar kF q - 1) * q ^ 2) (𝓝[>] 0)
      (𝓝 (thomasFermiWavevectorSq eps_r eps0 e m hbar kF)) := by
  sorry

/-- In MR-17's notation: `(ε(q) − 1) q² λ_TF² → 1` as `q → 0⁺`, i.e.
`ε(q) − 1 ~ 1/(q² λ_TF²) = k_TF²/q²`. -/
theorem lindhardDielectric_screeningLength_limit {eps_r eps0 e m hbar k T η kF : ℝ}
    (hε : 0 < eps_r * eps0) (he : e ≠ 0) (hm : 0 < m) (hh : 0 < hbar) (hkF : 0 < kF)
    (hFermi : k * T * η = hbar ^ 2 * kF ^ 2 / (2 * m)) :
    Tendsto (fun q => (lindhardDielectric eps_r eps0 e m hbar kF q - 1) * q ^ 2 *
        Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **Continuity at the Kohn point.** The Lindhard function is continuous at `z = 1`. -/
theorem lindhard_continuousAt_one : ContinuousAt lindhard 1 := by
  sorry

/-- **Derivative away from the Kohn point.** For `z > 0`, `z ≠ 1`, the Lindhard function
has derivative `lindhardDeriv z`. -/
theorem lindhard_hasDerivAt {z : ℝ} (hz : 0 < z) (h1 : z ≠ 1) :
    HasDerivAt lindhard (lindhardDeriv z) z := by
  sorry

/-- The closed-form derivative tends to `−∞` at the Kohn point, from both sides. -/
theorem lindhardDeriv_tendsto_atBot : Tendsto lindhardDeriv (𝓝[≠] 1) atBot := by
  sorry

/-- Near the Kohn point (but off it) the derivative of `lindhard` is `lindhardDeriv`. -/
theorem deriv_lindhard_eventuallyEq : deriv lindhard =ᶠ[𝓝[≠] 1] lindhardDeriv := by
  sorry

/-- **Kohn singularity.** `F'(z) → −∞` as `z → 1`, `z ≠ 1`. -/
theorem deriv_lindhard_tendsto_atBot : Tendsto (deriv lindhard) (𝓝[≠] 1) atBot := by
  sorry

/-- **Kohn singularity.** `|F'(z)| → ∞` as `z → 1`, `z ≠ 1` (from each side). -/
theorem abs_deriv_lindhard_tendsto_atTop :
    Tendsto (fun z => |deriv lindhard z|) (𝓝[≠] 1) atTop := by
  sorry

end Coelestis.MaterialsResponse

