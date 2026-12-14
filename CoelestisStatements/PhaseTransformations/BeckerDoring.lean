import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PT-06 · Becker–Döring nucleation: critical cluster, barrier and Zeldovich factor (statement)

**Theory.** In the Becker–Döring (1935) theory of nucleation, a cluster of `n` molecules of the new
phase has formation free energy
`ΔG(n) = −nΔμ + σn^{2/3}`,
where `Δμ > 0` is the chemical-potential gain per molecule transferred to the new phase and
`σn^{2/3}` the surface free energy (`σ > 0` absorbs the shape factor and the interfacial energy).
Its only critical point on `n > 0` is the critical size `n* = (2σ/(3Δμ))³`, the barrier is
`ΔG* = ΔG(n*) = 4σ³/(27Δμ²)`, and `ΔG″(n*) = −9Δμ⁴/(8σ³) < 0`. Expanding
`ΔG` to second order about `n*`, the Zeldovich factor
`Z = √(−ΔG″(n*)/(2πkT))`
is the inverse of the Gaussian integral `∫ exp(ΔG″(n*)(n − n*)²/(2kT)) dn` over the real line,
and equals the textbook form `√(ΔG*/(3πkT n*²))`. The steady-state nucleation rate is
`J = Zβ*N exp(−ΔG*/kT)`, recorded here as a definition.

**Setting.** Real numbers; the cluster size `n` is treated as a continuous variable and
`n^{2/3}` is `Real.rpow`. `0 < σ` and `0 < Δμ` are explicit hypotheses of every theorem about
`ΔG`, and `0 < kT` of the Gaussian-integral theorems; none is built into the definitions. The
Zeldovich factor is defined for any curvature `c` and thermal energy `kT`, and the general
Gaussian-integral theorem assumes `c < 0`; the cluster version takes `c = ΔG″(n*)`, the second
derivative of `ΔG` at `n*` as computed by Mathlib's `deriv`. The integral runs over all of `ℝ`,
as in the usual saddle-point (Gaussian) approximation.

**Not covered here.** The derivation of `Z` and of `J` from the Becker–Döring master equation
(the discrete cluster-population kinetics, the steady-state flux and the sum-to-integral and
saddle-point approximations that reduce it to the Gaussian integral): `J` is only a definition,
and the Gaussian integral is stated as an identity, not derived as the limit of the discrete
steady-state flux. Also not covered: the attachment rate `β*` and its microscopic models,
time lags and transient nucleation, size-dependent `σ`, the error of the quadratic expansion of
`ΔG` about `n*`, and the undersaturated case `Δμ ≤ 0`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/BeckerDoring.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real MeasureTheory

/-- Free energy of formation of a cluster of `n` molecules, with chemical-potential gain `Δμ`
per molecule and surface coefficient `σ` (surface energy `σn^{2/3}`): `−nΔμ + σn^{2/3}`. -/
noncomputable def clusterFreeEnergy (σ Δμ n : ℝ) : ℝ :=
  -(n * Δμ) + σ * n ^ ((2 : ℝ) / 3)

/-- Critical cluster size `n* = (2σ/(3Δμ))³`. -/
noncomputable def clusterCriticalSize (σ Δμ : ℝ) : ℝ := (2 * σ / (3 * Δμ)) ^ 3

/-- Cluster nucleation barrier `ΔG* = 4σ³/(27Δμ²)`. -/
noncomputable def clusterBarrier (σ Δμ : ℝ) : ℝ := 4 * σ ^ 3 / (27 * Δμ ^ 2)

/-- Zeldovich factor `Z = √(−c/(2πkT))` for curvature `c = ΔG″(n*)` of the free energy at the
critical size and thermal energy `kT`. -/
noncomputable def zeldovichFactor (c kT : ℝ) : ℝ := √(-c / (2 * π * kT))

/-- Becker–Döring steady-state nucleation rate `J = Zβ*N exp(−ΔG*/kT)`, with Zeldovich factor
`Z`, attachment rate `β*` at the critical size, number density `N` of nucleation sites, barrier
`ΔG*` and thermal energy `kT`. This is a definition, not derived here. -/
noncomputable def beckerDoringRate (Z β N ΔGstar kT : ℝ) : ℝ := Z * β * N * exp (-ΔGstar / kT)

/-- **Critical size.** On `n > 0`, the derivative of `ΔG` vanishes at `n` exactly when
`n = (2σ/(3Δμ))³`: the critical size is the unique positive critical point. -/
theorem hasDerivAt_clusterFreeEnergy_zero_iff {σ Δμ n : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergy σ Δμ) 0 n ↔ n = clusterCriticalSize σ Δμ := by
  sorry

/-- **Barrier.** The free energy at the critical size is `4σ³/(27Δμ²)`. -/
theorem clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) = clusterBarrier σ Δμ := by
  sorry

/-- **Curvature at the critical size.** The first derivative of `ΔG` has derivative
`ΔG″(n*) = −9Δμ⁴/(8σ³)` at the critical size. -/
theorem hasDerivAt_deriv_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) :
    HasDerivAt (deriv (clusterFreeEnergy σ Δμ)) (-(9 * Δμ ^ 4) / (8 * σ ^ 3))
      (clusterCriticalSize σ Δμ) := by
  sorry

/-- **Negative curvature at the critical size.** `ΔG″(n*) < 0`. -/
theorem deriv_deriv_clusterFreeEnergy_criticalSize_neg {σ Δμ : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) :
    deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) < 0 := by
  sorry

/-- **Gaussian integral.** For curvature `c < 0` and `kT > 0`, the integral over the real line of
`exp(c(n − n₀)²/(2kT))` is the inverse of the Zeldovich factor `√(−c/(2πkT))`. -/
theorem integral_exp_quadratic_eq_inv_zeldovichFactor {c kT : ℝ} (hc : c < 0) (hkT : 0 < kT)
    (n₀ : ℝ) :
    ∫ n : ℝ, exp (c * (n - n₀) ^ 2 / (2 * kT)) = (zeldovichFactor c kT)⁻¹ := by
  sorry

/-- **Zeldovich factor of the cluster free energy.** With `c = ΔG″(n*)` the second derivative of
`ΔG` at the critical size, the Gaussian integral `∫ exp(ΔG″(n*)(n − n*)²/(2kT)) dn` over the
real line is the inverse of `Z = √(−ΔG″(n*)/(2πkT))`. -/
theorem integral_clusterFreeEnergy_gaussian_eq_inv_zeldovichFactor {σ Δμ kT : ℝ} (hσ : 0 < σ)
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) :
    ∫ n : ℝ, exp (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) *
        (n - clusterCriticalSize σ Δμ) ^ 2 / (2 * kT)) =
      (zeldovichFactor (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ))
        kT)⁻¹ := by
  sorry

/-- **Textbook form of the Zeldovich factor.** `Z = √(ΔG*/(3πkT n*²))`. -/
theorem zeldovichFactor_eq_sqrt_barrier {σ Δμ kT : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hkT : 0 < kT) :
    zeldovichFactor (deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)) kT =
      √(clusterBarrier σ Δμ / (3 * π * kT * clusterCriticalSize σ Δμ ^ 2)) := by
  sorry

end Coelestis.PhaseTransformations
