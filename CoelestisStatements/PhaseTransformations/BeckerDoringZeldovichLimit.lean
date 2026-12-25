import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import CoelestisStatements.PhaseTransformations.BeckerDoringSteadyFlux

/-!
# PT-06 · Becker–Döring nucleation rate with the Zeldovich factor as a large-barrier limit

**Theory.** For the Becker–Döring cluster chain, PT-17 (`BeckerDoringSteadyFlux`) gives the exact
steady flux `J = 1/∑_{n=1}^{M−1} 1/(β_n f_n)`. Becker, Döring and Zeldovich replace this sum by
a Gaussian (saddle-point) integral around the critical size `n*`, obtaining
`J ≈ Z β* N₁ exp(−ΔG*/kT)` with the Zeldovich factor `Z = √(|ΔG″(n*)|/(2πkT))`. This file
*derives* that approximation as a limit theorem: the ratio of the exact PT-17 flux to the
Zeldovich rate tends to `1`.

**Setting and model inputs (explicit hypotheses or parameters).**
* Classical cluster free energy `ΔG(n) = −nΔμ + σn^{2/3}` with `Δμ > 0`, `kT > 0`.
* Equilibrium densities `f_n = N₁ exp(−ΔG(n)/kT)`, `N₁ > 0`.
* Attachment coefficients `β_n = β* b(n/n*)` with `β* > 0` the attachment at the critical size
  (`b(1) = 1`), `b` continuous at `1`, and `b(s) ≥ m · min(s, 1)^p` for `s > 0` with `m > 0`,
  `p ≥ 0`. The constant case `b ≡ 1` and surface-limited attachment `b(s) = s^{2/3}`
  (`β_n ∝ n^{2/3}`) are explicit instances.
* Absorbing sink at `M ≥ c n*` for a fixed `c > 1` (eventually in the limit).
* In the flux theorem: any steady state of PT-17 (detailed balance, constant flux, `c₁ = f₁`,
  `c_M = 0`).
* Asymptotic parameter: the surface coefficient `σ → ∞` with `Δμ`, `kT`, `N₁`, `β*` fixed
  (equivalently `σ ↦ λσ`, `λ → ∞`). Then `n* = (2σ/(3Δμ))³ → ∞` and
  `ΔG*/kT = 4σ³/(27Δμ²kT) → ∞`: the large-barrier, large-critical-cluster regime.

**Version.** The *discrete* sum is treated exactly; no continuum replacement of the sum is
assumed. `n*`, `ΔG(n*)` and `ΔG″(n*)` in the Zeldovich rate are the actual critical point,
maximum and second derivative of `ΔG` (proved here), and `Z` is defined from `deriv (deriv ΔG)`.

**Proof sketch.** (1) Calculus: `n*` is the critical point and global maximum of `ΔG` on
`n ≥ 0`, `ΔG(n*) = 4σ³/(27Δμ²)`, `ΔG″(n*) = −Δμ/(3n*)`. (2) Exact reduction: for `x ≥ 0`,
`ΔG(x) = ΔG(n*) − (Δμn*/6) E(x/n*)` with `E(s) = 6s − 9s^{2/3} + 3 = (s−1)²R(s)`,
`R(s) = 3(2y+1)/(y²+y+1)²`, `y = s^{1/3}`, `R(1) = 1`, and the global bound
`E(s)(1 + |s−1|) ≥ (s−1)²/2`. (3) The lattice sum `∑_{n∈[1,M)} φ(n)` equals the integral of the
step function `φ(⌊x⌋₊)` (with the weight `1/b(n/n*)` included in `φ`); rescaling `x = n* + √(n*/κ) v`, `κ = Δμ/(6kT)`, turns
`√(κ/(πn*)) ∑ exp(−κn* E(n/n*))` into `π^{-1/2} ∫ F(v) dv`. (4) Dominated convergence: the
integrand tends pointwise to `exp(−v²)` (since `κn* E(⌊x⌋₊/n*) = w² R(⌊x⌋₊/n*)` with `w → v`),
and is bounded by a multiple of `1/(1+v²)` by step (2) (for the weight: on `n/n* ≥ 1/2` the
lower bound of `b` is a constant; on `n/n* < 1/2`, `E ≥ 3/25` and `1/b ≤ n*^p/m` is beaten by
`exp(−3κn*/50)`); Mathlib's Gaussian integral gives `√π`. This is the
Laplace (saddle-point) method, proved here rather than assumed. (5) Combine with PT-17.

**Not covered.** Attachment laws not of the scaled form `β* b(n/n*)` or violating the
polynomial lower bound (e.g. `b` vanishing faster than any power at `0`), other free-energy
models, the other large-barrier limits (e.g. `kT → 0` with fixed `n*`, where the sum is *not*
Gaussian), rates of convergence or correction terms, the time-dependent Becker–Döring equations,
transient nucleation and monomer depletion.

Catalogue id: PT-06 (built on PT-17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real MeasureTheory Filter Topology Finset

/-- Free energy of formation of a cluster of `n` molecules, with chemical-potential gain `Δμ`
per molecule and surface coefficient `σ` (surface term `σ n^{2/3}`): `ΔG(n) = −nΔμ + σn^{2/3}`. -/
noncomputable def clusterFreeEnergy (σ Δμ n : ℝ) : ℝ :=
  -(n * Δμ) + σ * n ^ ((2 : ℝ) / 3)

/-- The critical cluster size `n* = (2σ/(3Δμ))³` (proved below to be the critical point and the
global maximum of `ΔG` on `n ≥ 0`). -/
noncomputable def clusterCriticalSize (σ Δμ : ℝ) : ℝ := (2 * σ / (3 * Δμ)) ^ 3

/-- Equilibrium (constrained) cluster densities `f_n = N₁ exp(−ΔG(n)/kT)`. -/
noncomputable def clusterEquilibrium (N₁ kT σ Δμ : ℝ) (n : ℕ) : ℝ :=
  N₁ * exp (-clusterFreeEnergy σ Δμ n / kT)

/-- Zeldovich factor `Z = √(|ΔG″(n*)|/(2πkT))`, with `ΔG″` the actual second derivative. -/
noncomputable def zeldovichFactor (kT σ Δμ : ℝ) : ℝ :=
  √(|deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)| / (2 * π * kT))

/-- The Zeldovich–Becker–Döring rate `Z β* N₁ exp(−ΔG(n*)/kT)`; compared with, not assumed to be,
the flux below. -/
noncomputable def zeldovichRate (β N₁ kT σ Δμ : ℝ) : ℝ :=
  zeldovichFactor kT σ Δμ * β * N₁ * exp (-clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT)

/-- Reduced barrier profile `E(s) = 6s − 9s^{2/3} + 3`; for `x ≥ 0`,
`ΔG(x) = ΔG(n*) − (Δμ n*/6) E(x/n*)`. -/
noncomputable def nucleationShape (s : ℝ) : ℝ := 6 * s - 9 * s ^ ((2 : ℝ) / 3) + 3

/-- **Discrete Laplace method with a size-dependent weight.** If `ν → ∞` along a countably
generated filter, the sink satisfies `M ≥ c ν` with `c > 1`, and the weight `b` is continuous at
`1` with `b(1) = 1` and bounded below by `m · min(s, 1)^p` (`m > 0`, `p ≥ 0`) for `s > 0`, then
for every `κ > 0`, `√(κ/(πν)) ∑_{n=1}^{M−1} exp(−κν E(n/ν)) / b(n/ν) → 1`. -/
theorem tendsto_nucleationShape_lattice_sum_weighted {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {κ c m p : ℝ} (hκ : 0 < κ) (hc : 1 < c) (hm : 0 < m) (hp : 0 ≤ p)
    {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {ν : ι → ℝ} (hν : Tendsto ν l atTop)
    {M : ι → ℕ} (hM : ∀ᶠ i in l, c * ν i ≤ M i) :
    Tendsto (fun i => √(κ / (π * ν i)) *
      ∑ n ∈ Ico 1 (M i), exp (-(κ * ν i * nucleationShape ((n : ℝ) / ν i))) / b ((n : ℝ) / ν i))
      l (𝓝 1) := by
  sorry

/-- **Discrete Laplace method for the reduced barrier (unweighted case `b ≡ 1`).** If `ν → ∞` along a countably generated
filter and the sink satisfies `M ≥ c ν` with `c > 1`, then for every `κ > 0`
`√(κ/(πν)) ∑_{n=1}^{M−1} exp(−κν E(n/ν)) → 1`. -/
theorem tendsto_nucleationShape_lattice_sum {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ c : ℝ} (hκ : 0 < κ) (hc : 1 < c) {ν : ι → ℝ} (hν : Tendsto ν l atTop) {M : ι → ℕ}
    (hM : ∀ᶠ i in l, c * ν i ≤ M i) :
    Tendsto (fun i => √(κ / (π * ν i)) *
      ∑ n ∈ Ico 1 (M i), exp (-(κ * ν i * nucleationShape ((n : ℝ) / ν i)))) l (𝓝 1) := by
  sorry

/-! ### The classical cluster free energy -/

/-- **Critical point.** The derivative of `ΔG` vanishes at `n* = (2σ/(3Δμ))³`. -/
theorem hasDerivAt_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    HasDerivAt (clusterFreeEnergy σ Δμ) 0 (clusterCriticalSize σ Δμ) := by
  sorry

/-- **Global maximum.** On `x ≥ 0` the cluster free energy is at most its value at `n*`. -/
theorem clusterFreeEnergy_le_criticalSize {σ Δμ x : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hx : 0 ≤ x) : clusterFreeEnergy σ Δμ x ≤ clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) := by
  sorry

/-- **Barrier.** `ΔG(n*) = 4σ³/(27Δμ²)`. -/
theorem clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) = 4 * σ ^ 3 / (27 * Δμ ^ 2) := by
  sorry

/-- **Curvature at the critical size.** `ΔG″(n*) = −Δμ/(3n*)` (equivalently `−9Δμ⁴/(8σ³)`). -/
theorem deriv_deriv_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) =
      -Δμ / (3 * clusterCriticalSize σ Δμ) := by
  sorry

/-! ### The Zeldovich limit of the exact steady state -/

/-! ### Size-dependent attachment `β_n = β* · b(n/n*)` -/

/-- **Laplace asymptotic of the exact resistance with size-dependent attachment.** Attachment
coefficients `β_n = β* b(n/n*)` with `b(1) = 1` (so `β*` is the attachment at the critical size),
`b` continuous at `1` and `b(s) ≥ m · min(s, 1)^p` for `s > 0` (`m > 0`, `p ≥ 0`; this covers
`b(s) = s^{2/3}`). Then `∑_{n=1}^{M−1} 1/(β_n f_n)` divided by
`(β* N₁)⁻¹ exp(ΔG*/kT) √(2πkT/|ΔG″(n*)|)` tends to `1` as `σ → ∞`. -/
theorem beckerDoring_resistance_zeldovich_asymptotic_sizeDependent {Δμ kT N₁ βstar c m p : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) (hm : 0 < m)
    (hp : 0 ≤ p) {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ) :
    Tendsto (fun σ => (∑ n ∈ Ico 1 (M σ), 1 / (βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) *
          clusterEquilibrium N₁ kT σ Δμ n)) /
        (1 / (βstar * N₁) * exp (clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT) *
          √(2 * π * kT / |deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)|)))
      atTop (𝓝 1) := by
  sorry

/-- **Zeldovich limit of the exact flux with size-dependent attachment.** As
`beckerDoring_flux_zeldovich_limit`, but with attachment coefficients
`β_n = β* b(n/n*)` (`b(1) = 1`, `b` continuous at `1`, `b(s) ≥ m · min(s, 1)^p`), so that the
Zeldovich rate uses the attachment `β*` at the critical size. -/
theorem beckerDoring_flux_zeldovich_limit_sizeDependent {Δμ kT N₁ βstar c m p : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) (hm : 0 < m)
    (hp : 0 ≤ p) {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) * clusterEquilibrium N₁ kT σ Δμ n =
        α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun k => βstar * b ((k : ℝ) / clusterCriticalSize σ Δμ)) (α σ) (conc σ) n =
        J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate βstar N₁ kT σ Δμ) atTop (𝓝 1) := by
  sorry

/-- **Surface-limited attachment `β_n = β* (n/n*)^{2/3}`.** The standard attachment rate
proportional to the cluster surface satisfies the hypotheses with `m = 1`, `p = 2/3`, so the exact
steady flux is asymptotic to the Zeldovich rate with `β* = β_{n*}`. -/
theorem beckerDoring_flux_zeldovich_limit_surfaceAttachment {Δμ kT N₁ βstar c : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      βstar * ((n : ℝ) / clusterCriticalSize σ Δμ) ^ ((2 : ℝ) / 3) *
          clusterEquilibrium N₁ kT σ Δμ n =
        α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun k => βstar * ((k : ℝ) / clusterCriticalSize σ Δμ) ^ ((2 : ℝ) / 3))
        (α σ) (conc σ) n = J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate βstar N₁ kT σ Δμ) atTop (𝓝 1) := by
  sorry

/-- **Laplace asymptotic of the exact Becker–Döring resistance (constant attachment; the case
`b ≡ 1` of `beckerDoring_resistance_zeldovich_asymptotic_sizeDependent`).** With equilibrium densities
`f_n = N₁ exp(−ΔG(n)/kT)`, constant attachment coefficient `β*` and a sink at `M ≥ c n*`
(`c > 1`), the exact sum `∑_{n=1}^{M−1} 1/(β* f_n)` divided by the Zeldovich–Frenkel value
`(β* N₁)⁻¹ exp(ΔG*/kT) √(2πkT/|ΔG″(n*)|)` tends to `1` in the large-barrier limit `σ → ∞`
(with `Δμ`, `kT` fixed). -/
theorem beckerDoring_resistance_zeldovich_asymptotic {Δμ kT N₁ β c : ℝ} (hΔμ : 0 < Δμ)
    (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < β) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ) :
    Tendsto (fun σ => (∑ n ∈ Ico 1 (M σ), 1 / (β * clusterEquilibrium N₁ kT σ Δμ n)) /
        (1 / (β * N₁) * exp (clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT) *
          √(2 * π * kT / |deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)|)))
      atTop (𝓝 1) := by
  sorry

/-- **Becker–Döring rate with the Zeldovich factor as a limit theorem (constant attachment; the
case `b ≡ 1` of `beckerDoring_flux_zeldovich_limit_sizeDependent`).** Let the cluster chain
`1, …, M` carry any steady state in the sense of PT-17 (detailed balance, constant flux `J`,
`c₁ = f₁`, `c_M = 0`) with equilibrium densities `f_n = N₁ exp(−ΔG(n)/kT)`, constant attachment
coefficient `β*` and a sink at `M ≥ c n*`, `c > 1`. Then in the large-barrier limit `σ → ∞` the
exact flux divided by the Zeldovich rate `Z β* N₁ exp(−ΔG*/kT)`, with
`Z = √(|ΔG″(n*)|/(2πkT))`, tends to `1`. -/
theorem beckerDoring_flux_zeldovich_limit {Δμ kT N₁ β c : ℝ} (hΔμ : 0 < Δμ) (hkT : 0 < kT)
    (hN₁ : 0 < N₁) (hβ : 0 < β) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      β * clusterEquilibrium N₁ kT σ Δμ n = α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun _ => β) (α σ) (conc σ) n = J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate β N₁ kT σ Δμ) atTop (𝓝 1) := by
  sorry

end Coelestis.PhaseTransformations
