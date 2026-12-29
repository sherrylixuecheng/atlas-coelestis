import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import LeanCondensedMatter.Models.Heisenberg.SpinWaveSpectrum
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnonFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Stoodfast.Materials.BlochSpinWave

/-!
# MR-09 · Spin waves: ferromagnetic magnon dispersion and the Bloch T^{3/2} law (statement)

**Theory.** In a Heisenberg ferromagnet the low-lying excitations are spin waves (magnons).
Linear spin-wave theory (Holstein–Primakoff bosons kept to quadratic order) gives, on a
`d`-dimensional hypercubic lattice of spacing `a`, the magnon energy

  `ħω(k) = 2JS Σᵢ (1 − cos(kᵢ a))`,

which is `≥ 0`, vanishes exactly on the reciprocal lattice `(2π/a)ℤ^d` (the Goldstone mode), and
is quadratic at small `k`: `ħω(k)/|k|² → JSa²`. Bloch's law: with a quadratic dispersion
`ħω = D k²`, the thermal magnon number per volume is proportional to
`∫_{ℝ³} dk / (e^{Dk²/kT} − 1)`, and the substitution `k = √(kT/D) q` gives
`∫ dk / (e^{Dk²/kT} − 1) = (kT/D)^{3/2} · C` with `C = ∫ dq / (e^{q²} − 1)`; hence the
magnetization deficit `M(0) − M(T) ∝ T^{3/2}` (Bloch 1930; Holstein and Primakoff 1940).

**Convention.** `H = −J Σ_{⟨ij⟩} S_i · S_j` with each nearest-neighbour bond counted once,
spins measured in units of `ħ` (so `S_i · S_j` is dimensionless), `J > 0` ferromagnetic. At
quadratic Holstein–Primakoff order `S_i · S_j ≈ S² − S (n_i + n_j − a_i† a_j − a_j† a_i)`, and
each site lies in `2d` bonds, which gives `2JS Σᵢ (1 − cos kᵢa)`; at small `k`
`1 − cos x ≈ x²/2`, so `ħω ≈ JSa²|k|²`. Both formulas of the catalogue row are correct in this
convention. The vendored LeanCondensedMatter ring uses `H = −2J_v Σ S_i · S_j` (bond once), so its
`J_v` is our `J/2`: `quadraticMagnon_oneMagnon_energy` passes `J/2` to it. The vendor's
algebraic ring model is defined for `N ≥ 1`; its source identifies `N ≥ 3` as the physical ring,
so the `N = 1, 2` cases here are formal extensions only.

**Definitions reused.** `Models.Heisenberg.dispersion J a k = 2J(1 − cos(ak))`,
`Models.Heisenberg.wavevector`, and the quadratic Holstein–Primakoff ring
`Models.Heisenberg.QuadraticMagnon.excitationHamiltonian` with its Fourier modes, all from
vendored LeanCondensedMatter (`Models/Heisenberg/SpinWaveSpectrum`, `QuadraticMagnon`,
`QuadraticMagnonFourier`). Wavevectors live in `EuclideanSpace ℝ (Fin d)` so that `‖k‖` is the
Euclidean length; integrals over `ℝ³` use the volume (Lebesgue) measure of
`EuclideanSpace ℝ (Fin 3)`.

**What is stated.**
* `magnonEnergy J S a k := Σᵢ dispersion (J S) a kᵢ`, equal to `2JS Σᵢ (1 − cos(a kᵢ))`
  (`magnonEnergy_eq`), is the `d`-dimensional magnon energy as a function of a real spin `S`.
* `quadraticMagnon_oneMagnon_energy`: on the vendored algebraic ring model (`N ≥ 1`, `d = 1`,
  periodic; physical rings require `N ≥ 3`), the
  quadratic Holstein–Primakoff Hamiltonian with spin `S = twiceSpin/2`, written in the `−J`
  convention, has the one-magnon Fourier states as eigenvectors with energies
  `magnonEnergy J S a k` at the allowed wavevectors `k = 2πq/(Na)`. This is where the factor
  `2JS` is derived rather than assumed; for `d > 1` the dispersion is the stated formula.
* `magnonEnergy_nonneg`, `magnonEnergy_eq_zero_iff`: `ħω ≥ 0` for `J, S ≥ 0`, and for `J, S > 0`,
  `a ≠ 0`, `ħω(k) = 0` iff every `kᵢ` is an integer multiple of `2π/a`.
* `tendsto_magnonEnergy_div_norm_sq`: `ħω(k)/‖k‖² → JSa²` as `k → 0`, `k ≠ 0`.
* `integral_bloch_scaling`: for `D, kT > 0`,
  `∫_{ℝ³} 1/(e^{D‖k‖²/kT} − 1) dk = (kT/D)^{3/2} ∫_{ℝ³} 1/(e^{‖q‖²} − 1) dq` as Bochner integrals.
  This holds with no integrability hypothesis (a non-integrable function has Bochner integral `0`
  on both sides), so it carries information only together with the next two statements.
* `lintegral_bloch_scaling`: the same scaling for the integrals in `[0, ∞]` (lower Lebesgue
  integrals of the nonnegative integrand), so `C ∈ [0, ∞]` is defined without hypotheses.
* `lintegral_blochIntegrand_lt_top`: `C < ∞`, i.e. the Bloch integral converges.

**Not covered.** The exact Holstein–Primakoff square roots and the magnon–magnon interaction
(quartic terms); the identification of the quadratic Hamiltonian with the spin Hamiltonian in the
capped spin sector; the `d`-dimensional lattice Hamiltonian itself (only the `d = 1` ring is
diagonalized, from the vendor); the thermodynamic limit replacing `Σ_k` by `V ∫ d³k/(2π)³` and the
cut-off at the Brillouin-zone boundary (Bloch's integral extends `D k²` to all of `ℝ³`, valid only
for `kT ≪ JS`); the value `C = π^{3/2} ζ(3/2)` (vendored stoodfast-lean
`Stoodfast.Materials.BlochSpinWave.magnonDensity_eq` evaluates the radial form of the integral
with `ζ(3/2)`, catalogued as MR-09.9 and MR-09.10, but the reduction from `ℝ³` to the radial form
is not proved there, so it is not connected to `C` here); the prefactor `g μ_B/(2π)³` of the magnetization
deficit; anisotropy gaps and dipolar interactions; antiferromagnets.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/SpinWave.lean` under the same names.
-/

namespace Coelestis.MaterialsResponse

open MeasureTheory Filter
open scoped Topology

/-- Linear spin-wave magnon energy `ħω(k) = Σᵢ 2JS (1 − cos(a kᵢ))` on the `d`-dimensional
hypercubic lattice of spacing `a`, exchange `J` (convention `H = −J Σ_{⟨ij⟩} S_i·S_j`, bond once)
and spin `S`; each term is the vendored one-dimensional `dispersion (J S) a kᵢ`. -/
noncomputable def magnonEnergy {d : ℕ} (J S a : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, Models.Heisenberg.dispersion (J * S) a (k i)

/-- Bose–Einstein integrand `1/(e^{D‖k‖²/kT} − 1)` of Bloch's integral for the quadratic
dispersion `ħω = D k²` at thermal energy `kT`, on `ℝ³`. (At `k = 0` Lean's `1/0 = 0`; a single
point does not affect the integrals.) -/
noncomputable def blochIntegrand (D kT : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (Real.exp (D * ‖k‖ ^ 2 / kT) - 1)

/-- The magnon energy written out: `ħω(k) = 2JS Σᵢ (1 − cos(a kᵢ))`. -/
theorem magnonEnergy_eq {d : ℕ} (J S a : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    magnonEnergy J S a k = 2 * J * S * ∑ i, (1 - Real.cos (a * k i)) := by
  sorry

/-- **Linear spin-wave theory on the ring.** The quadratic Holstein–Primakoff Hamiltonian of the
vendored algebraic `N`-site ferromagnetic ring model (`N ≥ 1`; the physical ring requires `N ≥ 3`),
for exchange `J` in the convention `H = −J Σ S_i·S_j`
(vendor coupling `J/2`) and spin `S = twiceSpin/2`, has each one-magnon Fourier state as an
eigenvector, with eigenvalue the magnon energy `2JS(1 − cos(ka))` at the allowed wavevector
`k = 2πq/(Na)`. -/
theorem quadraticMagnon_oneMagnon_energy {N : ℕ} [NeZero N] (J a : ℝ) (ha : a ≠ 0)
    (twiceSpin : ℕ) (q : ZMod N) :
    Models.Heisenberg.QuadraticMagnon.excitationHamiltonian (N := N) (J / 2) twiceSpin
        (SecondQuantization.Bosonic.oneParticleEmbedding (ZMod.fourierBasis q)) =
      ((magnonEnergy J ((twiceSpin : ℝ) / 2) a
          (EuclideanSpace.single (0 : Fin 1) (Models.Heisenberg.wavevector a q)) : ℝ) : ℂ) •
        SecondQuantization.Bosonic.oneParticleEmbedding (ZMod.fourierBasis q) := by
  sorry

/-- The ferromagnetic magnon energy is nonnegative: `ħω(k) ≥ 0` for `J ≥ 0`, `S ≥ 0`. -/
theorem magnonEnergy_nonneg {d : ℕ} {J S : ℝ} (hJ : 0 ≤ J) (hS : 0 ≤ S) (a : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : 0 ≤ magnonEnergy J S a k := by
  sorry

/-- **Goldstone mode.** For `J, S > 0` and `a ≠ 0`, `ħω(k) = 0` exactly when `k` lies in the
reciprocal lattice `(2π/a)ℤ^d`, i.e. `k ≡ 0`. -/
theorem magnonEnergy_eq_zero_iff {d : ℕ} {J S a : ℝ} (hJ : 0 < J) (hS : 0 < S) (ha : a ≠ 0)
    (k : EuclideanSpace ℝ (Fin d)) :
    magnonEnergy J S a k = 0 ↔ ∀ i, ∃ n : ℤ, k i = n * (2 * Real.pi / a) := by
  sorry

/-- **Quadratic dispersion at small `k`.** `ħω(k)/‖k‖² → JSa²` as `k → 0` with `k ≠ 0`, so the
spin-wave stiffness is `D = JSa²`. -/
theorem tendsto_magnonEnergy_div_norm_sq {d : ℕ} (J S : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : EuclideanSpace ℝ (Fin d) => magnonEnergy J S a k / ‖k‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (J * S * a ^ 2)) := by
  sorry

/-- **Bloch scaling** (Bochner integrals). For `D, kT > 0`, the substitution `k = √(kT/D) q`
gives `∫_{ℝ³} dk/(e^{Dk²/kT} − 1) = (kT/D)^{3/2} ∫_{ℝ³} dq/(e^{q²} − 1)`. No integrability is
assumed (both sides are `0` if the integrand is not integrable); finiteness is
`lintegral_blochIntegrand_lt_top`. -/
theorem integral_bloch_scaling {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫ k, blochIntegrand D kT k = (kT / D) ^ ((3 : ℝ) / 2) * ∫ q, blochIntegrand 1 1 q := by
  sorry

/-- **Bloch scaling** in `[0, ∞]`. For `D, kT > 0`,
`∫⁻_{ℝ³} dk/(e^{Dk²/kT} − 1) = (kT/D)^{3/2} · C` with `C = ∫⁻_{ℝ³} dq/(e^{q²} − 1) ∈ [0, ∞]`. -/
theorem lintegral_bloch_scaling {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫⁻ k, ENNReal.ofReal (blochIntegrand D kT k) =
      ENNReal.ofReal ((kT / D) ^ ((3 : ℝ) / 2)) * ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) := by
  sorry

/-- **Bloch's constant is finite**: `C = ∫_{ℝ³} dq/(e^{q²} − 1) < ∞` (the `1/q²` singularity at
`q = 0` is integrable in three dimensions and the integrand decays like `e^{−q²}`). -/
theorem lintegral_blochIntegrand_lt_top :
    ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) < ⊤ := by
  sorry

/-! ## MR-09 restore: Bloch's constant and the link to the radial magnon density

Added 2026-12-25 by Claude Opus 5.5 medium. Expanding `1/(e^{|q|²} − 1) = Σ_{n≥1} e^{−n|q|²}`
(a.e., monotone convergence) and integrating the Gaussians over ℝ³ gives Bloch's constant
`C = π^{3/2} ζ(3/2)`. With the scaling MR-09.6 this identifies `(2π)⁻³ ∫_{ℝ³}` with the vendored
radial density `magnonDensity D kT 0` (MR-09.9 at zero gap) and with the zero-field deficit
MR-09.10. The identification is by value: both sides are computed, the polar-coordinate change of
variables itself is not formalized. -/

section MR09Restore

open Real

/-- **Bloch's constant.** `C = ∫_{ℝ³} dq/(e^{|q|²} − 1) = π^{3/2} ζ(3/2)`. -/
theorem integral_blochIntegrand_one :
    ∫ q, blochIntegrand 1 1 q = π ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re := by
  sorry

/-- **Bloch integral with its constant.** For `D, kT > 0`,
`∫_{ℝ³} d³k/(e^{D k²/kT} − 1) = (kT/D)^{3/2} π^{3/2} ζ(3/2)`. -/
theorem integral_blochIntegrand_eq {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫ k, blochIntegrand D kT k =
      (kT / D) ^ ((3 : ℝ) / 2) * (π ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re) := by
  sorry

/-- **Spherical reduction, in value.** The ℝ³ Bloch integral divided by `(2π)³` equals the vendored
radial magnon density at zero gap:
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D k²/kT} − 1) = (1/(2π²)) ∫₀^∞ q² dq/(e^{D q²/kT} − 1)`. -/
theorem integral_blochIntegrand_eq_magnonDensity {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      Stoodfast.Materials.BlochSpinWave.magnonDensity D kT 0 := by
  sorry

/-- **Bloch `T^{3/2}` law from the ℝ³ integral.** `g μ_B` times the magnon density
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D k²/k_BT} − 1)` is the vendored zero-field deficit
`g μ_B ζ(3/2) (k_BT/(4πD))^{3/2}` (MR-09.10). -/
theorem bloch_deficit_of_integral {g e hbar m_e k_B T D : ℝ} (hD : 0 < D) (hk : 0 < k_B)
    (hT : 0 < T) :
    g * (e * hbar / (2 * m_e)) * (1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D (k_B * T) k) =
      g * e * hbar / (2 * m_e) * (riemannZeta (3 / 2)).re *
        (k_B * T / (4 * π * D)) ^ ((3 : ℝ) / 2) := by
  sorry

end MR09Restore

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-09.15–MR-09.17 · Spherical reduction: `C = π^{3/2} ζ(3/2)`

The radial-integration formula `∫_{ℝ³} f(‖q‖) dq = 3 · vol(B₁) · ∫₀^∞ y² f(y) dy` (Mathlib's
`integral_fun_norm_addHaar`, with `vol(B₁) = 4π/3`) turns Bloch's integral over `ℝ³` into the
radial form evaluated in the vendored `Stoodfast.Materials.BlochSpinWave.magnonDensity_eq`
(MR-09.9). This connects MR-09.6–MR-09.8 to MR-09.9–MR-09.10: the magnon density per volume
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{Dk²/kT} − 1)` equals the vendored radial `magnonDensity D kT 0` and is
`ζ(3/2) (kT/(4πD))^{3/2}`, and Bloch's constant is `C = π^{3/2} ζ(3/2)`. -/

section BlochConstant

open Real

/-- **Spherical reduction (MR-09.15).** The magnon density per volume
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D‖k‖²/kT} − 1)` equals the vendored radial form `magnonDensity D kT 0`
(for all real `D`, `kT`: both sides are Bochner integrals, `0` when not integrable). -/
theorem bloch_integral_eq_magnonDensity (D kT : ℝ) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      Stoodfast.Materials.BlochSpinWave.magnonDensity D kT 0 := by
  sorry

/-- **Bloch density (MR-09.16).** For `D, kT > 0`,
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D‖k‖²/kT} − 1) = ζ(3/2) (kT/(4πD))^{3/2}`. -/
theorem bloch_magnonDensity_zeta {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      (riemannZeta (3 / 2)).re * (kT / (4 * π * D)) ^ ((3 : ℝ) / 2) := by
  sorry

end BlochConstant

end Coelestis.MaterialsResponse
