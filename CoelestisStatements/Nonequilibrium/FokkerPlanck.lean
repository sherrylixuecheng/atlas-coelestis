import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# NE-03 · Fokker–Planck equation: the Gibbs density is stationary for gradient drift (statement)

**Theory.** A Brownian particle in a potential `U` in the overdamped (Smoluchowski) limit has a
probability density `ρ(x, t)` that obeys the Fokker–Planck (Smoluchowski) equation
`∂ₜ ρ = L*ρ`, with
`L*ρ = ∂ₓ (U'(x) ρ + β⁻¹ ∂ₓ ρ) = −∂ₓ J[ρ]`, probability current `J[ρ] = −(U' ρ + β⁻¹ ∂ₓ ρ)`,
and inverse temperature `β = 1/(k_B T)`. The drift `−U'` is the force and `β⁻¹` the diffusion
coefficient (units with mobility `1`; a constant mobility or friction prefactor multiplies `L*`
and changes none of the statements). The Boltzmann–Gibbs density `exp(−β U)` carries zero
current, hence is stationary: `L* exp(−β U) = 0`. In one dimension, conversely, a stationary
density whose current vanishes at one point (a reflecting wall, or zero flux at infinity, since
the current of a stationary density is constant) is a constant multiple of `exp(−β U)`, and with
unit mass it is `exp(−β U) / Z`, `Z = ∫ exp(−β U)`.

**Setting.** Real calculus. One dimension: the potential `U : ℝ → ℝ` and the density
`ρ : ℝ → ℝ`; derivatives are Mathlib's `deriv`. `n` dimensions: `EuclideanSpace ℝ (Fin n)`,
gradients as Fréchet derivatives `fderiv ℝ`, and the divergence of the current written as
`∑ᵢ ∂ᵢ (ρ ∂ᵢ U + β⁻¹ ∂ᵢ ρ)` along the standard basis. Assumptions are explicit hypotheses:
`β ≠ 0` (or `0 < β`), `U` differentiable (`C²` for the converse), `ρ` differentiable (`C²` in the
converse that starts from `L*ρ = 0`). The density is not required to be integrable except where
normalization is stated, and then only `∫ ρ = 1` is assumed (Mathlib's integral is `0` for a
non-integrable function, so this forces integrability of `ρ`).

**Not covered here.** Existence, uniqueness or regularity of time-dependent solutions; convergence
to the Gibbs density (H-theorem, spectral gap, log-Sobolev); integrability of `exp(−β U)`
(confinement of `U`), which is an extra condition for the Gibbs density to be normalizable; the
underdamped Kramers (Klein–Kramers) equation in phase space; non-gradient drifts (non-equilibrium
steady states with circulating current); uniqueness of the stationary density in more than one
dimension; the derivation of the equation from the Langevin equation or from Fokker's and
Planck's original arguments.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/FokkerPlanck.lean` under the same names.
Catalogue id NE-03.
-/

namespace Coelestis.Nonequilibrium

open Real MeasureTheory

/-- The unnormalized Boltzmann–Gibbs density `exp(−β U(x))` of a potential `U` at inverse
temperature `β`. -/
noncomputable def gibbsDensity (β : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-β * U x)

/-- The probability current of the one-dimensional Smoluchowski equation,
`J[ρ](x) = −(U'(x) ρ(x) + β⁻¹ ρ'(x))`: drift by the force `−U'` plus diffusion with coefficient
`β⁻¹`. -/
noncomputable def smoluchowskiCurrent (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv U x * ρ x + β⁻¹ * deriv ρ x)

/-- The one-dimensional Fokker–Planck (Smoluchowski) operator
`L*ρ = ∂ₓ (U' ρ + β⁻¹ ∂ₓ ρ) = −∂ₓ J[ρ]`; the equation of motion is `∂ₜ ρ = L*ρ`. -/
noncomputable def fokkerPlanckOp (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => deriv U y * ρ y + β⁻¹ * deriv ρ y) x

/-- The Boltzmann–Gibbs density on `ℝⁿ`, `exp(−β U(r))`. -/
noncomputable def gibbsDensityEuclid {n : ℕ} (β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-β * U r)

/-- The probability current on `ℝⁿ`, `J[ρ](r) = −(ρ ∇U + β⁻¹ ∇ρ)`, written as a covector (the
Fréchet derivative stands for the gradient; component `i` is its value on the `i`-th basis
vector). -/
noncomputable def smoluchowskiCurrentEuclid {n : ℕ} (β : ℝ) (U ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  -(ρ r • fderiv ℝ U r + β⁻¹ • fderiv ℝ ρ r)

/-- The Fokker–Planck operator on `ℝⁿ`,
`L*ρ = ∇ · (ρ ∇U + β⁻¹ ∇ρ) = ∑ᵢ ∂ᵢ (ρ ∂ᵢU + β⁻¹ ∂ᵢρ)`, the sum running over the standard basis
vectors `eᵢ = EuclideanSpace.single i 1`. -/
noncomputable def fokkerPlanckOpEuclid {n : ℕ} (β : ℝ) (U ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun s => ρ s • fderiv ℝ U s + β⁻¹ • fderiv ℝ ρ s) r
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- The Gibbs density is strictly positive. -/
theorem gibbsDensity_pos (β : ℝ) (U : ℝ → ℝ) (x : ℝ) : 0 < gibbsDensity β U x := by
  sorry

/-- **Zero current.** For a differentiable potential and `β ≠ 0`, the Gibbs density
`exp(−β U)` carries zero probability current at every point: the drift `−U' ρ` and the diffusive
flux `−β⁻¹ ρ'` cancel exactly (detailed balance). -/
theorem smoluchowskiCurrent_gibbs_eq_zero {β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (x : ℝ) :
    smoluchowskiCurrent β U (gibbsDensity β U) x = 0 := by
  sorry

/-- **Stationarity.** For a differentiable potential and `β ≠ 0`, the Gibbs density is a
stationary solution of the Fokker–Planck equation: `L* exp(−β U) = 0` at every point. -/
theorem fokkerPlanckOp_gibbs_eq_zero {β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (x : ℝ) :
    fokkerPlanckOp β U (gibbsDensity β U) x = 0 := by
  sorry

/-- **Zero current forces the Gibbs form.** In one dimension, a differentiable density with zero
probability current everywhere is a constant multiple of `exp(−β U)`. -/
theorem eq_const_mul_gibbs_of_current_eq_zero {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hρ : Differentiable ℝ ρ)
    (hJ : ∀ x, smoluchowskiCurrent β U ρ x = 0) :
    ∃ c : ℝ, ∀ x, ρ x = c * gibbsDensity β U x := by
  sorry

/-- **Uniqueness of the stationary density with zero flux.** In one dimension, let `U` and `ρ` be
`C²`. If `ρ` is stationary (`L*ρ = 0` everywhere) and its current vanishes at one point `x₀`
(a reflecting wall; the current of a stationary density is constant, so this is the same as zero
flux at infinity), then `ρ` is a constant multiple of `exp(−β U)`. -/
theorem eq_const_mul_gibbs_of_stationary {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hρ : ContDiff ℝ 2 ρ)
    (hstat : ∀ x, fokkerPlanckOp β U ρ x = 0) (x₀ : ℝ)
    (hflux : smoluchowskiCurrent β U ρ x₀ = 0) :
    ∃ c : ℝ, ∀ x, ρ x = c * gibbsDensity β U x := by
  sorry

/-- **Normalized stationary density.** Under the hypotheses of
`eq_const_mul_gibbs_of_stationary`, a stationary density of unit mass is the normalized Gibbs
density `exp(−β U) / Z` with partition function `Z = ∫ exp(−β U)`. -/
theorem eq_gibbs_div_partition_of_stationary {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hρ : ContDiff ℝ 2 ρ)
    (hstat : ∀ x, fokkerPlanckOp β U ρ x = 0) (x₀ : ℝ)
    (hflux : smoluchowskiCurrent β U ρ x₀ = 0) (hnorm : ∫ x, ρ x = 1) (x : ℝ) :
    ρ x = gibbsDensity β U x / ∫ y, gibbsDensity β U y := by
  sorry

/-- **Zero current on `ℝⁿ`.** For a differentiable potential on `ℝⁿ` and `β ≠ 0`, the Gibbs
density has zero probability current `−(ρ ∇U + β⁻¹ ∇ρ)` at every point. -/
theorem smoluchowskiCurrentEuclid_gibbs_eq_zero {n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U) (r : EuclideanSpace ℝ (Fin n)) :
    smoluchowskiCurrentEuclid β U (gibbsDensityEuclid β U) r = 0 := by
  sorry

/-- **Stationarity on `ℝⁿ`.** For a differentiable potential on `ℝⁿ` and `β ≠ 0`, the Gibbs
density is stationary for the `n`-dimensional Fokker–Planck operator:
`∇ · (ρ ∇U + β⁻¹ ∇ρ) = 0` at every point. -/
theorem fokkerPlanckOpEuclid_gibbs_eq_zero {n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U) (r : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOpEuclid β U (gibbsDensityEuclid β U) r = 0 := by
  sorry

end Coelestis.Nonequilibrium
