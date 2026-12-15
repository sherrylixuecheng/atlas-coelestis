import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# CB-16 · Molecular virial theorem for a diatomic

Let `E r` be the clamped-nuclei total energy along an eigenstate branch of a nonrelativistic
Coulomb Hamiltonian, with electronic kinetic expectation `T r` and total potential expectation
`V r` including nuclear repulsion. The bond length `R` is positive, `E` is differentiable at
`R`, and `T` is continuous there.

For positive λ near one, take the normalized eigenstate at bond length λR and dilate its
electronic coordinates back to the length scale of the molecule at R. Let `W λ` be its energy
expectation in the Hamiltonian at R. Kinetic and Coulomb scaling give
`W λ = λ² T(λR) + λ V(λR)`. The fixed-R Rayleigh quotient is stationary at its eigenstate,
so this path has derivative zero at λ = 1. The scaling, energy sum and stationarity are
explicit hypotheses. The construction of this path in the continuum Coulomb form domain
and the analytic conditions that justify stationarity there are outside this result.

Subtract the energy at λR and factor λ − 1. The resulting difference quotient tends to
`T R + E R`, and the chain rule for `E(λR)` supplies `R dE/dR`.

See [Slater, J. Chem. Phys. 1, 687–691 (1933)](https://doi.org/10.1063/1.1749227).
-/

namespace Coelestis.Bonding

open Filter
open scoped Topology

/-- CB-16.1. The diatomic virial at bond length R is minus R times the energy derivative. -/
theorem diatomic_molecular_virial (E T V W : ℝ → ℝ) (R dE : ℝ) (hR : 0 < R)
    (hEnergy : ∀ r > 0, E r = T r + V r) (hDeriv : HasDerivAt E dE R)
    (hKinetic : ContinuousAt T R)
    (hScale : ∀ᶠ scale : ℝ in 𝓝 1, W scale = scale ^ 2 * T (scale * R) + scale * V (scale * R))
    (hStationary : HasDerivAt W 0 1) :
    2 * T R + V R = -R * dE := by
  have hLength : HasDerivAt (fun scale : ℝ => scale * R) R 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const R
  have hDeriv' : HasDerivAt E dE ((1 : ℝ) * R) := by simpa using hDeriv
  have hScaledEnergy : HasDerivAt (fun scale => E (scale * R)) (dE * R) 1 :=
    hDeriv'.comp 1 hLength
  have hScaledKinetic : ContinuousAt (fun scale => T (scale * R)) 1 := by
    exact ContinuousAt.comp (by simpa using hKinetic) hLength.continuousAt
  have hPositive : ∀ᶠ scale : ℝ in 𝓝 1, 0 < scale * R := by
    exact hLength.continuousAt (Ioi_mem_nhds (by simpa using hR))
  have hFactor : (fun scale => W scale - E (scale * R)) =ᶠ[𝓝 (1 : ℝ)]
      fun scale => (scale - 1) * (scale * T (scale * R) + E (scale * R)) := by
    filter_upwards [hScale, hPositive] with scale hScaling hPos
    rw [hScaling, hEnergy (scale * R) hPos]
    ring
  let g : ℝ → ℝ := fun scale => scale * T (scale * R) + E (scale * R)
  have hContinuous : ContinuousAt g 1 :=
    (continuousAt_id.mul hScaledKinetic).add hScaledEnergy.continuousAt
  have hSlope : HasDerivAt (fun scale => (scale - 1) * g scale) (g 1) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hContinuous.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with scale hscale
    have hNe : scale ≠ (1 : ℝ) := hscale
    simpa [smul_eq_mul] using (slope_sub_smul g hNe.symm).symm
  have hDifference := (hStationary.sub hScaledEnergy).congr_of_eventuallyEq hFactor.symm
  have hVirial := hDifference.unique hSlope
  simp [g, hEnergy R hR] at hVirial
  linarith

end Coelestis.Bonding
