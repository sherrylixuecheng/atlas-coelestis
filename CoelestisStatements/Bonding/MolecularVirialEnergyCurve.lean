import CoelestisStatements.Bonding.MolecularVirialGroundState
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# CB-16 · Molecular virial theorem on the ground-state energy curve (no kinetic continuity)

**What changes against `Bonding.MolecularVirialGroundState`.** There the virial identity
`2T + V = −R dE/dR` needs a whole branch `ψ r` of admissible states with `E r = T r + V r` for
every `r > 0`, continuity of `r ↦ T[ψ_r]` at `R` (`hKinetic`), and the variational principle at
`R` only. Here the dilation is run the other way: the minimizer `ψ` at `R` is dilated by `λ⁻¹` to a
trial state at bond length `λR`. Then only the state at `R` enters, and

* `hKinetic` (continuity of the kinetic expectation along the branch) is no longer needed;
* the branch `ψ r` for `r ≠ R`, its admissibility (`hTrial` for `r ≠ R`) and `hEnergy` for `r ≠ R`
  are no longer needed;
* in their place `E` is a lower bound of the energy functional at bond lengths near `R`
  (`hLower`). This holds when `E r` is the ground-state energy curve, the infimum of the energy over
  the admissible trial states at `r`, which is what `E` denotes in the molecular virial theorem.

**Setting.** As in `Bonding.MolecularVirialScaling` and `Bonding.MolecularVirialGroundState`:
electronic configuration space `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, atomic units,
electron positions `P i x`, nuclei at `R • a A` with charges `Zn A`, Coulomb potential
`diatomicCoulomb` including nuclear repulsion, kinetic form `½∫|∇ψ|²`, potential form `∫Vψ²`,
admissible trial states `IsCoulombTrialState`, norm-preserving dilation `electronDilation`.

**Hypotheses (explicit).** An admissible state `ψ` at `R` whose energy is `E R`
(`hTrial`, `hAttained`); `E r` is at most the energy of every admissible state at `r`, for `r` near
`R` (`hLower`); `E` is differentiable at `R` (`hDeriv`). The
sign of `R` is not used: the argument needs no positivity of the bond length (the physical case is
`R > 0`).

**Results.**
* `electronDilation_inv_isCoulombTrialState`: `U_{λ⁻¹}` maps admissible states at `R` to
  admissible states at `λR`.
* `diatomic_molecular_virial_energy_curve`: `2T[ψ] + ⟨ψ, V_R ψ⟩ = −R dE/dR`.

**Proof sketch.** For `λ > 0` near `1`, by `hLower` and the scaling laws,
`E(λR) ≤ T[U_{λ⁻¹}ψ] + ⟨U_{λ⁻¹}ψ, V_{λR} U_{λ⁻¹}ψ⟩ = λ⁻²T + λ⁻¹V`. Hence
`f(λ) = λ² E(λR) − λV ≤ T = f(1)`, so `f` has a local maximum at `1` and `f'(1) = 0`, that is
`2E(R) + R E'(R) − V = 0`; with `E(R) = T + V` this is `2T + V = −R E'(R)`.

**Not covered.** Differentiability of the ground-state curve `E` (it can fail at a crossing of
ground states of different symmetry, so it stays a hypothesis); existence of a minimizer at `R`;
excited states; the identification of the infimum over this trial class with the bottom of the
spectrum of the self-adjoint Coulomb Hamiltonian; spin and permutation symmetry.

Catalogue id: CB-16. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Bonding

open MeasureTheory Filter Set
open scoped Topology

/-- **Inverse dilation preserves admissibility.** For `λ > 0`, if `ψ` is an admissible trial state
for the potential at bond length `R`, then `U_{λ⁻¹} ψ` is one for the potential at `λR`. -/
theorem electronDilation_inv_isCoulombTrialState {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (R scale : ℝ) (hscale : 0 < scale)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : IsCoulombTrialState (diatomicCoulomb P Zn a R) ψ) :
    IsCoulombTrialState (diatomicCoulomb P Zn a (scale * R)) (electronDilation scale⁻¹ ψ) := by
  sorry

/-- **Molecular virial theorem on the ground-state energy curve (CB-16 without `hScale`,
`hStationary` and `hKinetic`).** Let `E` be differentiable at `R`, a lower bound of the
diatomic Coulomb energy over admissible trial states at every bond length near `R`, and attained
at `R` by an admissible state `ψ`. Then `2T[ψ] + ⟨ψ, V_R ψ⟩ = −R dE/dR`. -/
theorem diatomic_molecular_virial_energy_curve {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (E : ℝ → ℝ) (R dE : ℝ)
    (hTrial : IsCoulombTrialState (diatomicCoulomb P Zn a R) ψ)
    (hAttained : E R = kineticForm ψ + potentialForm (diatomicCoulomb P Zn a R) ψ)
    (hLower : ∀ᶠ r in 𝓝 R, ∀ φ, IsCoulombTrialState (diatomicCoulomb P Zn a r) φ →
      E r ≤ kineticForm φ + potentialForm (diatomicCoulomb P Zn a r) φ)
    (hDeriv : HasDerivAt E dE R) :
    2 * kineticForm ψ + potentialForm (diatomicCoulomb P Zn a R) ψ = -R * dE := by
  sorry

end Coelestis.Bonding
