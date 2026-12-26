import CoelestisStatements.Bonding.MolecularVirialScaling

/-!
# CB-16 · Molecular virial theorem from the variational principle (stationarity derived)

**What changes against CB-16.** `Bonding.MolecularVirial` (CB-16.1) assumes the Coulomb scaling
law `hScale` and the stationarity `hStationary` of the dilated energy at unit scale.
`Bonding.MolecularVirialScaling` derives `hScale` for the clamped-nuclei Coulomb Hamiltonian. Here
`hStationary` is discharged as well: it is replaced by the variational principle for the ground
state, and the stationarity argument is carried out without assuming that the dilated energy is
differentiable.

**Setting.** As in `Bonding.MolecularVirialScaling`: electronic configuration space
`EuclideanSpace ℝ (Fin d)` with Lebesgue measure, atomic units, electron positions `P i x`, nuclei
at `R • a A` with charges `Zn A`, Coulomb potential `diatomicCoulomb`, kinetic form `½∫|∇ψ|²`,
potential form `∫Vψ²`, and the norm-preserving dilation `electronDilation`. The admissible trial
states for the potential `V` (`IsCoulombTrialState`) are the differentiable real states with
`∫φ² = 1`, square-integrable gradient and integrable potential energy density.

**Hypotheses (explicit).** A branch `ψ r` of admissible trial states (`hTrial`, for `r > 0`) with
energy `E r = T r + V r` (`hEnergy`), `E` differentiable at `R > 0` (`hDeriv`), `T` continuous at
`R` (`hKinetic`), and the **variational principle** at `R` (`hGround`): `E R` is at most the
energy of every admissible trial state in the Hamiltonian at `R`, that is, `ψ R` is a ground state.

**Results.**
* `electronDilation_isCoulombTrialState`: the dilation `U_λ` (`λ > 0`) maps admissible states for
  `V_{λR}` to admissible states for `V_R` (normalization by the Haar change of variables,
  integrability by `Integrable.comp_smul` and Coulomb homogeneity).
* `electronDilation_one`: `U_1 ψ = ψ`.
* `diatomic_molecular_virial_ground_state`: CB-16 with both `hScale` and `hStationary`
  discharged: `2T + V = −R dE/dR` for a ground-state branch.

**Proof sketch.** By the variational principle and the scaling law,
`E(R) ≤ λ²T(λR) + λV(λR) = E(λR) + (λ − 1)(λT(λR) + E(λR))` for every `λ > 0`. Divide by
`λ − 1`: the difference quotient of `λ ↦ E(λR)` plus `g(λ) = λT(λR) + E(λR)` is `≥ 0` for
`λ > 1` and `≤ 0` for `λ < 1`. Both one-sided limits equal `R E'(R) + T(R) + E(R)`, which is
therefore `0`, i.e. `2T + V = −R dE/dR`.

**Not covered.** Excited states (they are saddle points of the energy, so the variational
inequality fails; the virial theorem for them needs the eigenvalue equation in the Coulomb form
domain); existence and regularity of the ground-state branch and differentiability of `E`; the
equality of the infimum over this trial class with the self-adjoint ground-state energy (the
trial class is contained in the form domain `H¹`, so the hypothesis holds for a true ground state,
but that inclusion is not formalized here); spin and permutation symmetry.

Catalogue id: CB-16. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Bonding

open MeasureTheory Filter Set
open scoped Topology

/-- Normalized trial state of finite energy for the potential `V`: differentiable,
`∫ φ² = 1`, square-integrable gradient and integrable potential energy density. -/
def IsCoulombTrialState {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ φ ∧ (∫ x, φ x ^ 2) = 1 ∧
    Integrable (fun x => ‖fderiv ℝ φ x‖ ^ 2) ∧ Integrable (fun x => V x * φ x ^ 2)

/-- **Dilation preserves admissibility.** For `λ > 0`, if `ψ` is an admissible trial state for
the potential at bond length `λR`, then `U_λ ψ` is one for the potential at `R`. -/
theorem electronDilation_isCoulombTrialState {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (R scale : ℝ) (hscale : 0 < scale)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : IsCoulombTrialState (diatomicCoulomb P Zn a (scale * R)) ψ) :
    IsCoulombTrialState (diatomicCoulomb P Zn a R) (electronDilation scale ψ) := by
  sorry

/-- The dilation by `1` is the identity. -/
theorem electronDilation_one {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    electronDilation 1 ψ = ψ := by
  sorry

/-- **Molecular virial theorem for a ground-state branch (CB-16 without `hScale` and
`hStationary`).** If `ψ r` is a branch of admissible states with `E r = T r + V r`, `E`
differentiable at `R > 0`, `T` continuous at `R`, and `ψ R` minimizes the energy over all
admissible trial states at `R`, then `2T + V = −R dE/dR`. -/
theorem diatomic_molecular_virial_ground_state {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (E : ℝ → ℝ) (R dE : ℝ) (hR : 0 < R)
    (hEnergy : ∀ r > 0, E r =
      kineticForm (ψ r) + potentialForm (diatomicCoulomb P Zn a r) (ψ r))
    (hDeriv : HasDerivAt E dE R)
    (hKinetic : ContinuousAt (fun r => kineticForm (ψ r)) R)
    (hTrial : ∀ r > 0, IsCoulombTrialState (diatomicCoulomb P Zn a r) (ψ r))
    (hGround : ∀ φ, IsCoulombTrialState (diatomicCoulomb P Zn a R) φ →
      E R ≤ kineticForm φ + potentialForm (diatomicCoulomb P Zn a R) φ) :
    2 * kineticForm (ψ R) + potentialForm (diatomicCoulomb P Zn a R) (ψ R) = -R * dE := by
  sorry

end Coelestis.Bonding
