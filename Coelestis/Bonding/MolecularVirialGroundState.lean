import Coelestis.Bonding.MolecularVirialScaling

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
  obtain ⟨hDiff, hNorm, hGrad, hPot⟩ := hψ
  have hs0 : scale ≠ 0 := hscale.ne'
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hpowpos : (0 : ℝ) < scale ^ d := by positivity
  have hdil : electronDilation scale ψ = fun x => √(scale ^ d) * ψ (scale • x) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdil]
    exact (hDiff.comp ((differentiable_id).const_smul scale)).const_mul _
  · have hpt (x : EuclideanSpace ℝ (Fin d)) :
        electronDilation scale ψ x ^ 2 = scale ^ d * ψ (scale • x) ^ 2 := by
      rw [electronDilation, mul_pow, Real.sq_sqrt hpowpos.le]
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun y => ψ y ^ 2) scale, hfin, smul_eq_mul, abs_of_pos (by positivity), hNorm]
    field_simp
  · have hgrad (x : EuclideanSpace ℝ (Fin d)) :
        ‖fderiv ℝ (electronDilation scale ψ) x‖ ^ 2 =
          scale ^ d * scale ^ 2 * ‖fderiv ℝ ψ (scale • x)‖ ^ 2 := by
      have hfun : electronDilation scale ψ = √(scale ^ d) • (fun x => ψ (scale • x)) := by
        funext x; simp [electronDilation]
      rw [hfun, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hscale, mul_pow, mul_pow, Real.sq_sqrt hpowpos.le]
      ring
    simp_rw [hgrad]
    exact (hGrad.comp_smul hs0).const_mul _
  · have hpt (x : EuclideanSpace ℝ (Fin d)) :
        diatomicCoulomb P Zn a R x * electronDilation scale ψ x ^ 2 =
          scale ^ d * scale *
            (diatomicCoulomb P Zn a (scale * R) (scale • x) * ψ (scale • x) ^ 2) := by
      rw [diatomicCoulomb_homogeneous P Zn a R scale hscale x, electronDilation, mul_pow,
        Real.sq_sqrt hpowpos.le]
      ring
    simp_rw [hpt]
    exact (hPot.comp_smul hs0).const_mul _

/-- The dilation by `1` is the identity. -/
theorem electronDilation_one {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    electronDilation 1 ψ = ψ := by
  funext x
  simp [electronDilation]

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
  set T : ℝ → ℝ := fun r => kineticForm (ψ r) with hT
  -- the variational inequality along the dilation path
  have hIneq : ∀ scale : ℝ, 0 < scale →
      0 ≤ (E (scale * R) - E (1 * R)) + (scale - 1) * (scale * T (scale * R) + E (scale * R)) := by
    intro scale hscale
    have hpos : 0 < scale * R := mul_pos hscale hR
    have h := hGround _ (electronDilation_isCoulombTrialState P Zn a R scale hscale
      (ψ (scale * R)) (hTrial _ hpos))
    rw [diatomic_dilated_energy P Zn a ψ R scale hscale] at h
    have hE := hEnergy _ hpos
    rw [one_mul]
    simp only [hT]
    nlinarith [h, hE]
  -- derivative of the energy along the path
  have hLength : HasDerivAt (fun scale : ℝ => scale * R) R 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const R
  have hDeriv' : HasDerivAt E dE ((1 : ℝ) * R) := by simpa using hDeriv
  have hScaledEnergy : HasDerivAt (fun scale => E (scale * R)) (dE * R) 1 :=
    hDeriv'.comp 1 hLength
  have hK1 : ContinuousAt T (1 * R) := by rw [one_mul]; exact hKinetic
  have hScaledKinetic : ContinuousAt (fun scale => T (scale * R)) 1 :=
    ContinuousAt.comp (g := T) hK1 hLength.continuousAt
  set g : ℝ → ℝ := fun scale => scale * T (scale * R) + E (scale * R) with hg
  have hgc : ContinuousAt g 1 :=
    (continuousAt_id.mul hScaledKinetic).add hScaledEnergy.continuousAt
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hScaledEnergy
  have hSum : Tendsto (fun scale => slope (fun scale => E (scale * R)) 1 scale + g scale)
      (𝓝[≠] (1 : ℝ)) (𝓝 (dE * R + g 1)) :=
    hSlope.add (hgc.tendsto.mono_left nhdsWithin_le_nhds)
  have hform : ∀ scale : ℝ, scale ≠ 1 →
      (scale - 1) * (slope (fun scale => E (scale * R)) 1 scale + g scale) =
        (E (scale * R) - E (1 * R)) + (scale - 1) * (scale * T (scale * R) + E (scale * R)) := by
    intro scale hne
    have hne' : scale - 1 ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_field, hg]
    field_simp
  have hUpper : dE * R + g 1 ≤ 0 := by
    refine le_of_tendsto (hSum.mono_left (nhdsWithin_mono _
      (fun x (hx : x ∈ Iio (1 : ℝ)) => mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx))))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with scale hs
    have h := hIneq scale hs.1
    rw [← hform scale (ne_of_lt hs.2)] at h
    have hneg : scale - 1 < 0 := by linarith [hs.2]
    nlinarith
  have hLower : 0 ≤ dE * R + g 1 := by
    refine ge_of_tendsto (hSum.mono_left (nhdsWithin_mono _
      (fun x (hx : x ∈ Ioi (1 : ℝ)) => mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx))))) ?_
    filter_upwards [self_mem_nhdsWithin] with scale (hs : 1 < scale)
    have h := hIneq scale (by linarith)
    rw [← hform scale (ne_of_gt hs)] at h
    have hpos : 0 < scale - 1 := by linarith
    nlinarith
  have hg1 : g 1 = T R + E R := by simp [hg]
  have hER := hEnergy R hR
  have hzero : dE * R + g 1 = 0 := le_antisymm hUpper hLower
  rw [hg1, hER] at hzero
  simp only [hT] at hzero
  linarith

end Coelestis.Bonding
