import Coelestis.Bonding.MolecularVirial
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# CB-16 · Coulomb scaling of the dilated diatomic eigenstate

**What changes against CB-16.1.** `Bonding.MolecularVirial` assumes the scaling law `hScale`:
take the eigenstate at bond length `λR` and dilate it back to the length scale of the molecule
at `R`; its energy in the Hamiltonian at `R` is `λ² T(λR) + λ V(λR)`. Here that law is derived
for the clamped-nuclei Coulomb Hamiltonian of a diatomic, as an identity of integrals over the
electronic configuration space. The stationarity hypothesis `hStationary` stays.

**Setting.** The electronic configuration space is `X = EuclideanSpace ℝ (Fin d)` (for `N`
electrons `d = 3N`) with Lebesgue measure; atomic units. The position of electron `i` is
`P i x`, for continuous linear maps `P i : X → ℝ³` (coordinate projections in the physical case).
The nuclei sit at `R • a 0` and `R • a 1` with charges `Zn 0`, `Zn 1`. The potential at bond
length `R` (`diatomicCoulomb`) is electron–nucleus attraction plus electron–electron repulsion
(pairs `i < j`) plus nuclear repulsion `Zn 0 Zn 1/(R |a 0 − a 1|)`. Expectations of a real state
`ψ` are taken as quadratic forms:
* the kinetic energy `½ ∫ |∇ψ|²` (`kineticForm`);
* the potential energy `∫ V ψ²` (`potentialForm`).

The dilation is `(U_λ ψ)(x) = λ^{d/2} ψ(λx)` (`electronDilation`).

**Results.**
* `diatomicCoulomb_homogeneous`: `V_R(x) = λ V_{λR}(λx)` for `λ > 0`; Coulomb terms are
  homogeneous of degree `−1` in all lengths.
* `kineticForm_dilation`: `T[U_λ ψ] = λ² T[ψ]`.
* `potentialForm_dilation`: `⟨U_λψ, V_R U_λψ⟩ = λ ⟨ψ, V_{λR} ψ⟩`.
* `diatomic_dilated_energy`: the energy of `U_λ ψ_{λR}` in the Hamiltonian at `R` is
  `λ² T(λR) + λ V(λR)` for every branch `ψ_r` and every `λ > 0`. This is `hScale` of CB-16.1.
* `diatomic_molecular_virial_coulomb`: CB-16.1 with `hScale` discharged. For a branch of states
  with `E = T + V`, `E` differentiable at `R`, `T` continuous at `R`, and the dilated energy
  stationary at `λ = 1`, `2T + V = −R dE/dR`.

**Proof sketch.** `fderiv (ψ ∘ (λ •)) x = λ fderiv ψ (λx)` (`fderiv_comp_smul`), and the Haar
change of variables `∫ f(λx) dx = λ^{−d} ∫ f` (`integral_comp_smul`) needs no integrability. The
homogeneity of the potential follows from linearity of `P i` and `‖λ v‖ = λ‖v‖`.

**Not covered.** Stationarity of the dilated energy at `λ = 1` (it follows from the variational
principle for an exact eigenstate in the Coulomb form domain, not available here); existence and
regularity of the eigenstate branch; spin and permutation symmetry, which do not affect the
scaling.

Catalogue id: CB-16. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Bonding

open MeasureTheory Filter
open scoped Topology

/-- Clamped-nuclei Coulomb potential of a diatomic at bond length `R`: electron–nucleus
attraction, electron–electron repulsion over pairs `i < j`, and nuclear repulsion, with electron
positions `P i x` and nuclear positions `R • a A`. -/
noncomputable def diatomicCoulomb {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, ∑ A, -Zn A / ‖P i x - R • a A‖) +
    (∑ i, ∑ j, if i < j then 1 / ‖P i x - P j x‖ else 0) +
    Zn 0 * Zn 1 / (R * ‖a 0 - a 1‖)

/-- Kinetic energy `½ ∫ |∇ψ|²` of a real electronic state (quadratic form of `−½Δ`). -/
noncomputable def kineticForm {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  1 / 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2

/-- Potential energy `∫ V ψ²` of a real electronic state. -/
noncomputable def potentialForm {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, V x * ψ x ^ 2

/-- Norm-preserving dilation of the electronic coordinates, `(U_λ ψ)(x) = λ^{d/2} ψ(λx)`. -/
noncomputable def electronDilation {d : ℕ} (scale : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(scale ^ d) * ψ (scale • x)

/-- **Coulomb homogeneity.** `V_R(x) = λ V_{λR}(λx)` for `λ > 0`. -/
theorem diatomicCoulomb_homogeneous {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (R scale : ℝ) (hscale : 0 < scale)
    (x : EuclideanSpace ℝ (Fin d)) :
    diatomicCoulomb P Zn a R x = scale * diatomicCoulomb P Zn a (scale * R) (scale • x) := by
  unfold diatomicCoulomb
  have hs0 : scale ≠ 0 := hscale.ne'
  have hn (v : EuclideanSpace ℝ (Fin 3)) : ‖scale • v‖ = scale * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
  have h1 (i : Fin N) (A : Fin 2) :
      P i (scale • x) - (scale * R) • a A = scale • (P i x - R • a A) := by
    rw [map_smul, smul_sub, mul_smul]
  have h2 (i j : Fin N) : P i (scale • x) - P j (scale • x) = scale • (P i x - P j x) := by
    rw [map_smul, map_smul, smul_sub]
  simp only [h1, h2, hn]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rcases eq_or_ne ‖P i x - R • a A‖ 0 with h | h
    · rw [h]; simp
    · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rcases eq_or_ne ‖P i x - P j x‖ 0 with h | h
      · rw [h]; simp
      · field_simp
    · simp
  · rcases eq_or_ne (R * ‖a 0 - a 1‖) 0 with h | h
    · rw [show scale * R * ‖a 0 - a 1‖ = scale * (R * ‖a 0 - a 1‖) by ring, h]; simp
    · field_simp

private theorem dilation_eq_smul {d : ℕ} (scale : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    electronDilation scale ψ = √(scale ^ d) • (fun x => ψ (scale • x)) := by
  funext x
  simp [electronDilation]

private theorem finrank_euclid (d : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  simp

/-- **Kinetic scaling.** `T[U_λ ψ] = λ² T[ψ]` for `λ > 0`. -/
theorem kineticForm_dilation {d : ℕ} (scale : ℝ) (hscale : 0 < scale)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticForm (electronDilation scale ψ) = scale ^ 2 * kineticForm ψ := by
  unfold kineticForm
  rw [dilation_eq_smul, fderiv_const_smul_field]
  have hgrad (x : EuclideanSpace ℝ (Fin d)) :
      ‖(√(scale ^ d) • fderiv ℝ (fun x => ψ (scale • x))) x‖ ^ 2 =
        scale ^ d * scale ^ 2 * ‖fderiv ℝ ψ (scale • x)‖ ^ 2 := by
    rw [Pi.smul_apply, fderiv_comp_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hscale, mul_pow,
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hgrad]
  rw [integral_const_mul,
    Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun y => ‖fderiv ℝ ψ y‖ ^ 2) scale, finrank_euclid, smul_eq_mul,
    abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < scale ^ d := by positivity
  field_simp

/-- **Potential scaling.** `⟨U_λψ, V_R U_λψ⟩ = λ ⟨ψ, V_{λR} ψ⟩` for `λ > 0`. -/
theorem potentialForm_dilation {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (R scale : ℝ) (hscale : 0 < scale)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    potentialForm (diatomicCoulomb P Zn a R) (electronDilation scale ψ) =
      scale * potentialForm (diatomicCoulomb P Zn a (scale * R)) ψ := by
  unfold potentialForm
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      diatomicCoulomb P Zn a R x * electronDilation scale ψ x ^ 2 =
        scale ^ d * scale *
          (diatomicCoulomb P Zn a (scale * R) (scale • x) * ψ (scale • x) ^ 2) := by
    rw [diatomicCoulomb_homogeneous P Zn a R scale hscale x, electronDilation, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun y => diatomicCoulomb P Zn a (scale * R) y * ψ y ^ 2) scale, finrank_euclid,
    smul_eq_mul, abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < scale ^ d := by positivity
  field_simp

/-- **The dilated eigenstate energy (`hScale` of CB-16.1).** For a branch of electronic states
`ψ r` and `λ > 0`, the energy of `U_λ ψ_{λR}` in the Coulomb Hamiltonian at bond length `R` is
`λ² T(λR) + λ V(λR)`, with `T r = T[ψ_r]` and `V r = ⟨ψ_r, V_r ψ_r⟩`. -/
theorem diatomic_dilated_energy {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (R scale : ℝ) (hscale : 0 < scale) :
    kineticForm (electronDilation scale (ψ (scale * R))) +
        potentialForm (diatomicCoulomb P Zn a R) (electronDilation scale (ψ (scale * R))) =
      scale ^ 2 * kineticForm (ψ (scale * R)) +
        scale * potentialForm (diatomicCoulomb P Zn a (scale * R)) (ψ (scale * R)) := by
  rw [kineticForm_dilation scale hscale, potentialForm_dilation P Zn a R scale hscale]

/-- **Molecular virial theorem with the Coulomb scaling derived (CB-16.1 without `hScale`).**
Let `ψ r` be a branch of electronic states of the diatomic Coulomb Hamiltonian with energy
`E r = T r + V r` for `r > 0`, where `T r = T[ψ_r]` and `V r = ⟨ψ_r, V_r ψ_r⟩`. If `E` is
differentiable at `R > 0` and `T` is continuous at `R`, and the energy of the dilated states
`U_λ ψ_{λR}` in the Hamiltonian at `R` is stationary at `λ = 1`, then `2T + V = −R dE/dR`. -/
theorem diatomic_molecular_virial_coulomb {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Zn : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (E : ℝ → ℝ) (R dE : ℝ) (hR : 0 < R)
    (hEnergy : ∀ r > 0, E r =
      kineticForm (ψ r) + potentialForm (diatomicCoulomb P Zn a r) (ψ r))
    (hDeriv : HasDerivAt E dE R)
    (hKinetic : ContinuousAt (fun r => kineticForm (ψ r)) R)
    (hStationary : HasDerivAt (fun scale => kineticForm (electronDilation scale (ψ (scale * R))) +
        potentialForm (diatomicCoulomb P Zn a R) (electronDilation scale (ψ (scale * R)))) 0 1) :
    2 * kineticForm (ψ R) + potentialForm (diatomicCoulomb P Zn a R) (ψ R) = -R * dE := by
  refine diatomic_molecular_virial E (fun r => kineticForm (ψ r))
    (fun r => potentialForm (diatomicCoulomb P Zn a r) (ψ r))
    (fun scale => kineticForm (electronDilation scale (ψ (scale * R))) +
      potentialForm (diatomicCoulomb P Zn a R) (electronDilation scale (ψ (scale * R))))
    R dE hR hEnergy hDeriv hKinetic ?_ hStationary
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with scale hscale
  exact diatomic_dilated_energy P Zn a ψ R scale hscale

end Coelestis.Bonding
