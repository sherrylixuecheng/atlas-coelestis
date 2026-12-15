import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Keesom and Debye orientation energies (IM-12)

Take the separation along the third coordinate axis and sample each rigid dipole independently
and uniformly from the six signed coordinate directions. This finite distribution has the
first and second moments of isotropic directions. In the point-dipole approximation, the
Keesom thermal mean uses Boltzmann weights and its derivative at inverse thermal energy
`β = 0` gives the leading term. For Debye induction, a permanent dipole acts on an isotropically
polarizable partner with energy `-α |E|² / 2`, averaged with the uniform orientation weights.
The proof evaluates the first two moments of the interaction and differentiates the finite
Boltzmann quotient. The theorems assume `c > 0` and `R > 0`; the induction result also assumes
`α ≥ 0`. Continuous spherical integration and higher-order thermal terms are outside the model.
-/

open scoped BigOperators Matrix

namespace Coelestis.Intermolecular

/-- Six equiprobable unit directions with isotropic first and second moments. -/
def orientationAxis (i : Fin 6) : Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] i

/-- Fixed-orientation interaction of two point dipoles, with the separation along the third
axis. The amplitude is `μ₁ μ₂ / (c R³)`, where `c = 4π ε₀` in SI units. -/
noncomputable def orientationPairEnergy (amplitude : ℝ) (p : Fin 6 × Fin 6) : ℝ :=
  amplitude * ((orientationAxis p.1 ⬝ᵥ orientationAxis p.2) -
    3 * orientationAxis p.1 2 * orientationAxis p.2 2)

/-- Normalized Boltzmann mean of the dipole–dipole energy at inverse thermal energy `β`. -/
noncomputable def keesomThermalMean (c R μ₁ μ₂ β : ℝ) : ℝ :=
  let U := orientationPairEnergy (μ₁ * μ₂ / (c * R ^ 3))
  (∑ p, U p * Real.exp (-β * U p)) / (∑ p, Real.exp (-β * U p))

/-- Uniform mean of the one-sided induced-dipole energy `-α |E|² / 2`. The axial
component of the unit permanent dipole is `orientationAxis i 2`, so the squared dipole field
contributes the angular factor `1 + 3 * (orientationAxis i 2)²`. -/
noncomputable def debyeOrientationMean (c R μ α : ℝ) : ℝ :=
  (∑ i : Fin 6, -(α / 2) * (μ / (c * R ^ 3)) ^ 2 *
    (1 + 3 * (orientationAxis i 2) ^ 2)) / 6

private theorem orientation_pair_moments (a : ℝ) :
    (∑ p, orientationPairEnergy a p) = 0 ∧
      (∑ p, orientationPairEnergy a p ^ 2) = 24 * a ^ 2 := by
  have hfirst : (∑ p, orientationPairEnergy 1 p) = 0 := by
    norm_num [orientationPairEnergy, orientationAxis, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
  have hsecond : (∑ p, orientationPairEnergy 1 p ^ 2) = 24 := by
    norm_num [orientationPairEnergy, orientationAxis, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
  have hscale (p : Fin 6 × Fin 6) :
      orientationPairEnergy a p = a * orientationPairEnergy 1 p := by
    simp [orientationPairEnergy]
  constructor
  · simp_rw [hscale]
    rw [← Finset.mul_sum, hfirst, mul_zero]
  · simp_rw [hscale, mul_pow]
    rw [← Finset.mul_sum, hsecond, mul_comm]

/-- The thermal mean vanishes at infinite temperature and its leading coefficient in `β`
is the Keesom coefficient for internal energy. -/
theorem keesom_thermalMean_highTemperature (c R μ₁ μ₂ : ℝ)
    (_hc : 0 < c) (_hR : 0 < R) :
    keesomThermalMean c R μ₁ μ₂ 0 = 0 ∧
      HasDerivAt (keesomThermalMean c R μ₁ μ₂)
        (-(2 * μ₁ ^ 2 * μ₂ ^ 2) / (3 * c ^ 2 * R ^ 6)) 0 := by
  let a := μ₁ * μ₂ / (c * R ^ 3)
  let U := orientationPairEnergy a
  obtain ⟨hfirst, hsecond⟩ := orientation_pair_moments a
  change (∑ p, U p) = 0 at hfirst
  change (∑ p, U p ^ 2) = 24 * a ^ 2 at hsecond
  let N (β : ℝ) := ∑ p, U p * Real.exp (-β * U p)
  let Z (β : ℝ) := ∑ p, Real.exp (-β * U p)
  have hN : N 0 = 0 := by simpa [N] using hfirst
  have hZ : Z 0 = 36 := by norm_num [Z]
  have hexp (p : Fin 6 × Fin 6) :
      HasDerivAt (fun β : ℝ => Real.exp (-β * U p)) (-U p) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).neg).mul_const (U p)).exp
  have hN' : HasDerivAt N (-(24 * a ^ 2)) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun p _ => (hexp p).const_mul (U p))
    have hcoeff : (∑ p, U p * -U p) = -(24 * a ^ 2) := by
      simp_rw [mul_neg, ← pow_two]
      rw [Finset.sum_neg_distrib, hsecond]
    rwa [hcoeff] at h
  have hZ' : HasDerivAt Z 0 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hexp p)
    rwa [Finset.sum_neg_distrib, hfirst, neg_zero] at h
  change N 0 / Z 0 = 0 ∧ HasDerivAt (fun β => N β / Z β) _ 0
  refine ⟨by simp [hN], ?_⟩
  have hquot := hN'.div hZ' (by rw [hZ]; norm_num)
  rw [hN, hZ] at hquot
  convert hquot using 1
  dsimp [a]
  ring

/-- The uniformly averaged Debye induction energy for one permanent and one induced dipole. -/
theorem debye_orientationMean_eq (c R μ α : ℝ)
    (_hc : 0 < c) (_hR : 0 < R) (_hα : 0 ≤ α) :
    debyeOrientationMean c R μ α = -(α * μ ^ 2) / (c ^ 2 * R ^ 6) := by
  have hfield : (∑ i : Fin 6, (1 + 3 * (orientationAxis i 2) ^ 2)) = 12 := by
    norm_num [orientationAxis, Fin.sum_univ_succ]
  unfold debyeOrientationMean
  rw [← Finset.mul_sum, hfield]
  ring

end Coelestis.Intermolecular
