import Coelestis.ClassicalDynamics.Langevin
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MD-07 · Nosé–Hoover stationary density and canonical marginal

There are finitely many position and momentum coordinates with common mass m > 0, a
differentiable potential, inverse temperature β > 0, and one thermostat with inertia Q > 0.
For the stationary continuity equation, the position and momentum transport terms cancel
except for the friction terms. Those cancel the thermostat-coordinate divergence after summing
over the momentum coordinates. Integrating the resulting density over the thermostat variable
leaves the Gibbs density times a positive Gaussian normalization factor.
The normalized time-average result assumes convergence of the extended equilibrium average.
Establishing the global flow, invariance of its probability law and its ergodicity is separate.
-/

namespace Coelestis.ClassicalDynamics

open MeasureTheory Filter
open scoped Topology
open scoped BigOperators

local notation "Phase" "[" n "]" => EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Unnormalized extended Boltzmann density with thermostat energy Qξ²/2. -/
noncomputable def noseHooverDensity {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : ℝ :=
  Real.exp (-β * (langevinHamiltonianEuclid m U q p + Q * ξ ^ 2 / 2))

/-- Divergence of the density flux for the Nosé–Hoover vector field with equal masses.
Its components are p/m, −∇U − ξp and (‖p‖²/m − n/β)/Q. -/
noncomputable def noseHooverFluxDiv {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : ℝ :=
  (∑ i : Fin n,
    ((p i / m) * fderiv ℝ (fun q' => ρ q' p ξ) q (EuclideanSpace.single i 1) +
      fderiv ℝ (fun p' =>
        (-fderiv ℝ U q (EuclideanSpace.single i 1) - ξ * p' i) * ρ q p' ξ)
        p (EuclideanSpace.single i 1))) +
    ((‖p‖ ^ 2 / m - n / β) / Q) * deriv (ρ q p) ξ

/-- The extended Boltzmann density solves the stationary Nosé–Hoover continuity equation
pointwise. This is the local flux identity for a differentiable potential. -/
theorem noseHoover_fluxDiv_eq_zero {n : ℕ} {m β Q : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hQ : 0 < Q)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    noseHooverFluxDiv m β Q U (noseHooverDensity m β Q U) q p ξ = 0 := by
  unfold noseHooverFluxDiv
  set ρ := noseHooverDensity m β Q U
  have hq : HasFDerivAt (fun q' => ρ q' p ξ)
      (ρ q p ξ • (-β) • fderiv ℝ U q) q :=
    ((((hU q).hasFDerivAt.const_add (‖p‖ ^ 2 / (2 * m))).add_const
      (Q * ξ ^ 2 / 2)).const_mul (-β)).exp
  have hnorm : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin n) => ‖p'‖ ^ 2)
      (2 • innerSL ℝ p) p := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hp : HasFDerivAt (fun p' => ρ q p' ξ)
      (ρ q p ξ • (-β) • ((2 * m)⁻¹ • (2 • innerSL ℝ p))) p := by
    have h := (((hnorm.const_mul (2 * m)⁻¹).add_const (U q)).add_const
      (Q * ξ ^ 2 / 2)).const_mul (-β)
    convert h.exp using 1 <;> simp [ρ, noseHooverDensity, langevinHamiltonianEuclid,
      div_eq_inv_mul]
  have hξ : HasDerivAt (ρ q p) (ρ q p ξ * (-β * (Q * ξ))) ξ := by
    have h := (((((hasDerivAt_id ξ).pow 2).const_mul Q).div_const 2).const_add
      (langevinHamiltonianEuclid m U q p)).const_mul (-β)
    convert h.exp using 1
    · rfl
    · simp only [ρ, noseHooverDensity, Pi.pow_apply, id_eq, Nat.cast_ofNat]
      ring
  have hcoord (i : Fin n) :
      (p i / m) * fderiv ℝ (fun q' => ρ q' p ξ) q (EuclideanSpace.single i 1) +
      fderiv ℝ (fun p' =>
        (-fderiv ℝ U q (EuclideanSpace.single i 1) - ξ * p' i) * ρ q p' ξ)
        p (EuclideanSpace.single i 1) =
      ρ q p ξ * (β * ξ * (p i ^ 2 / m) - ξ) := by
    have hproj : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin n) => p' i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    have hflux := ((hproj.const_mul ξ).const_sub
      (-fderiv ℝ U q (EuclideanSpace.single i 1))).mul hp
    rw [hq.fderiv]
    erw [hflux.fderiv]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, nsmul_eq_mul, Nat.cast_ofNat,
      conj_trivial, EuclideanSpace.coe_proj, PiLp.single_apply, ite_true]
    field_simp
    ring
  simp only [hcoord, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hξ.deriv]
  rw [← Finset.sum_div]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  field_simp [hm.ne', hβ.ne', hQ.ne']
  ring

/-- Integrating out the thermostat coordinate gives the unnormalized Gibbs density times
the explicitly evaluated Gaussian factor. -/
theorem noseHoover_integral_thermostat {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ : ℝ, noseHooverDensity m β Q U q p ξ) =
      langevinGibbsEuclid m β U q p * Real.sqrt (Real.pi / (β * Q / 2)) := by
  simp only [noseHooverDensity, langevinGibbsEuclid]
  calc
    (∫ ξ : ℝ, Real.exp (-β * (langevinHamiltonianEuclid m U q p + Q * ξ ^ 2 / 2))) =
        ∫ ξ : ℝ, Real.exp (-β * langevinHamiltonianEuclid m U q p) *
          Real.exp (-(β * Q / 2) * ξ ^ 2) := by
      congr 1
      funext ξ
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by rw [integral_const_mul, integral_gaussian]

/-- Normalized averaging of a physical observable against the extended Gibbs weight
equals normalized canonical averaging. Integrability of the physical weights is
explicit so that the Bochner integrals represent expectations. -/
theorem noseHoover_canonical_average {n : ℕ} (m : ℝ) {β Q : ℝ}
    (hβ : 0 < β) (hQ : 0 < Q) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Phase[n] → ℝ)
    (hZ : 0 < ∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2)
    (_hA : Integrable (fun x => A x * langevinGibbsEuclid m β U x.1 x.2)) :
    (∫ x : Phase[n], A x * (∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)) /
        (∫ x : Phase[n], ∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ) =
      (∫ x : Phase[n], A x * langevinGibbsEuclid m β U x.1 x.2) /
        (∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2) := by
  simp_rw [noseHoover_integral_thermostat, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const]
  have hGaussian : 0 < Real.sqrt (Real.pi / (β * Q / 2)) :=
    Real.sqrt_pos.2 (div_pos Real.pi_pos (div_pos (mul_pos hβ hQ) (by norm_num)))
  field_simp [hGaussian.ne', hZ.ne']

/-- If the trajectory time average has the extended equilibrium limit for a physical observable,
then it converges to the canonical expectation. The hypothesis isolates the orbitwise
averaging step, which requires a global ergodic flow and a typical initial state. -/
theorem noseHoover_ergodic_average {n : ℕ} (m : ℝ) {β Q : ℝ}
    (hβ : 0 < β) (hQ : 0 < Q) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Phase[n] → ℝ)
    (hZ : 0 < ∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2)
    (hA : Integrable (fun x => A x * langevinGibbsEuclid m β U x.1 x.2))
    (path : ℝ → Phase[n])
    (_hTime : ∀ t > 0, IntervalIntegrable (fun s => A (path s)) volume 0 t)
    (hExtended : Tendsto (fun t => (∫ s in 0..t, A (path s)) / t) atTop (𝓝
      ((∫ x : Phase[n], A x * (∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)) /
        (∫ x : Phase[n], ∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)))) :
    Tendsto (fun t => (∫ s in 0..t, A (path s)) / t) atTop (𝓝
      ((∫ x : Phase[n], A x * langevinGibbsEuclid m β U x.1 x.2) /
        (∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2))) := by
  rwa [noseHoover_canonical_average m hβ hQ U A hZ hA] at hExtended

end Coelestis.ClassicalDynamics
