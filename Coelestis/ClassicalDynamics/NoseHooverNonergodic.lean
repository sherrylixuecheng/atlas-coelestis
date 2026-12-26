import Coelestis.ClassicalDynamics.NoseHoover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Nosé–Hoover orbits that do not sample the canonical ensemble (MD-07)

Theory: the stationary extended density does not make time averages canonical. At a critical
point of the potential the physical variables stay at rest while the thermostat drifts linearly.
For two degrees of freedom in a central potential the angular momentum obeys `L' = -ξ L`, so its
sign is preserved by every orbit.
Assumptions: equal masses, one thermostat, the vector field of MD-07.1; the orbit is given on the
whole real line. The averaging result keeps the integrability hypothesis of MD-07.4.
Results: the rest orbit, preservation of the sign of `L`, and for every orbit with `L(0) > 0` a
bounded observable with time average `1` and canonical average `0`.
Proof sketch: integrating factor for `L`; the canonical integral is odd under `p ↦ -p`.
Not covered: global existence of orbits, one-dimensional potentials (known through KAM theory).
Catalogue id: MD-07. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open MeasureTheory Filter
open scoped Topology

/-- Orbits of the Nosé–Hoover vector field used in `noseHooverFluxDiv`. -/
def IsNoseHooverOrbit {n : ℕ} (m β Q : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) (ξ : ℝ → ℝ) : Prop :=
  ∀ t, (∀ i, HasDerivAt (fun s => q s i) (p t i / m) t) ∧
    (∀ i, HasDerivAt (fun s => p s i)
      (-fderiv ℝ U (q t) (EuclideanSpace.single i 1) - ξ t * p t i) t) ∧
    HasDerivAt ξ ((‖p t‖ ^ 2 / m - n / β) / Q) t

/-- Angular momentum in the plane. -/
def planarAngularMomentum (q p : EuclideanSpace ℝ (Fin 2)) : ℝ := q 0 * p 1 - q 1 * p 0

/-- At a critical point of the potential the physical variables rest forever. -/
theorem noseHoover_rest_orbit {n : ℕ} (m β Q ξ₀ : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n)) (hCritical : fderiv ℝ U q₀ = 0) :
    IsNoseHooverOrbit m β Q U (fun _ => q₀) (fun _ => 0)
      (fun t => ξ₀ + (0 - n / β) / Q * t) := by
  intro t
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · exact (hasDerivAt_const t (q₀ i)).congr_deriv (by simp)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [hCritical])
  · exact (((hasDerivAt_id' t).const_mul ((0 - n / β) / Q)).const_add ξ₀).congr_deriv (by simp)

/-- In a central planar potential the angular momentum is damped by the thermostat variable. -/
theorem noseHoover_angularMomentum_hasDerivAt {m β Q : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ) (t : ℝ) :
    HasDerivAt (fun s => planarAngularMomentum (q s) (p s))
      (-ξ t * planarAngularMomentum (q t) (p t)) t := by
  obtain ⟨hq, hp, -⟩ := hOrbit t
  refine (((hq 0).fun_mul (hp 1)).fun_sub ((hq 1).fun_mul (hp 0))).congr_deriv ?_
  unfold planarAngularMomentum
  linear_combination -hCentral (q t)

/-- The angular momentum keeps its sign along the whole orbit. -/
theorem noseHoover_angularMomentum_pos {m β Q : ℝ} {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ)
    (hStart : 0 < planarAngularMomentum (q 0) (p 0)) (t : ℝ) :
    0 < planarAngularMomentum (q t) (p t) := by
  have hξ : Continuous ξ :=
    continuous_iff_continuousAt.mpr fun s => (hOrbit s).2.2.continuousAt
  have hPrimitive (s : ℝ) : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, ξ r) (ξ s) s :=
    (hξ.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hProduct (s : ℝ) : HasDerivAt (fun u => planarAngularMomentum (q u) (p u) *
      Real.exp (∫ r in (0 : ℝ)..u, ξ r)) 0 s := by
    refine ((noseHoover_angularMomentum_hasDerivAt hCentral hOrbit s).fun_mul
      (hPrimitive s).exp).congr_deriv ?_
    ring
  have hConst : planarAngularMomentum (q t) (p t) * Real.exp (∫ r in (0 : ℝ)..t, ξ r) =
      planarAngularMomentum (q 0) (p 0) * Real.exp (∫ r in (0 : ℝ)..(0 : ℝ), ξ r) :=
    is_const_of_deriv_eq_zero (fun s => (hProduct s).differentiableAt)
      (fun s => (hProduct s).deriv) t 0
  have hPos : 0 < planarAngularMomentum (q t) (p t) * Real.exp (∫ r in (0 : ℝ)..t, ξ r) := by
    rw [hConst]
    exact mul_pos hStart (Real.exp_pos _)
  exact pos_of_mul_pos_left hPos (Real.exp_pos _).le

/-- The canonical integral of the sign of the angular momentum vanishes. -/
theorem canonical_integral_sign_angularMomentum (m β : ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hA : Integrable (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2) = 0 := by
  rw [Measure.volume_eq_prod] at hA ⊢
  rw [integral_prod _ hA]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  have hOdd (p : EuclideanSpace ℝ (Fin 2)) :
      Real.sign (planarAngularMomentum q (-p)) * langevinGibbsEuclid m β U q (-p) =
        -(Real.sign (planarAngularMomentum q p) * langevinGibbsEuclid m β U q p) := by
    have hL : planarAngularMomentum q (-p) = -planarAngularMomentum q p := by
      unfold planarAngularMomentum
      simp only [PiLp.neg_apply]
      ring
    have hG : langevinGibbsEuclid m β U q (-p) = langevinGibbsEuclid m β U q p := by
      simp only [langevinGibbsEuclid, langevinHamiltonianEuclid, norm_neg]
    rw [hL, hG, Real.sign_neg, neg_mul]
  have hReflect := integral_neg_eq_self
    (fun p : EuclideanSpace ℝ (Fin 2) =>
      Real.sign (planarAngularMomentum q p) * langevinGibbsEuclid m β U q p) volume
  simp only [hOdd, integral_neg] at hReflect
  show (∫ p : EuclideanSpace ℝ (Fin 2),
    Real.sign (planarAngularMomentum q p) * langevinGibbsEuclid m β U q p) = 0
  linarith

/-- Counterexample to orbitwise canonical sampling: along every orbit with positive initial
angular momentum the sign of the angular momentum has time average `1`, and its canonical
average is `0`. -/
theorem noseHoover_central_time_average_fails {m β Q : ℝ} {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    (hA : Integrable (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ)
    (hStart : 0 < planarAngularMomentum (q 0) (p 0)) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t,
        Real.sign (planarAngularMomentum (q s) (p s))) / t) atTop (𝓝 1) ∧
      ¬ Tendsto (fun t => (∫ s in (0 : ℝ)..t,
          Real.sign (planarAngularMomentum (q s) (p s))) / t) atTop
        (𝓝 ((∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2) /
          ∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            langevinGibbsEuclid m β U x.1 x.2)) := by
  have hSign (s : ℝ) : Real.sign (planarAngularMomentum (q s) (p s)) = 1 :=
    Real.sign_of_pos (noseHoover_angularMomentum_pos hCentral hOrbit hStart s)
  have hLimit : Tendsto (fun t => (∫ s in (0 : ℝ)..t,
      Real.sign (planarAngularMomentum (q s) (p s))) / t) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [hSign, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact (div_self ht.ne').symm
  refine ⟨hLimit, fun hCanonical => ?_⟩
  rw [canonical_integral_sign_angularMomentum m β U hA, zero_div] at hCanonical
  exact one_ne_zero (tendsto_nhds_unique hLimit hCanonical)

end Coelestis.ClassicalDynamics
