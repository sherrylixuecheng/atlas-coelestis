import Coelestis.Elasticity.HertzUnilateralContact
import Coelestis.Elasticity.HertzContactPressureUniqueness
import Coelestis.Elasticity.HertzPlanarCoulombWork

/-!
# EA-22 · Selection of the Hertz pressure by unilateral Boussinesq contact

At positive load, effective curvature radius and modulus, consider a nonnegative, continuous,
bounded and integrable pressure on the entire Euclidean plane, with arbitrary scalar approach.
Use the parabolic undeformed gap and the Boussinesq surface response. If the pressure carries
the load, the gap is nonnegative, and pressure and gap are complementary everywhere, then the
pressure is the semi-ellipsoidal Hertz profile and the approach is the Hertz approach.

For the difference of two pressures, Fubini identifies the integrated pressure-response
work with the positive compliance times the planar Coulomb quadratic form. Strict positivity
and equal-load complementarity identify the pressures. The centre is under positive pressure,
so the equality of displacements there also identifies the approaches.
The uniqueness class in particular includes continuous compactly supported pressures. The
three-dimensional derivation of the Boussinesq Green law and exact spherical gaps are outside
this parabolic surface model.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set Filter ContinuumMechanics.Contact

namespace Coelestis.Elasticity

/-- Boussinesq displacement for a general pressure on the Euclidean surface. -/
noncomputable def hertzBoussinesqResponse (E : ℝ) (p : ℂ → ℝ) (x : ℂ) : ℝ :=
  E⁻¹ / π * ∫ y : ℂ, p y * ‖y - x‖⁻¹

private lemma hertz_response_work {E : ℝ} {p q : ℂ → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpInt : Integrable p) (hqInt : Integrable q)
    {M : ℝ} (hM : 0 ≤ M) (hpBound : ∀ x, |p x| ≤ M) (hqBound : ∀ x, |q x| ≤ M) :
    let d := fun x => p x - q x
    let w := fun x => d x * (hertzBoussinesqResponse E p x - hertzBoussinesqResponse E q x)
    Integrable w ∧ (∫ x, w x) =
      E⁻¹ / π * ∫ z, planarCoulombPair d d z ∂((volume : Measure ℂ).prod volume) := by
  let d := fun x => p x - q x
  let w := fun x => d x * (hertzBoussinesqResponse E p x - hertzBoussinesqResponse E q x)
  have hd : Measurable d := hp.sub hq
  have hdInt : Integrable d := hpInt.sub hqInt
  have hdBound (x : ℂ) : |d x| ≤ M + M := by
    have h := norm_sub_le (p x) (q x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (add_le_add (hpBound x) (hqBound x))
  have hDD := planar_coulomb_pair_integrable hd hd hdInt hdInt (add_nonneg hM hM) hdBound
  have hDP := planar_coulomb_pair_integrable hd hp hdInt hpInt hM hpBound
  have hDQ := planar_coulomb_pair_integrable hd hq hdInt hqInt hM hqBound
  have hWork :
      w =ᵐ[volume] fun x => E⁻¹ / π * ∫ y : ℂ, planarCoulombPair d d (x, y) := by
    filter_upwards [hDP.prod_right_ae, hDQ.prod_right_ae] with x hDPx hDQx
    have hSplit : (fun y => planarCoulombPair d d (x, y)) =
        fun y => planarCoulombPair d p (x, y) - planarCoulombPair d q (x, y) := by
      funext y
      unfold planarCoulombPair d
      ring
    rw [hSplit, integral_sub hDPx hDQx]
    unfold w hertzBoussinesqResponse
    simp_rw [planarCoulombPair, mul_assoc (d x), integral_const_mul, norm_sub_rev x]
    ring
  exact ⟨((hDD.integral_prod_left).const_mul _).congr hWork.symm,
    by rw [integral_congr_ae hWork, integral_const_mul, integral_prod _ hDD]⟩

private lemma hertz_response_of_hertz_pressure (E p₀ a : ℝ) (x : ℂ) :
    hertzBoussinesqResponse E (fun q => hertzPressure p₀ a (q.re, q.im)) x =
      E⁻¹ / π * hertzSurfacePotential p₀ a x := by
  unfold hertzBoussinesqResponse hertzSurfacePotential
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    dsimp only
    rw [Complex.sq_norm]
    simp only [hertzPressure, Complex.normSq_apply, div_eq_mul_inv, pow_two]

/-- The compressive contact solution and its approach are forced by the parabolic geometry,
Boussinesq displacement, complementarity and load balance. -/
theorem hertz_pressure_and_approach_unique {F R E δ : ℝ} {p : ℂ → ℝ}
    (hF : 0 < F) (hR : 0 < R) (hE : 0 < E)
    (hp : Continuous p) (hInt : Integrable p) {M : ℝ} (hM : 0 ≤ M)
    (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) (hLoad : (∫ x : ℂ, p x) = F)
    (hContact : ∀ x : ℂ, let g := hertzBoussinesqResponse E p x - (δ - ‖x‖ ^ 2 / (2 * R))
      0 ≤ g ∧ p x * g = 0) :
    p = (fun x : ℂ => hertzPressure (maxPressure F R E) (contactRadius F R E) (x.re, x.im)) ∧
      δ = approach F R E := by
  let a := contactRadius F R E
  let p₀ := maxPressure F R E
  let q := fun x : ℂ => hertzPressure p₀ a (x.re, x.im)
  let g := fun x : ℂ => hertzBoussinesqResponse E p x - (δ - ‖x‖ ^ 2 / (2 * R))
  let gH := hertzParabolicGap F R E
  have hHertz := hertz_parabolic_unilateral_solution hF hR hE
  have hqLoad : (∫ x : ℂ, q x) = F := hHertz.1
  have hqInt : Integrable q := Integrable.of_integral_ne_zero (hqLoad.trans_ne hF.ne')
  have hq : Continuous q := by
    unfold q hertzPressure
    fun_prop
  have ha : 0 < a := contactRadius_pos hF hR hE
  have hp₀ : 0 < p₀ := by
    change 0 < 3 * F / (2 * π * a ^ 2)
    positivity
  have hqNonneg (x : ℂ) : 0 ≤ q x := (hHertz.2 x).1
  have hqBound (x : ℂ) : q x ≤ p₀ := by
    have hSqrt : √(1 - (x.re ^ 2 + x.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (x.re ^ 2 + x.im ^ 2) / a ^ 2 by positivity]
    exact mul_le_of_le_one_right hp₀.le hSqrt
  let B := max M p₀
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  have hpB (x : ℂ) : p x ≤ B := (hBounds x).2.trans (le_max_left _ _)
  have hqB (x : ℂ) : q x ≤ B := (hqBound x).trans (le_max_right _ _)
  have hGapH (x : ℂ) :
      gH x = hertzBoussinesqResponse E q x - (approach F R E - ‖x‖ ^ 2 / (2 * R)) := by
    unfold gH hertzParabolicGap
    rw [hertz_response_of_hertz_pressure E p₀ a x]
  obtain ⟨hWorkInt, hWorkEq⟩ := hertz_response_work (E := E) hp.measurable hq.measurable
    hInt hqInt hB (fun x => by simpa only [abs_of_nonneg (hBounds x).1] using hpB x)
    (fun x => by simpa only [abs_of_nonneg (hqNonneg x)] using hqB x)
  have hSame : p =ᵐ[volume] q := by
    apply contact_pressure_ae_eq_of_positive_work (g₁ := g) (g₂ := gH)
      (δ₁ := δ) (δ₂ := approach F R E) hInt hqInt (hLoad.trans hqLoad.symm) hWorkInt
    · refine ae_of_all _ fun x => ⟨(hBounds x).1, hqNonneg x, (hContact x).1,
        (hHertz.2 x).2.1, (hContact x).2, (hHertz.2 x).2.2.1, ?_⟩
      rw [hGapH]
      unfold g
      ring
    · intro hDifferent
      have hSharp : p ≠ q := fun hEq => hDifferent (hEq ▸ EventuallyEq.rfl)
      rw [hWorkEq]
      exact mul_pos (by positivity)
        (planar_coulomb_work_pos hp hq hInt hqInt (fun x => (hBounds x).1) hqNonneg hB
          hpB hqB hSharp)
  have hpEq : p = q := Measure.eq_of_ae_eq hSame hp hq
  have hqCentre : q 0 = p₀ := by simp [q, hertzPressure, ha.ne']
  have hgCentre : g 0 = 0 := by
    have hProd : p 0 * g 0 = 0 := (hContact 0).2
    rw [hpEq, hqCentre] at hProd
    exact (mul_eq_zero.mp hProd).resolve_left hp₀.ne'
  have hgHCentre : gH 0 = 0 := (hHertz.2 0).2.2.2.mpr (by simpa using ha.le)
  have hApproach : δ = approach F R E := by
    unfold g at hgCentre
    rw [hpEq] at hgCentre
    rw [hGapH] at hgHCentre
    linarith only [hgCentre, hgHCentre]
  exact ⟨hpEq, hApproach⟩

end Coelestis.Elasticity
