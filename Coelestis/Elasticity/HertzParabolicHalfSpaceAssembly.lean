import Coelestis.Elasticity.HertzPressureSpectrum
import Coelestis.Elasticity.HertzBoussinesqUniqueness

/-!
# EA-22 · Load-controlled contact of two parabolic elastic half-spaces

In the Hertz small-contact model the bodies are isotropic homogeneous
half-spaces, the undeformed gap uses the two quadratic curvatures, and the
contact transmits only compressive normal traction. The pressure is the
same in each inward coordinate system. Each displacement satisfies
Navier–Lamé equilibrium at positive depths. Its direct surface stress
traces are zero shear and minus the contact pressure in the Cauchy normal
component. The actual normal surface displacements add to the effective
Boussinesq response, with compliance equal to the sum of the material
compliances and curvature equal to the sum of the two curvatures.

For prescribed positive total load, the field constructed from the Hertz
profile has the expected contact radius and approach, satisfies load and
unilateral contact, and determines a unique pressure and approach in the
specified surface class. The effective surface-law uniqueness result
applies to bounded continuous integrable pressure; its identification
with the synthesized half-space displacement additionally uses the
inverse-radius weighted Fourier moment. Bulk comparison is within the
decaying-mode construction. Exact curved-domain elasticity is outside
the parabolic half-space model.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter ContinuumMechanics.Contact
open scoped FourierTransform Topology

namespace Coelestis.Elasticity

/-- Interior equilibrium of the synthesized displacement for one body. -/
def hertzHalfSpaceEquilibrium (lam μ : ℝ) (p : ℂ → ℝ) : Prop :=
  let U := boussinesqTangentialSuperposition lam μ p
  let W := boussinesqInwardSuperposition lam μ p
  let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
    boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
  ∀ (x : ℂ) (z : ℝ), 0 < z →
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0

/-- Right-hand surface Cauchy stress traces in the inward coordinates of one body. -/
def hertzHalfSpaceTraction (lam μ : ℝ) (p : ℂ → ℝ) : Prop :=
  let U := boussinesqTangentialSuperposition lam μ p
  let W := boussinesqInwardSuperposition lam μ p
  ∀ v x : ℂ,
    Tendsto (fun z : ℝ => (μ : ℂ) * (boussinesqLineDerivative 0 1 (U v) x z +
      boussinesqLineDerivative v 0 W x z)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun z : ℝ => (lam : ℂ) * (boussinesqLineDerivative 1 0 (U 1) x z +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) x z) +
      ((lam + 2 * μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 W x z)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.ofReal (p x)))

/-- Actual two-body gap from the normal displacement at the plane and both
quadratic curvatures. -/
noncomputable def hertzTwoHalfSpaceGap
    (R₁ R₂ lam₁ μ₁ lam₂ μ₂ δ : ℝ) (p : ℂ → ℝ) (x : ℂ) : ℝ :=
  (boussinesqInwardSuperposition lam₁ μ₁ p x 0).re +
    (boussinesqInwardSuperposition lam₂ μ₂ p x 0).re -
    (δ - (‖x‖ ^ 2 / (2 * R₁) + ‖x‖ ^ 2 / (2 * R₂)))

/-- The two actual half-space surface displacements combine into the effective
Boussinesq law. The assumption on the spectrum is weighted by inverse radius. -/
theorem hertz_two_halfspace_gap_eq {R₁ R₂ lam₁ μ₁ lam₂ μ₂ E₁ E₂ ν₁ ν₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hLamμ₁ : 0 < lam₁ + μ₁) (hE₁ : 0 < E₁)
    (hYoung₁ : E₁ = 2 * μ₁ * (1 + ν₁)) (hLame₁ : (1 - 2 * ν₁) * lam₁ = 2 * μ₁ * ν₁)
    (hμ₂ : 0 < μ₂) (hLamμ₂ : 0 < lam₂ + μ₂) (hE₂ : 0 < E₂)
    (hYoung₂ : E₂ = 2 * μ₂ * (1 + ν₂)) (hLame₂ : (1 - 2 * ν₂) * lam₂ = 2 * μ₂ * ν₂)
    {p : ℂ → ℝ} (hp : Measurable p) (hpInt : Integrable p) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ x, |p x| ≤ M)
    (hWeighted : Integrable (fun ξ : ℂ => ‖𝓕 (fun y => Complex.ofReal (p y)) ξ‖ * ‖ξ‖⁻¹))
    (δ : ℝ) (x : ℂ) :
    hertzTwoHalfSpaceGap R₁ R₂ lam₁ μ₁ lam₂ μ₂ δ p x =
      hertzBoussinesqResponse (effModulus E₁ ν₁ E₂ ν₂) p x -
        (δ - ‖x‖ ^ 2 / (2 * effRadius R₁ R₂)) := by
  have hW₁ := (boussinesq_inward_superposition_trace_of_weighted
    hμ₁ hLamμ₁ hE₁ hYoung₁ hLame₁ hp hpInt hWeighted hM hBound x).2.1
  have hW₂ := (boussinesq_inward_superposition_trace_of_weighted
    hμ₂ hLamμ₂ hE₂ hYoung₂ hLame₂ hp hpInt hWeighted hM hBound x).2.1
  unfold hertzTwoHalfSpaceGap hertzBoussinesqResponse
  rw [hW₁, hW₂, Complex.ofReal_re, Complex.ofReal_re, inv_effModulus,
    show ‖x‖ ^ 2 / (2 * effRadius R₁ R₂) = ‖x‖ ^ 2 / 2 * (effRadius R₁ R₂)⁻¹ by ring,
    inv_effRadius]
  ring

/-- The prescribed-load Hertz solution for two actual synthesized elastic
half-spaces in the parabolic model. -/
theorem hertz_two_parabolic_halfspace_solution {F R₁ R₂ lam₁ μ₁ lam₂ μ₂ E₁ E₂ ν₁ ν₂ : ℝ}
    (hF : 0 < F) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hμ₁ : 0 < μ₁) (hLamμ₁ : 0 < lam₁ + μ₁) (hE₁ : 0 < E₁) (hν₁ : |ν₁| < 1)
    (hYoung₁ : E₁ = 2 * μ₁ * (1 + ν₁)) (hLame₁ : (1 - 2 * ν₁) * lam₁ = 2 * μ₁ * ν₁)
    (hμ₂ : 0 < μ₂) (hLamμ₂ : 0 < lam₂ + μ₂) (hE₂ : 0 < E₂) (hν₂ : |ν₂| < 1)
    (hYoung₂ : E₂ = 2 * μ₂ * (1 + ν₂)) (hLame₂ : (1 - 2 * ν₂) * lam₂ = 2 * μ₂ * ν₂) :
    let R := effRadius R₁ R₂
    let E := effModulus E₁ ν₁ E₂ ν₂
    let a := contactRadius F R E
    let p₀ := maxPressure F R E
    let δ := approach F R E
    let p := fun x : ℂ => hertzPressure p₀ a (x.re, x.im)
    let g := hertzTwoHalfSpaceGap R₁ R₂ lam₁ μ₁ lam₂ μ₂ δ p
    a ^ 3 = 3 * F * R / (4 * E) ∧
    (∫ x : ℂ, p x) = F ∧ (∀ x, 0 ≤ p x ∧ 0 ≤ g x ∧ p x * g x = 0 ∧
      (g x = 0 ↔ ‖x‖ ≤ a)) ∧
    hertzHalfSpaceEquilibrium lam₁ μ₁ p ∧ hertzHalfSpaceEquilibrium lam₂ μ₂ p ∧
    hertzHalfSpaceTraction lam₁ μ₁ p ∧ hertzHalfSpaceTraction lam₂ μ₂ p ∧
    (∀ x, Tendsto (boussinesqInwardSuperposition lam₁ μ₁ p x) atTop (𝓝 0) ∧
      Tendsto (boussinesqInwardSuperposition lam₂ μ₂ p x) atTop (𝓝 0)) := by
  let R := effRadius R₁ R₂
  let E := effModulus E₁ ν₁ E₂ ν₂
  let a := contactRadius F R E
  let p₀ := maxPressure F R E
  let δ := approach F R E
  let p := fun x : ℂ => hertzPressure p₀ a (x.re, x.im)
  let g := hertzTwoHalfSpaceGap R₁ R₂ lam₁ μ₁ lam₂ μ₂ δ p
  have hR : 0 < R := effRadius_pos hR₁ hR₂
  have hE : 0 < E := effModulus_pos hE₁ hE₂ hν₁ hν₂
  have ha : 0 < a := contactRadius_pos hF hR hE
  have hp₀ : 0 < p₀ := by change 0 < 3 * F / (2 * π * a ^ 2); positivity
  have hHertz := hertz_parabolic_unilateral_solution hF hR hE
  have hLoad : (∫ x : ℂ, p x) = F := hHertz.1
  have hp : Measurable p := by unfold p hertzPressure; fun_prop
  have hpInt : Integrable p := Integrable.of_integral_ne_zero (hLoad.trans_ne hF.ne')
  have hBound (x : ℂ) : |p x| ≤ p₀ := by
    have hSqrt : √(1 - (x.re ^ 2 + x.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (x.re ^ 2 + x.im ^ 2) / a ^ 2 by positivity]
    exact (abs_of_nonneg (hHertz.2 x).1).trans_le (mul_le_of_le_one_right hp₀.le hSqrt)
  have hWeighted := hertz_pressure_fourier_weighted_integrable hp₀ ha
  have hDamped := hertz_pressure_damped_moments hp₀ ha
  have hGap (x : ℂ) : g x = hertzParabolicGap F R E x := by
    rw [show g x = _ from hertz_two_halfspace_gap_eq
      hμ₁ hLamμ₁ hE₁ hYoung₁ hLame₁ hμ₂ hLamμ₂ hE₂ hYoung₂ hLame₂
      hp hpInt hp₀.le hBound hWeighted δ x]
    unfold hertzBoussinesqResponse hertzParabolicGap
    congr 2
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [Complex.sq_norm]
      simp only [p, a, p₀, hertzPressure, Complex.normSq_apply, div_eq_mul_inv, pow_two]
  refine ⟨contactRadius_pow_three hF.le hR.le hE.le, hLoad, fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ p x ∧ 0 ≤ g x ∧ p x * g x = 0 ∧ (g x = 0 ↔ ‖x‖ ≤ a)
    rw [hGap]
    exact hHertz.2 x
  · exact fun x _ hz => boussinesq_synthesized_equilibrium_of_pos hμ₁ hLamμ₁ hDamped x hz
  · exact fun x _ hz => boussinesq_synthesized_equilibrium_of_pos hμ₂ hLamμ₂ hDamped x hz
  · exact fun v x => hertz_unregularized_traction_trace hp₀ ha hμ₁ hLamμ₁ v x
  · exact fun v x => hertz_unregularized_traction_trace hp₀ ha hμ₂ hLamμ₂ v x
  · exact fun x => ⟨(boussinesq_inward_superposition_trace_of_weighted
      hμ₁ hLamμ₁ hE₁ hYoung₁ hLame₁ hp hpInt hWeighted hp₀.le hBound x).2.2.2,
      (boussinesq_inward_superposition_trace_of_weighted
        hμ₂ hLamμ₂ hE₂ hYoung₂ hLame₂ hp hpInt hWeighted hp₀.le hBound x).2.2.2⟩

/-- Unilateral contact selects the Hertz pressure and approach for the two
synthesized half-spaces in the continuous bounded integrable class with the
inverse-radius weighted Fourier moment. -/
theorem hertz_two_parabolic_halfspace_pressure_unique
    {F R₁ R₂ lam₁ μ₁ lam₂ μ₂ E₁ E₂ ν₁ ν₂ δ : ℝ}
    (hF : 0 < F) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hμ₁ : 0 < μ₁) (hLamμ₁ : 0 < lam₁ + μ₁) (hE₁ : 0 < E₁) (hν₁ : |ν₁| < 1)
    (hYoung₁ : E₁ = 2 * μ₁ * (1 + ν₁)) (hLame₁ : (1 - 2 * ν₁) * lam₁ = 2 * μ₁ * ν₁)
    (hμ₂ : 0 < μ₂) (hLamμ₂ : 0 < lam₂ + μ₂) (hE₂ : 0 < E₂) (hν₂ : |ν₂| < 1)
    (hYoung₂ : E₂ = 2 * μ₂ * (1 + ν₂)) (hLame₂ : (1 - 2 * ν₂) * lam₂ = 2 * μ₂ * ν₂)
    {p : ℂ → ℝ} (hp : Continuous p) (hpInt : Integrable p) {M : ℝ}
    (hM : 0 ≤ M) (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M)
    (hWeighted : Integrable (fun ξ : ℂ => ‖𝓕 (fun y => Complex.ofReal (p y)) ξ‖ * ‖ξ‖⁻¹))
    (hLoad : (∫ x : ℂ, p x) = F)
    (hContact : ∀ x : ℂ, let g := hertzTwoHalfSpaceGap R₁ R₂ lam₁ μ₁ lam₂ μ₂ δ p x
      0 ≤ g ∧ p x * g = 0) :
    let R := effRadius R₁ R₂
    let E := effModulus E₁ ν₁ E₂ ν₂
    p = (fun x : ℂ => hertzPressure (maxPressure F R E) (contactRadius F R E) (x.re, x.im)) ∧
      δ = approach F R E := by
  apply hertz_pressure_and_approach_unique hF (effRadius_pos hR₁ hR₂)
    (effModulus_pos hE₁ hE₂ hν₁ hν₂) hp hpInt hM hBounds hLoad
  intro x
  have hGap := hertz_two_halfspace_gap_eq (R₁ := R₁) (R₂ := R₂)
    hμ₁ hLamμ₁ hE₁ hYoung₁ hLame₁ hμ₂ hLamμ₂ hE₂ hYoung₂ hLame₂
    hp.measurable hpInt hM (fun y => (abs_of_nonneg (hBounds y).1).trans_le (hBounds y).2)
    hWeighted δ x
  simpa only [hGap] using hContact x

end Coelestis.Elasticity
