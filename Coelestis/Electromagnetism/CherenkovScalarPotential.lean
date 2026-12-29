import Coelestis.Electromagnetism.CherenkovPotentialField
import Coelestis.Electromagnetism.CherenkovConservedTrack

/-!
# EL-44 · Scalar potential with endpoint charges, Lorenz gauge and the full far field

Theory: Frank–Tamm spectrum of Cherenkov radiation (EL-44), continuing the vector-potential
form of the EL-66 Green-field model (`CherenkovPotentialField`).

Setting: a point charge q rests at −vT e₃ for t < −T, moves along e₃ at speed v during
[−T, T] and rests at vT e₃ for t > T (`cherenkovClampTime`). The medium is homogeneous with
permeability μ and permittivity ε_m (`epsM`); ω is the angular frequency and κ the wave
number. Time dependence is e^{−iωt}, so a time profile f has frequency component
∫ f(t) e^{iωt} dt and ∂ₜ becomes −iω. The resting charges have no convergent Fourier
transform. Following the owner's choice (2026-12-26), the source is switched adiabatically:
it is multiplied by e^{−ε|t|} (`cherenkovSwitchWeight`) and ε → 0⁺ is taken afterwards.

What this module proves:
* `cherenkov_switched_clamped_integral`: for ε > 0 the switched transform of any continuous
  function of the clamped trajectory splits into the moving segment plus the two resting
  endpoints with weights e^{(iω−ε)T}/(ε−iω) and e^{−(iω+ε)T}/(ε+iω).
* `cherenkov_switched_charge_tendsto`, `cherenkov_switched_scalar_potential_tendsto`: as
  ε → 0⁺ the switched charge pairing and the switched scalar potential
  φ_ε = (q/ε_m) ∫ e^{iωt−ε|t|} G(x − X(t)) dt converge (ω ≠ 0, x off the axis) to the
  charge pairing ρ̂ and potential φ with endpoint terms (i/ω)(e^{iωT} G(x − vT e₃) −
  e^{−iωT} G(x + vT e₃)).
* `cherenkov_charge_continuity`: ρ̂ and the current of EL-66.14 satisfy the frequency-domain
  continuity equation −iω ρ̂ + ∇·Ĵ = 0 weakly, so the limit has the right endpoint charges.
* `cherenkovScalarPotential_hasDerivAt_line`: off the axis, φ is differentiable along every
  line, with the derivative under the integral sign.
* `cherenkov_lorenz_gauge`, `cherenkov_lorenz_gauge_div`: off the axis, ∇·A = iωμε_m φ.
* `cherenkov_full_field_far_tendsto`: for E = iωA − ∇φ (`cherenkovElectricField`, with ∇φ
  taken as genuine derivatives), R e^{−iκR} E(x_R(u)) tends to the drafts' radiation-zone
  amplitude `cherenkovRadiationE`, given the dispersion relation κ² = ω²με_m and |u| < 1.
* `cherenkov_full_field_sub_green_tendsto_zero`: R e^{−iκR} E minus the EL-66 field
  `cherenkovGreenTransverseE` tends to 0, so the EL-66 field is the full far-zone E.
* `cherenkov_full_field_longitudinal_tendsto_zero`: R (n·E)(x_R(u)) → 0.

Proof sketch: split ∫_ℝ at ±T; the outer pieces are complex exponential integrals. The
ε-dependence is continuous at ε = 0 when ω ≠ 0. The line derivative of
G(y) = e^{iκ|y|}/(4π|y|) is G(y)(iκ − 1/|y|) ⟨y, w⟩/|y|; off the axis it is bounded uniformly
on the track, so differentiation passes under the integral. For the Lorenz gauge,
∂₃ G(x − vs e₃) = −(1/v) ∂ₛ G(x − vs e₃), and integrating by parts against e^{iωs} gives the
endpoint terms of φ. In the far zone R e^{−iκR} G and its line derivatives converge uniformly on
the track (dominated convergence); the identity ia ∫_{−T}^{T} e^{ias} ds = e^{iaT} − e^{−iaT}
with a = ω − κvu, together with κ² = ω²με_m, cancels the longitudinal part.

Not covered: the weak Helmholtz equation for φ itself; H from Faraday's law instead of the
plane-wave relation; points on the axis; the exact near-zone Poynting flux; the joint (R, T)
limit; dispersion n(ω).

Catalogue id: EL-44. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Set Matrix
open scoped Topology Matrix

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Adiabatically switched source -/

/-- Clamped time: the charge rests at the start point before −T and at the end point after T. -/
noncomputable def cherenkovClampTime (T t : ℝ) : ℝ := max (-T) (min T t)

/-- Adiabatic switching weight e^{iωt − ε|t|}. -/
noncomputable def cherenkovSwitchWeight (ω ε t : ℝ) : ℂ :=
  Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I - ((ε * |t| : ℝ) : ℂ))

/-- Switched weight of the charge resting at the end point, e^{(iω−ε)T}/(ε − iω). -/
noncomputable def cherenkovEndCoeffPlus (ω ε T : ℝ) : ℂ :=
  Complex.exp (((ω : ℂ) * Complex.I - ε) * T) / ((ε : ℂ) - ω * Complex.I)

/-- Switched weight of the charge resting at the start point, e^{−(iω+ε)T}/(ε + iω). -/
noncomputable def cherenkovEndCoeffMinus (ω ε T : ℝ) : ℂ :=
  Complex.exp (-(((ω : ℂ) * Complex.I + ε) * T)) / ((ε : ℂ) + ω * Complex.I)

/-- Switched frequency-domain charge density q ∫ e^{iωt−ε|t|} δ(x − X(t)) dt paired with ψ. -/
noncomputable def cherenkovSwitchedChargePairing (q v T ω ε : ℝ) (ψ : E3 → ℂ) : ℂ :=
  (q : ℂ) * ∫ t : ℝ, cherenkovSwitchWeight ω ε t *
    ψ (cherenkovAxialPosition v (cherenkovClampTime T t))

/-- Frequency-domain charge density with endpoint charges, paired with ψ (limit ε → 0⁺). -/
noncomputable def cherenkovChargePairing (q v T ω : ℝ) (ψ : E3 → ℂ) : ℂ :=
  (q : ℂ) * ((∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
      ψ (cherenkovAxialPosition v s)) +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        ψ (cherenkovAxialPosition v T) -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) * ψ (cherenkovAxialPosition v (-T))))

/-- Switched scalar potential (q/ε_m) ∫ e^{iωt−ε|t|} G(x − X(t)) dt = G ⋆ ρ̂_ε / ε_m. -/
noncomputable def cherenkovSwitchedScalarPotential (q epsM ω κ v T ε : ℝ) (x : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * ∫ t : ℝ, cherenkovSwitchWeight ω ε t *
    helmholtzGreen3 κ (x - cherenkovAxialPosition v (cherenkovClampTime T t))

/-- Scalar potential of the moving charge with its resting endpoint charges (limit ε → 0⁺). -/
noncomputable def cherenkovScalarPotential (q epsM ω κ v T : ℝ) (x : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * (cherenkovTrackGreenPotential T ω κ v x +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (x - cherenkovAxialPosition v T) -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (x - cherenkovAxialPosition v (-T))))

/-! ### Line derivatives -/

/-- Derivative of the outgoing Green function along w: G(y)(iκ − 1/|y|) ⟨y, w⟩/|y|. -/
noncomputable def helmholtzGreenDir3 (κ : ℝ) (y w : E3) : ℂ :=
  helmholtzGreen3 κ y * (Complex.I * κ - 1 / ((‖y‖ : ℝ) : ℂ)) * ((inner ℝ y w / ‖y‖ : ℝ) : ℂ)

/-- Track Green potential differentiated along w under the integral sign. -/
noncomputable def cherenkovTrackGreenDir (T ω κ v : ℝ) (x w : E3) : ℂ :=
  ∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
    helmholtzGreenDir3 κ (x - cherenkovAxialPosition v s) w

/-- Scalar potential differentiated along w under the integral sign. -/
noncomputable def cherenkovScalarPotentialDir (q epsM ω κ v T : ℝ) (x w : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * (cherenkovTrackGreenDir T ω κ v x w +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        helmholtzGreenDir3 κ (x - cherenkovAxialPosition v T) w -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
        helmholtzGreenDir3 κ (x - cherenkovAxialPosition v (-T)) w))

/-- Electric field E = iωA − ∇φ, with ∇φ the genuine coordinate derivatives of φ. -/
noncomputable def cherenkovElectricField (q μ epsM ω κ v T : ℝ) (x : E3) (i : Fin 3) : ℂ :=
  (ω : ℂ) * Complex.I * cherenkovTrackVectorPotential q μ ω κ v T x i -
    deriv (fun h : ℝ => cherenkovScalarPotential q epsM ω κ v T
      (x + h • EuclideanSpace.single i (1 : ℝ))) 0

/-- Unit vector n = (sin θ, 0, cos θ), u = cos θ, as a point of ℝ³. -/
noncomputable def cherenkovFarUnit (u : ℝ) : E3 :=
  cherenkovPolarSine u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-! ### Elementary facts -/

private theorem cherenkov_norm_phase (a : ℝ) :
    ‖Complex.exp (((a : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem cherenkov_phase_hasDerivAt (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I))
      ((ω : ℂ) * Complex.I * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) t := by
  have hArg : HasDerivAt (fun s : ℝ => ((ω * s : ℝ) : ℂ) * Complex.I)
      ((ω : ℂ) * Complex.I) t := by
    simpa using (((hasDerivAt_id' t).const_mul ω).ofReal_comp.mul_const Complex.I)
  simpa [mul_comm] using hArg.cexp

private theorem cherenkov_phase_continuous (ω : ℝ) :
    Continuous (fun s : ℝ => Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I)) := by
  fun_prop

private theorem helmholtzGreen3_measurable (κ : ℝ) : Measurable (helmholtzGreen3 κ) := by
  unfold helmholtzGreen3
  fun_prop

/-- The directional Helmholtz kernel is measurable, including its totalized values at the pole. -/
theorem helmholtzGreenDir3_measurable (κ : ℝ) (w : E3) :
    Measurable (fun y => helmholtzGreenDir3 κ y w) := by
  have hi : Measurable (fun y : E3 => inner ℝ y w) :=
    (continuous_id.inner continuous_const).measurable
  have hn : Measurable (fun y : E3 => ((‖y‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_norm
  exact ((helmholtzGreen3_measurable κ).mul (measurable_const.sub (measurable_const.div hn))).mul
    (Complex.measurable_ofReal.comp (hi.div measurable_norm))

private theorem helmholtzGreen3_continuousAt (κ : ℝ) {y : E3} (hy : y ≠ 0) :
    ContinuousAt (helmholtzGreen3 κ) y := by
  unfold helmholtzGreen3
  refine ContinuousAt.div (f := fun y : E3 => Complex.exp (Complex.I * κ * ((‖y‖ : ℝ) : ℂ)))
    (g := fun y : E3 => 4 * (Real.pi : ℂ) * ((‖y‖ : ℝ) : ℂ))
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_norm))).continuousAt
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).continuousAt ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))

private theorem cherenkovAxialPosition_continuous (v : ℝ) :
    Continuous (cherenkovAxialPosition v) := by
  unfold cherenkovAxialPosition
  fun_prop

private theorem norm_helmholtzGreen3 (κ : ℝ) (y : E3) :
    ‖helmholtzGreen3 κ y‖ = 1 / (4 * Real.pi * ‖y‖) := by
  unfold helmholtzGreen3
  rw [norm_div, Complex.norm_exp]
  have hre : (Complex.I * (κ : ℂ) * ((‖y‖ : ℝ) : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
  congr 1
  rw [show (4 * (Real.pi : ℂ) * ((‖y‖ : ℝ) : ℂ)) = ((4 * Real.pi * ‖y‖ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem norm_helmholtzGreenDir3_le (κ : ℝ) (y w : E3) {m : ℝ} (hm : 0 < m)
    (hy : m ≤ ‖y‖) :
    ‖helmholtzGreenDir3 κ y w‖ ≤ 1 / (4 * Real.pi * m) * (|κ| + 1 / m) * ‖w‖ := by
  have hy0 : 0 < ‖y‖ := hm.trans_le hy
  unfold helmholtzGreenDir3
  rw [norm_mul, norm_mul, norm_helmholtzGreen3]
  have h1 : 1 / (4 * Real.pi * ‖y‖) ≤ 1 / (4 * Real.pi * m) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : ‖Complex.I * (κ : ℂ) - 1 / ((‖y‖ : ℝ) : ℂ)‖ ≤ |κ| + 1 / m := by
    calc _ ≤ ‖Complex.I * (κ : ℂ)‖ + ‖1 / ((‖y‖ : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |κ| + 1 / ‖y‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
            norm_one, Complex.norm_real, norm_norm]
      _ ≤ |κ| + 1 / m := by gcongr
  have h3 : ‖((inner ℝ y w / ‖y‖ : ℝ) : ℂ)‖ ≤ ‖w‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, div_le_iff₀ hy0]
    calc |inner ℝ y w| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm y w
      _ = ‖w‖ * ‖y‖ := mul_comm _ _
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
    (by positivity)

/-- Line derivative of the outgoing Green function away from its pole. -/
theorem helmholtzGreen3_hasDerivAt_line (κ : ℝ) (y w : E3) (h₀ : ℝ) (hy : y + h₀ • w ≠ 0) :
    HasDerivAt (fun h : ℝ => helmholtzGreen3 κ (y + h • w))
      (helmholtzGreenDir3 κ (y + h₀ • w) w) h₀ := by
  set z := y + h₀ • w with hz_def
  have hline : HasDerivAt (fun h : ℝ => y + h • w) w h₀ := by
    simpa using ((hasDerivAt_id h₀).smul_const w).const_add y
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hr : HasDerivAt (fun h : ℝ => ‖y + h • w‖) (inner ℝ z w / ‖z‖) h₀ := by
    have h2 := (hline.norm_sq).sqrt (pow_ne_zero 2 hz)
    simp only [Real.sqrt_sq_eq_abs, abs_norm] at h2
    convert h2 using 1
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hc : HasDerivAt (fun h : ℝ => ((‖y + h • w‖ : ℝ) : ℂ))
      ((inner ℝ z w / ‖z‖ : ℝ) : ℂ) h₀ := hr.ofReal_comp
  have hexp := (hc.const_mul (Complex.I * (κ : ℂ))).cexp
  have hden := hc.const_mul (4 * (Real.pi : ℂ))
  have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hpi : (4 * (Real.pi : ℂ)) * ((‖z‖ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz'
  have hdiv := hexp.div hden hpi
  simp only [← hz_def] at hdiv
  convert hdiv using 1
  · funext h
    rfl
  have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold helmholtzGreenDir3 helmholtzGreen3
  push_cast
  field_simp

/-! ### Off-axis bounds -/

private theorem cherenkov_offAxis_exists {x : E3} (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    ∃ j : Fin 3, j ≠ 2 ∧ 0 < |x j| := by
  rcases hOff with h | h
  · exact ⟨0, by decide, abs_pos.mpr h⟩
  · exact ⟨1, by decide, abs_pos.mpr h⟩

private theorem cherenkov_offAxis_norm_ge (x w : E3) (v s h : ℝ) (j : Fin 3) (hj : j ≠ 2)
    (hh : |h| * ‖w‖ ≤ |x j| / 2) :
    |x j| / 2 ≤ ‖x - cherenkovAxialPosition v s + h • w‖ := by
  have hcomp : (x - cherenkovAxialPosition v s + h • w) j = x j + h * w j := by
    simp [cherenkovAxialPosition, hj]
  have hwj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  have h3 : |x j| - |h| * |w j| ≤ |x j + h * w j| := by
    have := abs_sub_abs_le_abs_sub (x j) (-(h * w j))
    rwa [abs_neg, abs_mul, sub_neg_eq_add] at this
  have h2 : |h| * |w j| ≤ |h| * ‖w‖ := mul_le_mul_of_nonneg_left hwj (abs_nonneg h)
  have h4 : |(x - cherenkovAxialPosition v s + h • w) j| ≤
      ‖x - cherenkovAxialPosition v s + h • w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - cherenkovAxialPosition v s + h • w) j
  rw [hcomp] at h4
  linarith

private theorem cherenkov_offAxis_ne (x : E3) (v s : ℝ) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    x - cherenkovAxialPosition v s ≠ 0 := by
  obtain ⟨j, hj, hxj⟩ := cherenkov_offAxis_exists hOff
  have := cherenkov_offAxis_norm_ge x 0 v s 0 j hj (by simp; positivity)
  simp only [zero_smul, add_zero] at this
  intro h0
  rw [h0, norm_zero] at this
  linarith

private theorem cherenkov_offAxis_green_continuous (κ v : ℝ) (x : E3)
    (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    Continuous (fun s : ℝ => helmholtzGreen3 κ (x - cherenkovAxialPosition v s)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  exact ContinuousAt.comp (f := fun s : ℝ => x - cherenkovAxialPosition v s)
    (helmholtzGreen3_continuousAt κ (cherenkov_offAxis_ne x v s hOff))
    (continuous_const.sub (cherenkovAxialPosition_continuous v)).continuousAt

/-! ### Differentiation under the integral sign -/

/-- Off the axis the track Green potential is differentiable along w, with the derivative
taken under the integral sign. -/
theorem cherenkovTrackGreenPotential_hasDerivAt_line (T ω κ v : ℝ) (x w : E3)
    (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovTrackGreenPotential T ω κ v (x + h • w))
      (cherenkovTrackGreenDir T ω κ v x w) 0 := by
  obtain ⟨j, hj, hxj⟩ := cherenkov_offAxis_exists hOff
  set m := |x j| / 2 with hm_def
  have hm : 0 < m := by positivity
  set δ := m / (‖w‖ + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  let γ := cherenkovAxialPosition v
  let e (s : ℝ) := Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I)
  let F : ℝ → ℝ → ℂ := fun h s => e s * helmholtzGreen3 κ (x - γ s + h • w)
  let F' : ℝ → ℝ → ℂ := fun h s => e s * helmholtzGreenDir3 κ (x - γ s + h • w) w
  have hfar : ∀ h ∈ Metric.ball (0 : ℝ) δ, ∀ s, m ≤ ‖x - γ s + h • w‖ := by
    intro h hh s
    apply cherenkov_offAxis_norm_ge x w v s h j hj
    have hlt : |h| < δ := by simpa [Real.dist_eq] using hh
    calc |h| * ‖w‖ ≤ δ * ‖w‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
      _ ≤ m := by
          rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg w]
  have he (s : ℝ) : ‖e s‖ = 1 := cherenkov_norm_phase (ω * s)
  have hγ : Continuous γ := cherenkovAxialPosition_continuous v
  have hem : Continuous e := cherenkov_phase_continuous ω
  have hFm (h : ℝ) : Measurable (F h) :=
    hem.measurable.mul ((helmholtzGreen3_measurable κ).comp
      ((measurable_const.sub hγ.measurable).add measurable_const))
  have hF'm (h : ℝ) : Measurable (F' h) :=
    hem.measurable.mul ((helmholtzGreenDir3_measurable κ w).comp
      ((measurable_const.sub hγ.measurable).add measurable_const))
  set C := 1 / (4 * Real.pi * m) * (|κ| + 1 / m) * ‖w‖ with hC
  have hbound : ∀ h ∈ Metric.ball (0 : ℝ) δ, ∀ s, ‖F' h s‖ ≤ C := by
    intro h hh s
    simp only [F', norm_mul, he, one_mul]
    exact norm_helmholtzGreenDir3_le κ _ w hm (hfar h hh s)
  have hF0 : IntervalIntegrable (F 0) volume (-T) T := by
    refine (intervalIntegrable_const (c := 1 / (4 * Real.pi * m))).mono_fun'
      (hFm 0).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simp only [F, norm_mul, he, one_mul, norm_helmholtzGreen3]
    have hs := hfar 0 (Metric.mem_ball_self hδ) s
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
  have hdiff : ∀ s, ∀ h ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun h => F h s) (F' h s) h := by
    intro s h hh
    have hne : x - γ s + h • w ≠ 0 := by
      intro h0
      have := hfar h hh s
      rw [h0, norm_zero] at this
      linarith
    exact (helmholtzGreen3_hasDerivAt_line κ (x - γ s) w h hne).const_mul (e s)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -T) (b := T) (F := F) (F' := F') (x₀ := 0) (bound := fun _ => C)
    (Metric.ball_mem_nhds 0 hδ) (Eventually.of_forall fun h => (hFm h).aestronglyMeasurable)
    hF0 (hF'm 0).aestronglyMeasurable (ae_of_all _ fun s _ h hh => hbound h hh s)
    intervalIntegrable_const (ae_of_all _ fun s _ h hh => hdiff s h hh)
  have hfun : (fun h : ℝ => cherenkovTrackGreenPotential T ω κ v (x + h • w)) =
      fun h => ∫ s in -T..T, F h s := by
    funext h
    unfold cherenkovTrackGreenPotential
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [F, e, γ, add_sub_right_comm]
  rw [hfun]
  convert key.2 using 1
  unfold cherenkovTrackGreenDir
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [F', e, γ]

private theorem cherenkov_green_endpoint_hasDerivAt (κ : ℝ) (x w a : E3) (ha : x - a ≠ 0) :
    HasDerivAt (fun h : ℝ => helmholtzGreen3 κ (x + h • w - a)) (helmholtzGreenDir3 κ (x - a) w)
      0 := by
  have h := helmholtzGreen3_hasDerivAt_line κ (x - a) w 0 (by simpa using ha)
  simp only [zero_smul, add_zero] at h
  have hfun : (fun h : ℝ => helmholtzGreen3 κ (x + h • w - a)) =
      fun h => helmholtzGreen3 κ (x - a + h • w) := by
    funext h
    rw [add_sub_right_comm]
  rw [hfun]
  exact h

/-- Off the axis the scalar potential is differentiable along every line. -/
theorem cherenkovScalarPotential_hasDerivAt_line (q epsM ω κ v T : ℝ) (x w : E3)
    (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovScalarPotential q epsM ω κ v T (x + h • w))
      (cherenkovScalarPotentialDir q epsM ω κ v T x w) 0 := by
  have hP := cherenkovTrackGreenPotential_hasDerivAt_line T ω κ v x w hOff
  have hA := cherenkov_green_endpoint_hasDerivAt κ x w (cherenkovAxialPosition v T)
    (cherenkov_offAxis_ne x v T hOff)
  have hB := cherenkov_green_endpoint_hasDerivAt κ x w (cherenkovAxialPosition v (-T))
    (cherenkov_offAxis_ne x v (-T) hOff)
  exact ((hP.add (((hA.const_mul _).sub (hB.const_mul _)).const_mul _)).const_mul _)

/-! ### Lorenz gauge -/

private theorem cherenkov_axial_sub_eq (x : E3) (v s : ℝ) :
    x - cherenkovAxialPosition v s =
      x + s • (-(v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  ext i
  simp only [cherenkovAxialPosition, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  ring

/-- Axial derivative of the track Green potential, after integration by parts. -/
theorem cherenkov_trackGreenDir_axial (T ω κ v : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    (v : ℂ) * cherenkovTrackGreenDir T ω κ v x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      (ω : ℂ) * Complex.I * cherenkovTrackGreenPotential T ω κ v x -
        (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
            helmholtzGreen3 κ (x - cherenkovAxialPosition v T) -
          Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
            helmholtzGreen3 κ (x - cherenkovAxialPosition v (-T))) := by
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let e (s : ℝ) := Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I)
  let g (s : ℝ) := helmholtzGreen3 κ (x - cherenkovAxialPosition v s)
  let g' (s : ℝ) := -((v : ℂ) * helmholtzGreenDir3 κ (x - cherenkovAxialPosition v s) e₂)
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have h := helmholtzGreen3_hasDerivAt_line κ x (-(v • e₂)) s (by
      rw [← cherenkov_axial_sub_eq]; exact cherenkov_offAxis_ne x v s hOff)
    rw [← cherenkov_axial_sub_eq] at h
    have hfun : (fun h : ℝ => helmholtzGreen3 κ (x + h • -(v • e₂))) = g := by
      funext h
      simp only [g, cherenkov_axial_sub_eq]
      rfl
    rw [hfun] at h
    convert h using 1
    simp only [g', helmholtzGreenDir3, inner_neg_right, inner_smul_right]
    push_cast
    ring
  have hg'm : Measurable g' :=
    ((helmholtzGreenDir3_measurable κ e₂).comp
      (measurable_const.sub (cherenkovAxialPosition_continuous v).measurable)).const_mul _ |>.neg
  obtain ⟨j, hj, hxj⟩ := cherenkov_offAxis_exists hOff
  have hg'i : IntervalIntegrable g' volume (-T) T := by
    refine (intervalIntegrable_const
      (c := |v| * (1 / (4 * Real.pi * (|x j| / 2)) * (|κ| + 1 / (|x j| / 2)) * ‖e₂‖))).mono_fun'
      hg'm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simp only [g', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (norm_helmholtzGreenDir3_le κ _ e₂ (by positivity) ?_)
      (abs_nonneg v)
    simpa using cherenkov_offAxis_norm_ge x 0 v s 0 j hj (by simp; positivity)
  have hei : IntervalIntegrable (fun s => (ω : ℂ) * Complex.I * e s) volume (-T) T :=
    ((cherenkov_phase_continuous ω).const_mul _).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -T) (b := T)
    (fun s _ => cherenkov_phase_hasDerivAt ω s) (fun s _ => hg s) hei hg'i
  have hL : (∫ s in -T..T, e s * g' s) =
      -((v : ℂ) * cherenkovTrackGreenDir T ω κ v x e₂) := by
    unfold cherenkovTrackGreenDir
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g', e]
    ring
  have hR : (∫ s in -T..T, (ω : ℂ) * Complex.I * e s * g s) =
      (ω : ℂ) * Complex.I * cherenkovTrackGreenPotential T ω κ v x := by
    unfold cherenkovTrackGreenPotential
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g, e]
    ring
  change (∫ s in -T..T, e s * g' s) = e T * g T - e (-T) * g (-T) -
    ∫ s in -T..T, (ω : ℂ) * Complex.I * e s * g s at hibp
  rw [hL, hR] at hibp
  simp only [e, g] at hibp
  linear_combination -hibp

/-- Lorenz gauge along the axis: ∂₃A₃ = iωμε_m φ off the axis. -/
theorem cherenkov_lorenz_gauge (q μ epsM ω κ v T : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovTrackVectorPotential q μ ω κ v T
        (x + h • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)
      ((ω : ℂ) * Complex.I * μ * epsM * cherenkovScalarPotential q epsM ω κ v T x) 0 := by
  have hP := (cherenkovTrackGreenPotential_hasDerivAt_line T ω κ v x
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) hOff).const_mul ((μ * q * v : ℝ) : ℂ)
  have hfun : (fun h : ℝ => cherenkovTrackVectorPotential q μ ω κ v T
      (x + h • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2) =
      fun h => ((μ * q * v : ℝ) : ℂ) * cherenkovTrackGreenPotential T ω κ v
        (x + h • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    funext h
    simp [cherenkovTrackVectorPotential]
  rw [hfun]
  convert hP using 1
  have hax := cherenkov_trackGreenDir_axial T ω κ v x hOff
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hε' : (epsM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  unfold cherenkovScalarPotential
  push_cast at hax ⊢
  linear_combination (norm := skip) (-(μ : ℂ) * q) * hax
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Lorenz gauge ∇·A = iωμε_m φ off the axis, with ∇·A the sum of coordinate derivatives. -/
theorem cherenkov_lorenz_gauge_div (q μ epsM ω κ v T : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) :
    (∑ i : Fin 3, deriv (fun h : ℝ => cherenkovTrackVectorPotential q μ ω κ v T
        (x + h • EuclideanSpace.single i (1 : ℝ)) i) 0) =
      (ω : ℂ) * Complex.I * μ * epsM * cherenkovScalarPotential q epsM ω κ v T x := by
  rw [Fin.sum_univ_three, (cherenkov_lorenz_gauge q μ epsM ω κ v T x hOff hω hε).deriv]
  simp [cherenkovTrackVectorPotential]

/-! ### Switching limit -/

/-- For ε > 0 the switched transform of a function of the clamped trajectory splits into the
moving segment and the two resting endpoints. -/
theorem cherenkov_switched_clamped_integral (ω ε T : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ t : ℝ, cherenkovSwitchWeight ω ε t * g (cherenkovClampTime T t)) =
      (∫ s in -T..T, cherenkovSwitchWeight ω ε s * g s) +
        cherenkovEndCoeffPlus ω ε T * g T + cherenkovEndCoeffMinus ω ε T * g (-T) := by
  set f : ℝ → ℂ := fun t => cherenkovSwitchWeight ω ε t * g (cherenkovClampTime T t) with hf
  set a : ℂ := (ω : ℂ) * Complex.I - ε
  set b : ℂ := (ω : ℂ) * Complex.I + ε
  have ha : a.re < 0 := by simp [a, hε]
  have hb : 0 < b.re := by simp [b, hε]
  have hOut : EqOn f (fun t => g T * Complex.exp (a * t)) (Ioi T) := by
    intro t ht
    have ht' : T < t := ht
    have hc : cherenkovClampTime T t = T := by
      unfold cherenkovClampTime
      rw [min_eq_left ht'.le, max_eq_right (by linarith)]
    simp only [f, hc, cherenkovSwitchWeight, abs_of_pos (hT.trans_lt ht'), a]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hIn : EqOn f (fun t => g (-T) * Complex.exp (b * t)) (Iic (-T)) := by
    intro t ht
    have ht' : t ≤ -T := ht
    have hc : cherenkovClampTime T t = -T := by
      unfold cherenkovClampTime
      rw [min_eq_right (by linarith), max_eq_left ht']
    simp only [f, hc, cherenkovSwitchWeight, abs_of_nonpos (by linarith : t ≤ 0), b]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hfc : Continuous f := by
    simp only [hf, cherenkovSwitchWeight, cherenkovClampTime]
    fun_prop
  have hIntOut : IntegrableOn f (Ioi T) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi ha T).const_mul (g T)) hOut.symm
      measurableSet_Ioi
  have hIntIn : IntegrableOn f (Iic (-T)) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Iic hb (-T)).const_mul (g (-T)))
      hIn.symm measurableSet_Iic
  have hIntMid : IntegrableOn f (Ioc (-T) T) :=
    (hfc.integrableOn_Icc (a := -T) (b := T)).mono_set Ioc_subset_Icc_self
  have hIntLeft : IntegrableOn f (Iic T) := by
    rw [← Iic_union_Ioc_eq_Iic (by linarith : -T ≤ T)]
    exact hIntIn.union hIntMid
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hIntLeft hIntOut
  have hmid := intervalIntegral.integral_Iic_sub_Iic hIntIn hIntLeft
  have hOutVal : (∫ t in Ioi T, f t) = g T * (-Complex.exp (a * T) / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hOut, integral_const_mul,
      integral_exp_mul_complex_Ioi ha]
  have hInVal : (∫ t in Iic (-T), f t) = g (-T) * (Complex.exp (b * (-T : ℝ)) / b) := by
    rw [setIntegral_congr_fun measurableSet_Iic hIn, integral_const_mul,
      integral_exp_mul_complex_Iic hb]
  have hMidVal : (∫ s in -T..T, f s) = ∫ s in -T..T, cherenkovSwitchWeight ω ε s * g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    have hc : cherenkovClampTime T s = s := by
      unfold cherenkovClampTime
      rw [min_eq_right hs.2, max_eq_right hs.1]
    simp only [f, hc]
  rw [← hsplit, ← hMidVal]
  rw [← sub_add_cancel (∫ t in Iic T, f t) (∫ t in Iic (-T), f t), hmid, hOutVal, hInVal]
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  unfold cherenkovEndCoeffPlus cherenkovEndCoeffMinus
  have hA : -Complex.exp (a * T) / a =
      Complex.exp (((ω : ℂ) * Complex.I - ε) * T) / ((ε : ℂ) - ω * Complex.I) := by
    rw [neg_div, ← div_neg]
    congr 1
    simp only [a]
    ring
  have hB : Complex.exp (b * (-T : ℝ)) / b =
      Complex.exp (-(((ω : ℂ) * Complex.I + ε) * T)) / ((ε : ℂ) + ω * Complex.I) := by
    simp only [b]
    push_cast
    congr 1
    · congr 1
      ring
    · ring
  rw [hA, hB]
  ring

set_option maxHeartbeats 1000000 in
private theorem cherenkov_switched_limit (ω T : ℝ) (hω : ω ≠ 0) (g : ℝ → ℂ)
    (hg : Continuous g) :
    Tendsto (fun ε : ℝ => (∫ s in -T..T, cherenkovSwitchWeight ω ε s * g s) +
        cherenkovEndCoeffPlus ω ε T * g T + cherenkovEndCoeffMinus ω ε T * g (-T))
      (𝓝 0) (𝓝 ((∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * g s) +
        Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) * g T -
          Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) * g (-T)))) := by
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hP : ((0 : ℝ) : ℂ) - ω * Complex.I ≠ 0 := by
    simp [hω', Complex.I_ne_zero]
  have hM : ((0 : ℝ) : ℂ) + ω * Complex.I ≠ 0 := by
    simp [hω', Complex.I_ne_zero]
  have hInt : Continuous (fun ε : ℝ => ∫ s in -T..T, cherenkovSwitchWeight ω ε s * g s) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    show Continuous (fun p : ℝ × ℝ => cherenkovSwitchWeight ω p.1 p.2 * g p.2)
    refine Continuous.mul ?_ (hg.comp continuous_snd)
    unfold cherenkovSwitchWeight
    exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul
        continuous_const).sub
        (Complex.continuous_ofReal.comp (continuous_fst.mul (continuous_abs.comp continuous_snd))))
  have hCP : ContinuousAt (fun ε : ℝ => cherenkovEndCoeffPlus ω ε T) 0 := by
    unfold cherenkovEndCoeffPlus
    exact ContinuousAt.div
      (f := fun ε : ℝ => Complex.exp (((ω : ℂ) * Complex.I - ε) * T))
      (g := fun ε : ℝ => (ε : ℂ) - ω * Complex.I)
      (Complex.continuous_exp.comp ((continuous_const.sub Complex.continuous_ofReal).mul
        continuous_const)).continuousAt
      (Complex.continuous_ofReal.sub continuous_const).continuousAt hP
  have hCM : ContinuousAt (fun ε : ℝ => cherenkovEndCoeffMinus ω ε T) 0 := by
    unfold cherenkovEndCoeffMinus
    exact ContinuousAt.div
      (f := fun ε : ℝ => Complex.exp (-(((ω : ℂ) * Complex.I + ε) * T)))
      (g := fun ε : ℝ => (ε : ℂ) + ω * Complex.I)
      (Complex.continuous_exp.comp ((continuous_const.add Complex.continuous_ofReal).mul
        continuous_const).neg).continuousAt
      (Complex.continuous_ofReal.add continuous_const).continuousAt hM
  have hcont := ((hInt.continuousAt (x := 0)).add (hCP.mul (continuousAt_const (y := g T)))).add
    (hCM.mul (continuousAt_const (y := g (-T))))
  convert hcont.tendsto using 2
  have hW : ∀ s : ℝ, cherenkovSwitchWeight ω 0 s =
      Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) := by
    intro s
    simp [cherenkovSwitchWeight]
  simp only [Pi.add_apply, Pi.mul_apply, hW]
  unfold cherenkovEndCoeffPlus cherenkovEndCoeffMinus
  have e1 : ((ω : ℂ) * Complex.I - ((0 : ℝ) : ℂ)) * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : -(((ω : ℂ) * Complex.I + ((0 : ℝ) : ℂ)) * (T : ℂ)) =
      ((ω * (-T) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2]
  have k1 : Complex.I / ω * (((0 : ℝ) : ℂ) - ω * Complex.I) = 1 := by
    calc _ = -(Complex.I * Complex.I) * ((ω : ℂ) / ω) := by push_cast; ring
      _ = 1 := by rw [Complex.I_mul_I, div_self hω']; ring
  have k2 : -(Complex.I / ω) * (((0 : ℝ) : ℂ) + ω * Complex.I) = 1 := by
    calc _ = -(Complex.I * Complex.I) * ((ω : ℂ) / ω) := by push_cast; ring
      _ = 1 := by rw [Complex.I_mul_I, div_self hω']; ring
  have c1 (z : ℂ) : z / (((0 : ℝ) : ℂ) - ω * Complex.I) = Complex.I / ω * z := by
    rw [div_eq_iff hP]
    linear_combination (-z) * k1
  have c2 (z : ℂ) : z / (((0 : ℝ) : ℂ) + ω * Complex.I) = -(Complex.I / ω) * z := by
    rw [div_eq_iff hM]
    linear_combination (-z) * k2
  rw [c1, c2]
  ring

/-- As ε → 0⁺ the switched charge pairing tends to the charge pairing with endpoint charges. -/
theorem cherenkov_switched_charge_tendsto (q v T ω : ℝ) (hT : 0 ≤ T) (hω : ω ≠ 0)
    (ψ : E3 → ℂ) (hψ : Continuous ψ) :
    Tendsto (fun ε => cherenkovSwitchedChargePairing q v T ω ε ψ) (𝓝[>] 0)
      (𝓝 (cherenkovChargePairing q v T ω ψ)) := by
  have hg : Continuous (fun s => ψ (cherenkovAxialPosition v s)) :=
    hψ.comp (cherenkovAxialPosition_continuous v)
  have h := ((cherenkov_switched_limit ω T hω _ hg).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    |>.const_mul
    (q : ℂ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold cherenkovSwitchedChargePairing
  rw [cherenkov_switched_clamped_integral ω ε T hε hT _ hg]

/-- As ε → 0⁺ the switched scalar potential tends, off the axis, to the scalar potential with
the endpoint charges. -/
theorem cherenkov_switched_scalar_potential_tendsto (q epsM ω κ v T : ℝ) (hT : 0 ≤ T)
    (hω : ω ≠ 0) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    Tendsto (fun ε => cherenkovSwitchedScalarPotential q epsM ω κ v T ε x) (𝓝[>] 0)
      (𝓝 (cherenkovScalarPotential q epsM ω κ v T x)) := by
  have hg := cherenkov_offAxis_green_continuous κ v x hOff
  have h := ((cherenkov_switched_limit ω T hω _ hg).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    |>.const_mul
    ((q / epsM : ℝ) : ℂ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold cherenkovSwitchedScalarPotential
  rw [cherenkov_switched_clamped_integral ω ε T hε hT _ hg]

/-- Frequency-domain continuity equation −iω ρ̂ + ∇·Ĵ = 0, tested against a C¹ function:
iω ρ̂(ψ) + Ĵ(∇ψ) = 0, with Ĵ the current of `cherenkovTrackCurrentPairing`. -/
theorem cherenkov_charge_continuity (q v T ω : ℝ) (hω : ω ≠ 0) (ψ : E3 → ℂ)
    (hψ : ContDiff ℝ 1 ψ) :
    (ω : ℂ) * Complex.I * cherenkovChargePairing q v T ω ψ +
      cherenkovTrackCurrentPairing q v T ω
        (fun y => fderiv ℝ ψ y (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 2 = 0 := by
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let e (s : ℝ) := Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I)
  let g (s : ℝ) := ψ (cherenkovAxialPosition v s)
  let g' (s : ℝ) := (v : ℂ) * fderiv ℝ ψ (cherenkovAxialPosition v s) e₂
  have hγd (s : ℝ) : HasDerivAt (cherenkovAxialPosition v) (v • e₂) s := by
    unfold cherenkovAxialPosition
    simpa [smul_smul, mul_comm] using ((hasDerivAt_id s).const_mul v).smul_const e₂
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have h := ((hψ.differentiable one_ne_zero) (cherenkovAxialPosition v s)).hasFDerivAt
      |>.comp_hasDerivAt s (hγd s)
    have hv : g' s = fderiv ℝ ψ (cherenkovAxialPosition v s) (v • e₂) := by
      simp only [g']
      rw [map_smul, Complex.real_smul]
    rw [hv]
    exact h
  have hg'c : Continuous g' :=
    continuous_const.mul (((hψ.continuous_fderiv one_ne_zero).comp
      (cherenkovAxialPosition_continuous v)).clm_apply continuous_const)
  have hei : IntervalIntegrable (fun s => (ω : ℂ) * Complex.I * e s) volume (-T) T :=
    ((cherenkov_phase_continuous ω).const_mul _).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -T) (b := T)
    (fun s _ => cherenkov_phase_hasDerivAt ω s) (fun s _ => hg s) hei
    (hg'c.intervalIntegrable _ _)
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hJ : cherenkovTrackCurrentPairing q v T ω (fun y => fderiv ℝ ψ y e₂) 2 =
      (q : ℂ) * ∫ s in -T..T, e s * g' s := by
    simp only [cherenkovTrackCurrentPairing, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g', e]
    push_cast
    ring_nf
  have hR : (∫ s in -T..T, (ω : ℂ) * Complex.I * e s * g s) =
      (ω : ℂ) * Complex.I * ∫ s in -T..T, e s * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [hJ, hibp, hR]
  unfold cherenkovChargePairing
  simp only [e, g]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-! ### Far zone -/

theorem cherenkovObserver_eq_smul (R u : ℝ) : cherenkovObserver R u = R • cherenkovFarUnit u := by
  simp only [cherenkovObserver, cherenkovFarUnit, smul_add, smul_smul]

private theorem cherenkov_track_distance_ge (R u z : ℝ) (hu : |u| ≤ 1) (hR : 2 * |z| ≤ R) :
    R / 2 ≤ cherenkovTrackDistance R u z := by
  have hu₂ : 0 ≤ 1 - u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa [sq_abs] using sub_nonneg.mpr h
  have hproj : u * z ≤ |z| := by
    calc u * z ≤ |u * z| := le_abs_self _
      _ = |u| * |z| := abs_mul _ _
      _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      _ = |z| := one_mul _
  have hd : R - u * z ≤ cherenkovTrackDistance R u z := by
    unfold cherenkovTrackDistance
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hu₂ (sq_nonneg z)]
  linarith

private theorem cherenkov_scaled_green_point_eq (κ u z R : ℝ) (hu : |u| ≤ 1) :
    (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      ((R / (4 * Real.pi * cherenkovTrackDistance R u z) : ℝ) : ℂ) *
        Complex.exp (((κ * (cherenkovTrackDistance R u z - R)) : ℝ) * Complex.I) := by
  rw [helmholtzGreen3, cherenkov_observer_dist R u z hu]
  set d := cherenkovTrackDistance R u z
  have hE : Complex.exp (((κ * (d - R)) : ℝ) * Complex.I) =
      Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * κ * d) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hE]
  push_cast
  ring

private theorem cherenkov_scaled_green_point_tendsto (κ u z : ℝ) (hu : |u| ≤ 1) :
    Tendsto (fun R : ℝ => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      atTop (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (((-(κ * (u * z))) : ℝ) * Complex.I))) := by
  simp_rw [cherenkov_scaled_green_point_eq κ u z _ hu]
  obtain ⟨hRatio, hDiff⟩ := cherenkov_track_distance_tendsto u z hu
  have hScale : Tendsto (fun R => R / (4 * Real.pi * cherenkovTrackDistance R u z))
      atTop (𝓝 (1 / (4 * Real.pi))) := by
    have h := (hRatio.const_mul (4 * Real.pi)).inv₀ (by positivity)
    simp only [mul_one, ← one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [mul_div_assoc', one_div_div]
  have hPhase : Tendsto (fun R => κ * (cherenkovTrackDistance R u z - R))
      atTop (𝓝 (-(κ * (u * z)))) := by
    have h := hDiff.const_mul κ
    convert h using 2
    ring
  exact hScale.ofReal.mul
    (Complex.continuous_exp.continuousAt.tendsto.comp (hPhase.ofReal.mul_const Complex.I))

private theorem cherenkov_inv_distance_tendsto (u z : ℝ) (hu : |u| ≤ 1) :
    Tendsto (fun R => R / cherenkovTrackDistance R u z) atTop (𝓝 1) ∧
      Tendsto (fun R => 1 / cherenkovTrackDistance R u z) atTop (𝓝 0) := by
  obtain ⟨hRatio, -⟩ := cherenkov_track_distance_tendsto u z hu
  have h1 : Tendsto (fun R => R / cherenkovTrackDistance R u z) atTop (𝓝 1) := by
    have h := hRatio.inv₀ one_ne_zero
    simp only [inv_one] at h
    refine h.congr fun R => ?_
    rw [inv_div]
  refine ⟨h1, ?_⟩
  have h := h1.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hR.ne']

private theorem cherenkov_scaled_greenDir_point_tendsto (κ u z : ℝ) (w : E3) (hu : |u| ≤ 1) :
    Tendsto (fun R : ℝ => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        helmholtzGreenDir3 κ
          (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w)
      atTop (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (((-(κ * (u * z))) : ℝ) * Complex.I) *
          (Complex.I * κ * ((inner ℝ (cherenkovFarUnit u) w : ℝ) : ℂ)))) := by
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hG := cherenkov_scaled_green_point_tendsto κ u z hu
  obtain ⟨hRd, hInv⟩ := cherenkov_inv_distance_tendsto u z hu
  have hFac : Tendsto (fun R => (Complex.I * κ - ((1 / cherenkovTrackDistance R u z : ℝ) : ℂ)) *
      (((R / cherenkovTrackDistance R u z) * inner ℝ (cherenkovFarUnit u) w -
        z * inner ℝ e₂ w * (1 / cherenkovTrackDistance R u z) : ℝ) : ℂ)) atTop
      (𝓝 ((Complex.I * κ - ((0 : ℝ) : ℂ)) *
        (((1 * inner ℝ (cherenkovFarUnit u) w - z * inner ℝ e₂ w * 0) : ℝ) : ℂ))) :=
    (tendsto_const_nhds.sub hInv.ofReal).mul
      (((hRd.mul_const _).sub (hInv.const_mul _)).ofReal)
  have h := hG.mul hFac
  convert h using 1
  · funext R
    have hn : ‖cherenkovObserver R u - z • e₂‖ = cherenkovTrackDistance R u z :=
      cherenkov_observer_dist R u z hu
    have hin : inner ℝ (cherenkovObserver R u - z • e₂) w =
        R * inner ℝ (cherenkovFarUnit u) w - z * inner ℝ e₂ w := by
      rw [cherenkovObserver_eq_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    simp only [helmholtzGreenDir3, hn, hin]
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The radius-scaled derivative of a single outgoing Green kernel is uniformly bounded
over all polar directions once the sphere is outside twice the source offset. -/
theorem cherenkov_scaled_greenDir_norm_le (κ R u z : ℝ) (w : E3) (hu : |u| ≤ 1)
    (hR2 : 2 ≤ R) (hz : 2 * |z| ≤ R) :
    ‖(R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
      helmholtzGreenDir3 κ
        (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w‖ ≤
      1 / (2 * Real.pi) * (|κ| + 1) * ‖w‖ := by
  have hR0 : 0 < R := by linarith
  have hd := cherenkov_track_distance_ge R u z hu hz
  have hnorm : R / 2 ≤ ‖cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ := by
    rw [cherenkov_observer_dist R u z hu]
    exact hd
  have hb := norm_helmholtzGreenDir3_le κ (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    w (by positivity : 0 < R / 2) hnorm
  have hph : ‖Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hph, mul_one]
  calc R * ‖helmholtzGreenDir3 κ (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w‖
      ≤ R * (1 / (4 * Real.pi * (R / 2)) * (|κ| + 1 / (R / 2)) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hb hR0.le
    _ = 1 / (2 * Real.pi) * (|κ| + 1 / (R / 2)) * ‖w‖ := by
        field_simp
        ring
    _ ≤ 1 / (2 * Real.pi) * (|κ| + 1) * ‖w‖ := by
        have h12 : 1 / (R / 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        show _ ≤ 1 / (2 * Real.pi) * (|κ| + 1) * ‖w‖
        gcongr

/-- Far-zone limit of the phase-removed, scaled directional derivative of the track potential. -/
theorem cherenkov_scaled_trackGreenDir_tendsto (T ω κ v u : ℝ) (w : E3) (hT : 0 ≤ T)
    (hu : |u| ≤ 1) :
    Tendsto (fun R : ℝ => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        cherenkovTrackGreenDir T ω κ v (cherenkovObserver R u) w)
      atTop (𝓝 (Complex.I * κ * ((inner ℝ (cherenkovFarUnit u) w : ℝ) : ℂ) *
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u))) := by
  unfold cherenkovTrackGreenDir cherenkovTrackAmplitude
  simp_rw [← intervalIntegral.integral_const_mul]
  set C := 1 / (2 * Real.pi) * (|κ| + 1) * ‖w‖
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards with R
    apply Measurable.aestronglyMeasurable
    exact measurable_const.mul ((cherenkov_phase_continuous ω).measurable.mul
      ((helmholtzGreenDir3_measurable κ w).comp
        (measurable_const.sub (cherenkovAxialPosition_continuous v).measurable)))
  · filter_upwards [eventually_ge_atTop (max (2 * |v| * T) 2)] with R hR
    refine Eventually.of_forall fun s hs => ?_
    have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
    have hRv : 2 * |v| * T ≤ R := (le_max_left _ _).trans hR
    have hsI : |s| ≤ T := by
      rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at hs
      exact abs_le.mpr ⟨hs.1.le, hs.2⟩
    have hz : 2 * |v * s| ≤ R := by
      rw [abs_mul]
      nlinarith [abs_nonneg v, abs_nonneg s]
    have hb := cherenkov_scaled_greenDir_norm_le κ R u (v * s) w hu hR2 hz
    rw [mul_left_comm, norm_mul, cherenkov_norm_phase (ω * s), one_mul, cherenkovAxialPosition]
    exact hb
  · refine Eventually.of_forall fun s _ => ?_
    have h := (cherenkov_scaled_greenDir_point_tendsto κ u (v * s) w hu).const_mul
      (Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I))
    have hfun : (fun R : ℝ => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
          helmholtzGreenDir3 κ (cherenkovObserver R u - cherenkovAxialPosition v s) w)) =
        fun R : ℝ => Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
          ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
            helmholtzGreenDir3 κ (cherenkovObserver R u -
              (v * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w) := by
      funext R
      rw [cherenkovAxialPosition]
      ring
    rw [hfun]
    convert h using 2
    have hx : Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(κ * (u * (v * s)))) : ℝ) * Complex.I) =
        Complex.exp ((((ω - κ * v * u) * s : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (-(Complex.I * κ * ((inner ℝ (cherenkovFarUnit u) w : ℝ) : ℂ)) *
      ((1 / (4 * Real.pi) : ℝ) : ℂ)) * hx

/-- A positive-radius observer with open-interval polar cosine is off the track axis. -/
theorem cherenkovObserver_offAxis (R u : ℝ) (hR : 0 < R) (hu : |u| < 1) :
    (cherenkovObserver R u) 0 ≠ 0 ∨ (cherenkovObserver R u) 1 ≠ 0 := by
  left
  have hs : 0 < cherenkovPolarSine u := by
    unfold cherenkovPolarSine
    apply Real.sqrt_pos.mpr
    have h := pow_lt_pow_left₀ hu (abs_nonneg u) two_ne_zero
    rw [sq_abs, one_pow] at h
    exact lt_max_of_lt_right (by linarith)
  simp [cherenkovObserver]
  exact ⟨hR.ne', hs.ne'⟩

private theorem cherenkovPolarSine_sq' (u : ℝ) (hu : |u| ≤ 1) :
    cherenkovPolarSine u ^ 2 = 1 - u ^ 2 := by
  have hu₂ : 0 ≤ 1 - u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa [sq_abs] using sub_nonneg.mpr h
  rw [cherenkovPolarSine, Real.sq_sqrt (le_max_left _ _), max_eq_right hu₂]

/-- Far zone: R e^{−iκR} E(x_R(u)) tends to the drafts' radiation-zone amplitude. -/
theorem cherenkov_full_field_far_tendsto (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T) (hu : |u| < 1)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u))
      atTop (𝓝 (cherenkovRadiationE q μ ω κ v T u)) := by
  have hu' : |u| ≤ 1 := hu.le
  apply tendsto_pi_nhds.mpr
  intro i
  set S : ℝ → ℂ := fun R => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) with hS
  set eᵢ := EuclideanSpace.single i (1 : ℝ)
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set ep := Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)
  set em := Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I)
  have hA (x : E3) : cherenkovTrackVectorPotential q μ ω κ v T x i =
      ((μ * q * v : ℝ) : ℂ) * cherenkovTrackGreenPotential T ω κ v x *
        (![0, 0, 1] : Fin 3 → ℂ) i := by
    fin_cases i <;> simp [cherenkovTrackVectorPotential]
  have hP : Tendsto (fun R => S R * cherenkovTrackGreenPotential T ω κ v (cherenkovObserver R u))
      atTop (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ) *
        cherenkovTrackAmplitude T (ω - κ * v * u))) := by
    refine (cherenkov_scaled_track_green_tendsto T ω κ v u hT hu').congr fun R => ?_
    rw [cherenkov_scaled_track_green_eq_potential T ω κ v u R hu']
  have hPd := cherenkov_scaled_trackGreenDir_tendsto T ω κ v u eᵢ hT hu'
  have hGp := cherenkov_scaled_greenDir_point_tendsto κ u (v * T) eᵢ hu'
  have hGm := cherenkov_scaled_greenDir_point_tendsto κ u (v * (-T)) eᵢ hu'
  have hlim := ((hP.const_mul ((ω : ℂ) * Complex.I * ((μ * q * v : ℝ) : ℂ) *
      (![0, 0, 1] : Fin 3 → ℂ) i)).sub
    ((hPd.add (((hGp.const_mul ep).sub (hGm.const_mul em)).const_mul (Complex.I / ω))).const_mul
      ((q / epsM : ℝ) : ℂ)))
  have hev : ∀ᶠ R in atTop, (S R • cherenkovElectricField q μ epsM ω κ v T
      (cherenkovObserver R u)) i =
      (ω : ℂ) * Complex.I * ((μ * q * v : ℝ) : ℂ) * (![0, 0, 1] : Fin 3 → ℂ) i *
          (S R * cherenkovTrackGreenPotential T ω κ v (cherenkovObserver R u)) -
        ((q / epsM : ℝ) : ℂ) * (S R * cherenkovTrackGreenDir T ω κ v (cherenkovObserver R u) eᵢ +
          Complex.I / ω * (ep * (S R * helmholtzGreenDir3 κ
              (cherenkovObserver R u - (v * T) • e₂) eᵢ) -
            em * (S R * helmholtzGreenDir3 κ (cherenkovObserver R u - (v * (-T)) • e₂) eᵢ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hOff := cherenkovObserver_offAxis R u hR hu
    rw [Pi.smul_apply, smul_eq_mul, cherenkovElectricField,
      (cherenkovScalarPotential_hasDerivAt_line q epsM ω κ v T (cherenkovObserver R u) eᵢ
        hOff).deriv, hA]
    simp only [cherenkovScalarPotentialDir, cherenkovAxialPosition, ep, em]
    ring
  rw [tendsto_congr' hev]
  convert hlim using 2
  -- algebra of the limit
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hε' : (epsM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hDisp' : (κ : ℂ) ^ 2 = (ω : ℂ) ^ 2 * μ * epsM := by exact_mod_cast hDisp
  have hAmp := cherenkov_fourier_track_endpoint_terms T (ω - κ * v * u)
  have hXp : ep * Complex.exp (((-(κ * (u * (v * T)))) : ℝ) * Complex.I) =
      Complex.exp ((((ω - κ * v * u) * T : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hXm : em * Complex.exp (((-(κ * (u * (v * (-T))))) : ℝ) * Complex.I) =
      Complex.exp ((((ω - κ * v * u) * (-T) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hs2 : ((cherenkovPolarSine u : ℝ) : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by
    exact_mod_cast cherenkovPolarSine_sq' u hu'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hn : ((inner ℝ (cherenkovFarUnit u) eᵢ : ℝ) : ℂ) =
      (![((cherenkovPolarSine u : ℝ) : ℂ), 0, (u : ℂ)] : Fin 3 → ℂ) i := by
    simp only [eᵢ, cherenkovFarUnit]
    fin_cases i <;> simp [EuclideanSpace.inner_single_right]
  have hTg : cherenkovRadiationE q μ ω κ v T u i =
      ((μ * ω / (4 * Real.pi) * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
        cherenkovTrackAmplitude T (ω - κ * v * u) *
        (![-(u : ℂ), 0, ((cherenkovPolarSine u : ℝ) : ℂ)] : Fin 3 → ℂ) i := by
    simp only [cherenkovRadiationE, Pi.smul_apply, smul_eq_mul]
  rw [hTg, hn]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (norm := skip) (-1 : ℂ) * (
      (-((q / epsM : ℝ) : ℂ) * (Complex.I / ω) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        (Complex.I * κ * ((cherenkovPolarSine u : ℝ) : ℂ))) * (hXp - hXm - hAmp) +
      (-((q / epsM : ℝ) : ℂ) * (((1 / (4 * Real.pi) : ℝ) : ℂ) * κ *
        ((cherenkovPolarSine u : ℝ) : ℂ) * ((ω - κ * v * u : ℝ) : ℂ) *
        cherenkovTrackAmplitude T (ω - κ * v * u) / ω) * Complex.I) * hI +
      (-(Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u) *
        u * v * ((cherenkovPolarSine u : ℝ) : ℂ) * q / (epsM * ω))) * hDisp')
    push_cast
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (norm := skip) (-1 : ℂ) * (
      (-((q / epsM : ℝ) : ℂ) * (Complex.I / ω) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        (Complex.I * κ * (u : ℂ))) * (hXp - hXm - hAmp) +
      (-((q / epsM : ℝ) : ℂ) * (((1 / (4 * Real.pi) : ℝ) : ℂ) * κ * (u : ℂ) *
        ((ω - κ * v * u : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u) / ω) *
        Complex.I) * hI +
      (-(Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u) *
        u * v * (u : ℂ) * q / (epsM * ω))) * hDisp' +
      (-(Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u) *
        ω * μ * q * v)) * hs2)
    push_cast
    field_simp
    ring

private theorem cherenkovFarDirection_dot_radiationE (q μ ω κ v T u : ℝ) :
    cherenkovFarDirection u ⬝ᵥ cherenkovRadiationE q μ ω κ v T u = 0 := by
  simp only [cherenkovFarDirection, cherenkovRadiationE, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The EL-66 finite-radius field is the full far-zone field: R e^{−iκR} E(x_R(u)) minus
`cherenkovGreenTransverseE` tends to 0. -/
theorem cherenkov_full_field_sub_green_tendsto_zero (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T)
    (hu : |u| < 1) (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u) -
          cherenkovGreenTransverseE q μ ω κ v T u R)
      atTop (𝓝 0) := by
  have h1 := cherenkov_full_field_far_tendsto q μ epsM ω κ v T u hT hu hω hε hDisp
  have h2 := cherenkov_green_transverse_field_tendsto q μ ω κ v T u hT hu.le
  rw [← sub_self (cherenkovRadiationE q μ ω κ v T u)]
  exact h1.sub h2

/-- Far-zone vanishing of the longitudinal part: R (n·E)(x_R(u)) → 0. -/
theorem cherenkov_full_field_longitudinal_tendsto_zero (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T)
    (hu : |u| < 1) (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => (R : ℂ) * (cherenkovFarDirection u ⬝ᵥ
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u)))
      atTop (𝓝 0) := by
  have h1 := cherenkov_full_field_far_tendsto q μ epsM ω κ v T u hT hu hω hε hDisp
  have hc : Continuous (fun E : Fin 3 → ℂ => cherenkovFarDirection u ⬝ᵥ E) :=
    continuous_const.dotProduct continuous_id
  have h2 := (hc.tendsto _).comp h1
  rw [cherenkovFarDirection_dot_radiationE] at h2
  have h3 : Tendsto (fun R : ℝ => ‖cherenkovFarDirection u ⬝ᵥ
      (((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u))‖) atTop (𝓝 0) := by
    simpa using h2.norm
  refine squeeze_zero_norm (fun R => le_of_eq ?_) h3
  have hph : ‖Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [dotProduct_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul, hph, mul_one]

end Coelestis.Electromagnetism
