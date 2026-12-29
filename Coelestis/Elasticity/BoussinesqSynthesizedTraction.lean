import Coelestis.Elasticity.BoussinesqDirectNormalTrace
import Coelestis.Elasticity.BoussinesqPacketDerivatives
import Coelestis.Elasticity.HertzGaussianPressureLimit

/-!
# EA-22 · Traction of synthesized half-space elastic displacements

The horizontal component along a real plane vector v is synthesized from the longitudinal
mode by projection on the wavevector and the sine quadrature. The normal component is
the existing inward-mode superposition. Exponential spectral moments justify
differentiating the displacement integrals in Cartesian line directions. The induced
Cauchy shear stress at the surface vanishes in every horizontal direction, and the
normal stress is minus the imposed pressure. The outward traction therefore has
positive inward normal component equal to the pressure.

The moments hold for positive finite Gaussian smoothing of an integrable load,
including the square-root Hertz load. The origin of frequency space is discarded
only as a null set. The regularized displacement obeys the Cartesian Navier–Lamé equations. These formulas
do not assert convergence of its derivatives as smoothing is removed.
A separate interior result identifies the actual differentiated Cauchy stress
with the traction multipliers under positively damped spectral moments.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- Exponential frequency moments, including absolute integrability of the inverse radius. -/
def boussinesqPressureMoments (P : ℂ → ℂ) : Prop :=
  Measurable P ∧ ∀ R : ℝ,
    Integrable (fun ξ : ℂ => exp (R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * ‖P ξ‖))

/-- Spectral moments with positive-depth damping and an integrable low-frequency pole. -/
def boussinesqPressureDampedMoments (P : ℂ → ℂ) : Prop :=
  Measurable P ∧ ∀ R : ℝ, 0 < R →
    Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * ‖P ξ‖))

/-- Cartesian horizontal projection of the longitudinal displacement superposition. -/
noncomputable def boussinesqTangentialSuperposition (lam μ : ℝ) (p : ℂ → ℝ) (v x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
    (-Complex.I * Complex.ofReal (⟪v, ξ⟫_ℝ / ‖ξ‖)) *
    𝓕 (fun y => Complex.ofReal (p y)) ξ *
    Complex.ofReal (boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z)

private noncomputable def packetA (a : ℝ) (P : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  P ξ * Complex.ofReal (a / (2 * π * ‖ξ‖))

private noncomputable def packetB (b : ℝ) (P : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  P ξ * Complex.ofReal b

private noncomputable def projectedPressure (v : ℂ) (P : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (-Complex.I * Complex.ofReal (⟪v, ξ⟫_ℝ / ‖ξ‖)) * P ξ

private lemma projected_moments {P : ℂ → ℂ} (hP : boussinesqPressureMoments P) (v : ℂ) :
    boussinesqPressureMoments (projectedPressure v P) := by
  rcases hP with ⟨hMeas, hMom⟩
  have hProjMeas : Measurable (projectedPressure v P) := by unfold projectedPressure; fun_prop
  refine ⟨hProjMeas, fun R => ((hMom R).const_mul ‖v‖).mono' (by fun_prop) ?_⟩
  apply ae_of_all _
  intro ξ
  have hProj : |⟪v, ξ⟫_ℝ / ‖ξ‖| ≤ ‖v‖ := by
    by_cases hx : ξ = 0
    · simp [hx]
    · rw [abs_div, abs_of_nonneg (norm_nonneg ξ), div_le_iff₀ (norm_pos_iff.mpr hx)]
      exact abs_real_inner_le_norm v ξ
  have hN : ‖projectedPressure v P ξ‖ ≤ ‖v‖ * ‖P ξ‖ := by
    unfold projectedPressure
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hProj (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ exp (R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * (‖v‖ * ‖P ξ‖)) := by gcongr
    _ = _ := by ring

private lemma elastic_packet_moments {P : ℂ → ℂ} (hP : boussinesqPressureMoments P) (a b : ℝ) :
    boussinesqPacketMoments (packetA a P) (packetB b P) := by
  rcases hP with ⟨hMeas, hMom⟩
  have hA : Measurable (packetA a P) := by unfold packetA; fun_prop
  have hB : Measurable (packetB b P) := by unfold packetB; fun_prop
  let M := |a| / (2 * π) + |b|
  refine ⟨hA, hB, fun R => ((hMom R).const_mul M).mono' (by fun_prop) ?_⟩
  apply ae_of_all _
  intro ξ
  have hNN : 0 ≤ |a| / (2 * π) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  unfold packetA packetB M
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ 2 * π * ‖ξ‖ by positivity)]
  rw [← div_div, div_eq_mul_inv (|a| / (2 * π))]
  nlinarith only
    [mul_nonneg (mul_nonneg (exp_pos (R * ‖ξ‖)).le hNN) (norm_nonneg (P ξ)),
    mul_nonneg (mul_nonneg (mul_nonneg (exp_pos (R * ‖ξ‖)).le (abs_nonneg b))
      (norm_nonneg (P ξ))) (inv_nonneg.mpr (norm_nonneg ξ))]

private lemma packet_boundary_derivative {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x v : ℂ) (s : ℝ) :
    let dA := fun ξ => boussinesqPacketRate v s ξ * A ξ + B ξ * (s : ℂ)
    let G := fun ξ => Complex.exp (boussinesqPacketRate x 0 ξ) * dA ξ
    Integrable G ∧
      deriv (fun t : ℝ => boussinesqPacket A B (x + t • v) (t * s)) 0 = ∫ ξ, G ξ := by
  have hD := boussinesq_packet_hasDerivAt h x v 0 s
  exact ⟨by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
    boussinesq_packet_integrable hD.1 x 0,
    by simpa only [boussinesqPacket, zero_add, Complex.ofReal_zero, mul_zero, add_zero] using hD.2.deriv⟩

private lemma mode_inward_packet (lam μ : ℝ) (p : ℂ → ℝ) (x : ℂ) (z : ℝ) (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) :
    let P := 𝓕 (fun y => Complex.ofReal (p y))
    boussinesqInwardSuperposition lam μ p x z =
      boussinesqPacket (packetA ((lam + 2 * μ) / (2 * μ * (lam + μ))) P)
        (packetB (2 * μ)⁻¹ P) x z := by
  unfold boussinesqInwardSuperposition boussinesqInwardSpectrum boussinesqPacket
  apply integral_congr_ae
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  filter_upwards [hAway] with ξ hξ
  have hr := norm_pos_iff.mpr hξ
  unfold boussinesqPacketRate boussinesqInwardMode packetA packetB
  rw [Real.fourierChar_apply, sub_eq_add_neg, Complex.exp_add,
    mul_comm Complex.I (↑(2 * π * ⟪x, ξ⟫_ℝ) : ℂ)]
  push_cast
  simp only [Complex.ofReal_exp, neg_mul]
  field_simp [hμ.ne', hLamμ.ne', pi_ne_zero, hr.ne'] <;> ring

private lemma mode_tangential_packet (lam μ : ℝ) (p : ℂ → ℝ) (v x : ℂ) (z : ℝ) (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) :
    let P := projectedPressure v (𝓕 (fun y => Complex.ofReal (p y)))
    boussinesqTangentialSuperposition lam μ p v x z =
      boussinesqPacket (packetA (-(2 * (lam + μ))⁻¹) P) (packetB (2 * μ)⁻¹ P) x z := by
  unfold boussinesqTangentialSuperposition boussinesqPacket
  apply integral_congr_ae
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  filter_upwards [hAway] with ξ hξ
  have hr := norm_pos_iff.mpr hξ
  unfold boussinesqPacketRate boussinesqLongitudinalMode packetA packetB projectedPressure
  rw [Real.fourierChar_apply, sub_eq_add_neg, Complex.exp_add,
    mul_comm Complex.I (↑(2 * π * ⟪x, ξ⟫_ℝ) : ℂ)]
  push_cast
  simp only [Complex.ofReal_exp, neg_mul]
  field_simp [hμ.ne', hLamμ.ne', pi_ne_zero, hr.ne'] <;> ring

/-- Surface Cauchy shear and normal stress obtained by differentiating the synthesized fields. -/
theorem boussinesq_synthesized_surface_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, (μ : ℂ) * (deriv (U v x) 0 + deriv (fun t : ℝ => W (x + t • v) 0) 0) = 0) ∧
    (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) 0) 0 +
      deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) 0) 0) +
      ((lam + 2 * μ : ℝ) : ℂ) * deriv (W x) 0 = -Complex.ofReal (p x) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let P := 𝓕 pc
  let aT := -(2 * (lam + μ))⁻¹
  let aN := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let b := (2 * μ)⁻¹
  let A := packetA aN P
  let B := packetB b P
  let AV := fun v => packetA aT (projectedPressure v P)
  let BV := fun v => packetB b (projectedPressure v P)
  let Z := fun ξ => Complex.exp (boussinesqPacketRate x 0 ξ)
  let d := fun (Q R : ℂ → ℂ) v s ξ => boussinesqPacketRate v s ξ * Q ξ + R ξ * (s : ℂ)
  let Dw := fun v s ξ => Z ξ * d A B v s ξ
  let Du := fun v w s ξ => Z ξ * d (AV v) (BV v) w s ξ
  have hWmom : boussinesqPacketMoments A B := elastic_packet_moments hP aN b
  have hUmom (v : ℂ) : boussinesqPacketMoments (AV v) (BV v) :=
    elastic_packet_moments (projected_moments hP v) aT b
  have hW (v : ℂ) (s : ℝ) :
      Integrable (Dw v s) ∧
        deriv (fun t : ℝ => boussinesqInwardSuperposition lam μ p (x + t • v) (t * s)) 0 =
          ∫ ξ, Dw v s ξ := by
    simp_rw [mode_inward_packet lam μ p _ _ hμ hLamμ]
    exact packet_boundary_derivative hWmom x v s
  have hU (v w : ℂ) (s : ℝ) :
      Integrable (Du v w s) ∧
        deriv (fun t : ℝ => boussinesqTangentialSuperposition lam μ p v (x + t • w) (t * s)) 0 =
          ∫ ξ, Du v w s ξ := by
    simp_rw [mode_tangential_packet lam μ p v _ _ hμ hLamμ]
    exact packet_boundary_derivative (hUmom v) x w s
  have hWz :
      deriv (boussinesqInwardSuperposition lam μ p x) 0 = ∫ ξ, Dw 0 1 ξ := by
    simpa only [smul_zero, add_zero, mul_one] using (hW 0 1).2
  have hWx (v : ℂ) :
      deriv (fun t : ℝ => boussinesqInwardSuperposition lam μ p (x + t • v) 0) 0 =
        ∫ ξ, Dw v 0 ξ := by simpa only [mul_zero] using (hW v 0).2
  have hUz (v : ℂ) :
      deriv (boussinesqTangentialSuperposition lam μ p v x) 0 = ∫ ξ, Du v 0 1 ξ := by
    simpa only [smul_zero, add_zero, mul_one] using (hU v 0 1).2
  have hUx (v : ℂ) :
      deriv (fun t : ℝ => boussinesqTangentialSuperposition lam μ p v (x + t • v) 0) 0 =
        ∫ ξ, Du v v 0 ξ := by simpa only [mul_zero] using (hU v v 0).2
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hLamC : (lam : ℂ) + (μ : ℂ) ≠ 0 := by
    exact_mod_cast hLamμ.ne'
  have hPiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hShear (v ξ : ℂ) (hξ : ξ ≠ 0) : Du v 0 1 ξ + Dw v 0 ξ = 0 := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Du Dw d A B AV BV packetA packetB projectedPressure boussinesqPacketRate aT aN b
    simp only [inner_zero_left, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
      zero_mul, zero_sub, add_zero, sub_zero]
    push_cast
    field_simp [hμC, hLamC, hPiC, hrC] <;> ring
  have hVertical (ξ : ℂ) (hξ : ξ ≠ 0) : Dw 0 1 ξ = Z ξ * P ξ * (aT : ℂ) := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Dw d A B packetA packetB boussinesqPacketRate aT aN b
    simp only [inner_zero_left, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
      zero_mul, zero_sub]
    push_cast
    field_simp [hμC, hLamC, hPiC, hrC] <;> ring
  have hHorizontal (v ξ : ℂ) (hξ : ξ ≠ 0) :
      Du v v 0 ξ = Z ξ * P ξ * (aT : ℂ) * Complex.ofReal ((⟪v, ξ⟫_ℝ / ‖ξ‖) ^ 2) := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Du d AV BV packetA packetB projectedPressure boussinesqPacketRate aT
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
    push_cast
    field_simp [hLamC, hPiC, hrC] <;>
      ring_nf <;> simp only [Complex.I_sq, mul_neg, neg_mul] <;> ring
  have hNormal (ξ : ℂ) (hξ : ξ ≠ 0) :
      (lam : ℂ) * (Du 1 1 0 ξ + Du Complex.I Complex.I 0 ξ) +
        ((lam + 2 * μ : ℝ) : ℂ) * Dw 0 1 ξ = -(Z ξ * P ξ) := by
    have h1 : ⟪(1 : ℂ), ξ⟫_ℝ = ξ.re := by
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply]
    have hI : ⟪Complex.I, ξ⟫_ℝ = ξ.im := by
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply, Complex.mul_re]
    have hr := norm_pos_iff.mpr hξ
    have hRadius : (ξ.re / ‖ξ‖) ^ 2 + (ξ.im / ‖ξ‖) ^ 2 = 1 := by
      repeat rw [div_pow]
      rw [← add_div]
      have hNorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hNorm, div_self (pow_ne_zero 2 hr.ne')]
    rw [hHorizontal _ _ hξ, hHorizontal _ _ hξ, hVertical _ hξ, h1, hI]
    rw [← mul_add, ← Complex.ofReal_add, hRadius, Complex.ofReal_one, mul_one]
    unfold aT
    push_cast
    field_simp [hLamC] <;> ring
  have hpcInt : Integrable pc := hpInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hPInt : Integrable P := (hP.2 0).mono' hP.1.aestronglyMeasurable (ae_of_all _ fun ξ => by
    rw [zero_mul, exp_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg ξ))))
  have hInversion : (∫ ξ : ℂ, Z ξ * P ξ) = pc x := by
    have h := (Complex.continuous_ofReal.comp hp).fourierInv_fourier_eq hpcInt hPInt
    have hx := congrFun h x
    rw [Real.fourierInv_eq] at hx
    change (∫ ξ : ℂ, Real.fourierChar ⟪ξ, x⟫_ℝ • P ξ) = pc x at hx
    rw [← hx]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      dsimp only
      unfold Z boussinesqPacketRate
      rw [show ⟪ξ, x⟫_ℝ = ⟪x, ξ⟫_ℝ from real_inner_comm _ _,
        Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      simp only [mul_zero, Complex.ofReal_zero, sub_zero]
      ring
  refine ⟨fun v => ?_, ?_⟩
  · change (μ : ℂ) *
      (deriv (boussinesqTangentialSuperposition lam μ p v x) 0 +
        deriv (fun t : ℝ => boussinesqInwardSuperposition lam μ p (x + t • v) 0) 0) = 0
    rw [hUz, hWx, ← integral_add (hU v 0 1).1 (hW v 0).1]
    have hZero : (∫ ξ : ℂ, Du v 0 1 ξ + Dw v 0 ξ) = 0 := by
      calc
        _ = ∫ _ : ℂ, (0 : ℂ) := integral_congr_ae (hAway.mono fun ξ hξ => hShear v ξ hξ)
        _ = _ := integral_zero ℂ ℂ
    rw [hZero, mul_zero]
  · change (lam : ℂ) *
      (deriv (fun t : ℝ => boussinesqTangentialSuperposition lam μ p 1 (x + t • (1 : ℂ)) 0) 0 +
        deriv (fun t : ℝ => boussinesqTangentialSuperposition lam μ p Complex.I (x + t • Complex.I) 0) 0) +
      ((lam + 2 * μ : ℝ) : ℂ) * deriv (boussinesqInwardSuperposition lam μ p x) 0 = -pc x
    have hXY : Integrable (fun ξ => Du 1 1 0 ξ + Du Complex.I Complex.I 0 ξ) :=
      (hU 1 1 0).1.add (hU Complex.I Complex.I 0).1
    rw [hUx, hUx, hWz, ← integral_add (hU 1 1 0).1 (hU Complex.I Complex.I 0).1,
      ← integral_const_mul, ← integral_const_mul, ← integral_add
        (hXY.const_mul (lam : ℂ))
        ((hW 0 1).1.const_mul ((lam + 2 * μ : ℝ) : ℂ)),
      ← hInversion, ← integral_neg]
    apply integral_congr_ae
    exact hAway.mono fun ξ hξ => hNormal ξ hξ

/-- Every positive finite Gaussian smoothing of a nonnegative bounded integrable pressure
has the spectral moments required for differentiating the elastic displacement. -/
theorem hertz_gaussian_pressure_moments {p : ℂ → ℝ} (hp : Measurable p) (hpInt : Integrable p)
    {M c : ℝ} (hc : 0 < c) (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) :
    boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (hertzGaussianPressure c p y))) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let f := hertzGaussianPressure c p
  let P := 𝓕 (fun y => Complex.ofReal (f y))
  let C := ∫ y : ℂ, ‖pc y‖
  let q := fun ξ : ℂ => exp (-‖ξ‖ ^ 2 / (2 * c))
  have hpcInt : Integrable pc := hpInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hSmooth := hertz_gaussian_pressure_properties hp hpInt hc hBounds
  have hfInt : Integrable (fun y => Complex.ofReal (f y)) := hSmooth.2.1.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hSmooth.1).aestronglyMeasurable
    (ae_of_all _ fun y => by simp only [Complex.norm_real, f, le_refl])
  have hPMeas : Measurable P := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfInt).measurable
  have hCNN : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hCoeff : 0 < (2 * c)⁻¹ := inv_pos.mpr (by positivity)
  have hqComplexInt : Integrable (fun ξ : ℂ => Complex.ofReal (q ξ)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := (((2 * c)⁻¹ : ℝ) : ℂ)) (by simpa only [Complex.ofReal_re] using hCoeff) 0 0
    convert h using 2 with ξ
    simp only [q, zero_mul, add_zero, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    congr 1
    ring
  have hqNorm (ξ : ℂ) : ‖(q ξ : ℂ)‖ = q ξ :=
    Complex.norm_of_nonneg (exp_pos _).le
  have hqInt : Integrable q := by simpa only [hqNorm] using hqComplexInt.norm
  have hqBound (ξ : ℂ) : ‖(q ξ : ℂ)‖ ≤ 1 := by
    rw [hqNorm]
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hw := boussinesq_weighted_inverse_radius_integrable (φ := fun ξ => (q ξ : ℂ))
    (by unfold q; fun_prop) hqComplexInt zero_le_one hqBound
  have hqWeighted : Integrable (fun ξ : ℂ => q ξ * ‖ξ‖⁻¹) := by
    simpa only [hqNorm] using hw
  refine ⟨hPMeas, fun R => ?_⟩
  have hWeight : Measurable (fun ξ : ℂ => exp (R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * ‖P ξ‖)) := by
    fun_prop
  refine ((hqInt.add hqWeighted).const_mul (C * exp (c * R ^ 2 / 2))).mono'
    hWeight.aestronglyMeasurable ?_
  apply ae_of_all _
  intro ξ
  have hQuad : R * ‖ξ‖ - ‖ξ‖ ^ 2 / c ≤ c * R ^ 2 / 2 - ‖ξ‖ ^ 2 / (2 * c) := by
    apply sub_nonneg.mp
    rw [show (c * R ^ 2 / 2 - ‖ξ‖ ^ 2 / (2 * c)) - (R * ‖ξ‖ - ‖ξ‖ ^ 2 / c) =
      (‖ξ‖ - c * R) ^ 2 / (2 * c) by field_simp [hc.ne'] <;> ring]
    positivity
  have hNorm : ‖P ξ‖ ≤ exp (-‖ξ‖ ^ 2 / c) * C := by
    unfold P f
    rw [hSmooth.2.2.2.2.2, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm pc ξ) (exp_pos _).le
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ exp (R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * (exp (-‖ξ‖ ^ 2 / c) * C)) := by gcongr
    _ = (1 + ‖ξ‖⁻¹) * C * exp (R * ‖ξ‖ - ‖ξ‖ ^ 2 / c) := by
      rw [sub_eq_add_neg, exp_add, neg_div]
      ring
    _ ≤ (1 + ‖ξ‖⁻¹) * C * exp (c * R ^ 2 / 2 - ‖ξ‖ ^ 2 / (2 * c)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hQuad) (by positivity)
    _ = _ := by
      simp only [Pi.add_apply, q, sub_eq_add_neg, exp_add, neg_div]
      ring

/-- The synthesized surface traction for a Gaussian-regularized load is the imposed
regularized pressure, with zero shear. No Fourier integrability of the original
pressure is assumed. -/
theorem hertz_gaussian_synthesized_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Measurable p) (hpInt : Integrable p) {M c : ℝ} (hc : 0 < c)
    (hBounds : ∀ y, 0 ≤ p y ∧ p y ≤ M) (x : ℂ) :
    let q := hertzGaussianPressure c p
    let U := boussinesqTangentialSuperposition lam μ q
    let W := boussinesqInwardSuperposition lam μ q
    (∀ v : ℂ, (μ : ℂ) * (deriv (U v x) 0 + deriv (fun t : ℝ => W (x + t • v) 0) 0) = 0) ∧
    (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) 0) 0 +
      deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) 0) 0) +
      ((lam + 2 * μ : ℝ) : ℂ) * deriv (W x) 0 = -Complex.ofReal (q x) := by

  let G := hertzPressureGaussian c
  have hG : Continuous G := by unfold G hertzPressureGaussian; fun_prop
  have hUpper (y : ℂ) : ‖G y‖ ≤ π * c := by
    unfold G hertzPressureGaussian
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))
  have hSwap :
      hertzGaussianPressure c p = fun x : ℂ => ∫ y : ℂ, G (x - y) * p y := by
    funext x
    symm
    simpa only [G, hertzGaussianPressure, sub_sub_self] using
      (integral_sub_left_eq_self (fun y : ℂ => G y * p (x - y)) volume x)
  have hCont : Continuous (hertzGaussianPressure c p) := by
    rw [hSwap]
    apply continuous_of_dominated (bound := fun y => π * c * ‖p y‖)
    · intro x
      exact ((hG.measurable.comp (measurable_const.sub measurable_id)).mul hp).aestronglyMeasurable
    · intro x
      exact ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hUpper (x - y)) (norm_nonneg _)
    · exact hpInt.norm.const_mul _
    · exact ae_of_all _ fun y => (hG.comp (continuous_id.sub continuous_const)).mul continuous_const
  exact boussinesq_synthesized_surface_traction hμ hLamμ hCont
    (hertz_gaussian_pressure_properties hp hpInt hc hBounds).2.1
    (hertz_gaussian_pressure_moments hp hpInt hc hBounds) x

/-- The Cauchy stresses of the differentiated displacement integrals have the same
limits from positive depth as their values at the surface. -/
theorem boussinesq_synthesized_traction_limits {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, Tendsto
      (fun z : ℝ => (μ : ℂ) * (deriv (fun t : ℝ => U v x (z + t)) 0 +
        deriv (fun t : ℝ => W (x + t • v) z) 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    Tendsto (fun z : ℝ =>
      (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) z) 0 +
        deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) z) 0) +
        ((lam + 2 * μ : ℝ) : ℂ) * deriv (fun t : ℝ => W x (z + t)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.ofReal (p x))) := by

  let P := 𝓕 (fun y => Complex.ofReal (p y))
  let aT := -(2 * (lam + μ))⁻¹
  let aN := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let b := (2 * μ)⁻¹
  let U := boussinesqTangentialSuperposition lam μ p
  let W := boussinesqInwardSuperposition lam μ p
  have hWmom : boussinesqPacketMoments (packetA aN P) (packetB b P) :=
    elastic_packet_moments hP aN b
  have hUmom (v : ℂ) :
      boussinesqPacketMoments (packetA aT (projectedPressure v P)) (packetB b (projectedPressure v P)) :=
    elastic_packet_moments (projected_moments hP v) aT b
  have hW (v : ℂ) (s : ℝ) :
      Continuous (fun z : ℝ => deriv (fun t : ℝ => W (x + t • v) (z + t * s)) 0) := by
    unfold W
    simp_rw [mode_inward_packet lam μ p _ _ hμ hLamμ]
    exact boussinesq_packet_derivative_continuous_depth hWmom x v s
  have hU (v w : ℂ) (s : ℝ) :
      Continuous (fun z : ℝ => deriv (fun t : ℝ => U v (x + t • w) (z + t * s)) 0) := by
    unfold U
    simp_rw [mode_tangential_packet lam μ p v _ _ hμ hLamμ]
    exact boussinesq_packet_derivative_continuous_depth (hUmom v) x w s
  have hWave := boussinesq_synthesized_surface_traction hμ hLamμ hp hpInt hP x
  refine ⟨fun v => ?_, ?_⟩
  · have hUz : Continuous (fun z : ℝ => deriv (fun t : ℝ => U v x (z + t)) 0) :=
      by simpa only [smul_zero, add_zero, mul_one] using hU v 0 1
    have hWx : Continuous (fun z : ℝ => deriv (fun t : ℝ => W (x + t • v) z) 0) :=
      by simpa only [mul_zero, add_zero] using hW v 0
    have hCont := (hUz.add hWx).const_mul (μ : ℂ)
    have hLim := hCont.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
    have hZero : (μ : ℂ) * (deriv (fun t : ℝ => U v x (0 + t)) 0 +
        deriv (fun t : ℝ => W (x + t • v) 0) 0) = 0 := by
      simpa only [U, W, zero_add] using hWave.1 v
    simp only [Pi.add_apply] at hLim
    rw [hZero] at hLim
    exact hLim
  · have hUx (v : ℂ) : Continuous (fun z : ℝ => deriv (fun t : ℝ => U v (x + t • v) z) 0) :=
      by simpa only [mul_zero, add_zero] using hU v v 0
    have hWz : Continuous (fun z : ℝ => deriv (fun t : ℝ => W x (z + t)) 0) :=
      by simpa only [smul_zero, add_zero, mul_one] using hW 0 1
    have hCont := ((hUx 1).add (hUx Complex.I)).const_mul (lam : ℂ) |>.add
      (hWz.const_mul ((lam + 2 * μ : ℝ) : ℂ))
    have hLim := hCont.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
    have hAt : (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) 0) 0 +
        deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) 0) 0) +
        ((lam + 2 * μ : ℝ) : ℂ) * deriv (fun t : ℝ => W x (0 + t)) 0 =
        -Complex.ofReal (p x) := by
      simpa only [U, W, zero_add] using hWave.2
    simp only [Pi.add_apply] at hLim
    rw [hAt] at hLim
    exact hLim

private lemma projected_damped_moments {P : ℂ → ℂ} (hP : boussinesqPressureDampedMoments P)
    (v : ℂ) : boussinesqPressureDampedMoments (projectedPressure v P) := by
  rcases hP with ⟨hMeas, hMom⟩
  have hProjMeas : Measurable (projectedPressure v P) := by unfold projectedPressure; fun_prop
  refine ⟨hProjMeas, fun R hR => ((hMom R hR).const_mul ‖v‖).mono' (by fun_prop) ?_⟩
  apply ae_of_all _
  intro ξ
  have hProj : |⟪v, ξ⟫_ℝ / ‖ξ‖| ≤ ‖v‖ := by
    by_cases hx : ξ = 0
    · simp [hx]
    · rw [abs_div, abs_of_nonneg (norm_nonneg ξ), div_le_iff₀ (norm_pos_iff.mpr hx)]
      exact abs_real_inner_le_norm v ξ
  have hN : ‖projectedPressure v P ξ‖ ≤ ‖v‖ * ‖P ξ‖ := by
    unfold projectedPressure
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hProj (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ exp (-R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * (‖v‖ * ‖P ξ‖)) := by gcongr
    _ = _ := by ring

private lemma elastic_packet_damped_moments {P : ℂ → ℂ}
    (hP : boussinesqPressureDampedMoments P) (a b : ℝ) :
    boussinesqPacketDampedMoments (packetA a P) (packetB b P) := by
  rcases hP with ⟨hMeas, hMom⟩
  have hA : Measurable (packetA a P) := by unfold packetA; fun_prop
  have hB : Measurable (packetB b P) := by unfold packetB; fun_prop
  let M := |a| / (2 * π) + |b|
  refine ⟨hA, hB, fun R hR => ((hMom R hR).const_mul M).mono' (by fun_prop) ?_⟩
  apply ae_of_all _
  intro ξ
  have hNN : 0 ≤ |a| / (2 * π) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  unfold packetA packetB M
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ 2 * π * ‖ξ‖ by positivity)]
  rw [← div_div, div_eq_mul_inv (|a| / (2 * π))]
  nlinarith only
    [mul_nonneg (mul_nonneg (exp_pos (-R * ‖ξ‖)).le hNN) (norm_nonneg (P ξ)),
    mul_nonneg (mul_nonneg (mul_nonneg (exp_pos (-R * ‖ξ‖)).le (abs_nonneg b))
      (norm_nonneg (P ξ))) (inv_nonneg.mpr (norm_nonneg ξ))]

private lemma packet_interior_derivative {A B : ℂ → ℂ} (h : boussinesqPacketDampedMoments A B)
    (x v : ℂ) {z : ℝ} (hz : 0 < z) (s : ℝ) :
    let D := boussinesqPacketRate v s
    let G := fun ξ => Complex.exp (boussinesqPacketRate x z ξ) *
      ((D ξ * A ξ + B ξ * (s : ℂ)) + D ξ * B ξ * (z : ℂ))
    Integrable G ∧ boussinesqLineDerivative v s (boussinesqPacket A B) x z = ∫ ξ, G ξ := by
  have hD := boussinesq_packet_hasDerivAt_of_pos h x v hz s
  exact ⟨boussinesq_packet_integrable_of_pos hD.1 x hz, hD.2.deriv⟩

private theorem synthesized_equilibrium_of_moments {lam μ : ℝ} (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (x : ℂ) (z : ℝ)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y))) ∨
      (0 < z ∧ boussinesqPressureDampedMoments (𝓕 (fun y => Complex.ofReal (p y))))) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0 := by

  let P := 𝓕 (fun y => Complex.ofReal (p y))
  let U := boussinesqTangentialSuperposition lam μ p
  let W := boussinesqInwardSuperposition lam μ p
  let a := -(2 * (lam + μ))⁻¹
  let c := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let b := (2 * μ)⁻¹
  let AV := fun v => packetA a (projectedPressure v P)
  let BV := fun v => packetB b (projectedPressure v P)
  let A := packetA c P
  let B := packetB b P
  let D := boussinesqPacketRate
  let I := Complex.I
  let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
    boussinesqLineDerivative I 0 (U I) y t + boussinesqLineDerivative 0 1 W y t
  let Q := packetB (2 * a) P
  have hUv (v : ℂ) : U v = boussinesqPacket (AV v) (BV v) :=
    funext fun y => funext fun t => mode_tangential_packet lam μ p v y t hμ hLamμ
  have hW : W = boussinesqPacket A B :=
    funext fun y => funext fun t => mode_inward_packet lam μ p y t hμ hLamμ
  let Full := boussinesqPressureMoments P
  let Damped := boussinesqPressureDampedMoments P
  let Good (t : ℝ) := Full ∨ (0 < t ∧ Damped)
  have hGood : Good z := hP
  have hUmAll (v : ℂ) (h : Full) : boussinesqPacketMoments (AV v) (BV v) :=
    elastic_packet_moments (projected_moments h v) a b
  have hWmAll (h : Full) : boussinesqPacketMoments A B := elastic_packet_moments h c b
  have hQmAll (h : Full) : boussinesqPacketMoments Q 0 := by
    have hm := elastic_packet_moments h 0 (2 * a)
    refine ⟨hm.2.1, measurable_const, fun R => ?_⟩
    simpa only [packetA, zero_div, Complex.ofReal_zero, mul_zero, norm_zero, zero_add, add_zero,
      Pi.zero_apply] using hm.2.2 R
  have hUmDamped (v : ℂ) (h : Damped) : boussinesqPacketDampedMoments (AV v) (BV v) :=
    elastic_packet_damped_moments (projected_damped_moments h v) a b
  have hWmDamped (h : Damped) : boussinesqPacketDampedMoments A B :=
    elastic_packet_damped_moments h c b
  have hQmDamped (h : Damped) : boussinesqPacketDampedMoments Q 0 := by
    have hm := elastic_packet_damped_moments h 0 (2 * a)
    refine ⟨hm.2.1, measurable_const, fun R hR => ?_⟩
    simpa only [packetA, zero_div, Complex.ofReal_zero, mul_zero, norm_zero, zero_add, add_zero,
      Pi.zero_apply] using hm.2.2 R hR
  have hDiff (C E : ℂ → ℂ) (hAll : Full → boussinesqPacketMoments C E)
      (hDamp : Damped → boussinesqPacketDampedMoments C E)
      (y v : ℂ) (t s : ℝ) (ht : Good t) :
      let C' := fun ξ => D v s ξ * C ξ + E ξ * (s : ℂ)
      let E' := fun ξ => D v s ξ * E ξ
      Integrable (fun ξ => Complex.exp (D y t ξ) * (C' ξ + E' ξ * (t : ℂ))) ∧
        boussinesqLineDerivative v s (boussinesqPacket C E) y t =
          boussinesqPacket C' E' y t := by
    rcases ht with h | ⟨ht, h⟩
    · have hD := boussinesq_packet_hasDerivAt (hAll h) y v t s
      exact ⟨boussinesq_packet_integrable hD.1 y t, hD.2.deriv⟩
    · have hD := boussinesq_packet_hasDerivAt_of_pos (hDamp h) y v ht s
      exact ⟨boussinesq_packet_integrable_of_pos hD.1 y ht, hD.2.deriv⟩
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hLC : (lam : ℂ) + (μ : ℂ) ≠ 0 := by exact_mod_cast hLamμ.ne'
  have hPiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hDiv (y : ℂ) (t : ℝ) (ht : Good t) : div y t = boussinesqPacket Q 0 y t := by
    have hX := hDiff (AV 1) (BV 1) (hUmAll 1) (hUmDamped 1) y 1 t 0 ht
    have hY := hDiff (AV I) (BV I) (hUmAll I) (hUmDamped I) y I t 0 ht
    have hZ := hDiff A B hWmAll hWmDamped y 0 t 1 ht
    unfold div
    rw [hUv 1, hUv I, hW, hX.2, hY.2, hZ.2]
    unfold boussinesqPacket
    have hXY : Integrable (fun ξ =>
        Complex.exp (D y t ξ) * ((D 1 0 ξ * AV 1 ξ + BV 1 ξ * (0 : ℝ)) +
          D 1 0 ξ * BV 1 ξ * (t : ℂ)) +
        Complex.exp (D y t ξ) * ((D I 0 ξ * AV I ξ + BV I ξ * (0 : ℝ)) +
          D I 0 ξ * BV I ξ * (t : ℂ))) := hX.1.add hY.1
    rw [← integral_add hX.1 hY.1, ← integral_add hXY hZ.1]
    apply integral_congr_ae
    filter_upwards [hAway] with ξ hξ
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    have h1 : ⟪(1 : ℂ), ξ⟫_ℝ = ξ.re := by
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply]
    have hI : ⟪I, ξ⟫_ℝ = ξ.im := by
      unfold I
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply, Complex.mul_re]
    have hNorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hr := norm_pos_iff.mpr hξ
    have hDir : (⟪(1 : ℂ), ξ⟫_ℝ / ‖ξ‖) ^ 2 + (⟪I, ξ⟫_ℝ / ‖ξ‖) ^ 2 = 1 := by
      rw [h1, hI, div_pow, div_pow, ← add_div, hNorm, div_self (pow_ne_zero 2 hr.ne')]
    have hDirC := congrArg Complex.ofReal hDir
    simp only [Complex.ofReal_add, Complex.ofReal_one] at hDirC
    have hHA (v : ℂ) : D v 0 ξ * AV v ξ =
        (a : ℂ) * P ξ * Complex.ofReal ((⟪v, ξ⟫_ℝ / ‖ξ‖) ^ 2) := by
      unfold D AV boussinesqPacketRate packetA projectedPressure a
      simp only [mul_zero, Complex.ofReal_zero, sub_zero]
      push_cast
      field_simp [hLC, hPiC, hrC] <;> ring_nf <;>
        simp only [Complex.I_sq, neg_mul, mul_neg] <;> ring
    have hHB (v : ℂ) : D v 0 ξ * BV v ξ =
        Complex.ofReal (2 * π * ‖ξ‖ * b) * P ξ *
          Complex.ofReal ((⟪v, ξ⟫_ℝ / ‖ξ‖) ^ 2) := by
      unfold D BV boussinesqPacketRate packetB projectedPressure b
      simp only [mul_zero, Complex.ofReal_zero, sub_zero]
      push_cast
      field_simp [hμC, hrC] <;> ring_nf <;>
        simp only [Complex.I_sq, neg_mul, mul_neg] <;> ring
    have hZA : D 0 1 ξ * A ξ + B ξ = (a : ℂ) * P ξ := by
      unfold D A B boussinesqPacketRate packetA packetB a c b
      simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, zero_sub, mul_one]
      push_cast
      field_simp [hμC, hLC, hPiC, hrC] <;> ring
    have hZB : D 0 1 ξ * B ξ = -Complex.ofReal (2 * π * ‖ξ‖ * b) * P ξ := by
      unfold D B boussinesqPacketRate packetB
      simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, zero_sub, mul_one]
      push_cast
      ring
    have hTotalA : (D 1 0 ξ * AV 1 ξ + D I 0 ξ * AV I ξ) +
        (D 0 1 ξ * A ξ + B ξ) = Q ξ := by
      rw [hHA, hHA, hZA]
      unfold Q packetB
      have hDirC' := hDirC
      push_cast at hDirC' ⊢
      linear_combination ((a : ℂ) * P ξ) * hDirC'
    have hTotalB : (D 1 0 ξ * BV 1 ξ + D I 0 ξ * BV I ξ) + D 0 1 ξ * B ξ = 0 := by
      rw [hHB, hHB, hZB]
      linear_combination (Complex.ofReal (2 * π * ‖ξ‖ * b) * P ξ) * hDirC
    change
      Complex.exp (D y t ξ) *
          ((D 1 0 ξ * AV 1 ξ + BV 1 ξ * (0 : ℝ)) + (D 1 0 ξ * BV 1 ξ) * (t : ℂ)) +
        Complex.exp (D y t ξ) *
          ((D I 0 ξ * AV I ξ + BV I ξ * (0 : ℝ)) + (D I 0 ξ * BV I ξ) * (t : ℂ)) +
        Complex.exp (D y t ξ) *
          ((D 0 1 ξ * A ξ + B ξ * (1 : ℝ)) + (D 0 1 ξ * B ξ) * (t : ℂ)) =
        Complex.exp (D y t ξ) * (Q ξ + (0 : ℂ → ℂ) ξ * (t : ℂ))
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Pi.zero_apply, mul_zero, mul_one,
      zero_mul, add_zero]
    linear_combination Complex.exp (D y t ξ) * hTotalA +
      (Complex.exp (D y t ξ) * (t : ℂ)) * hTotalB
  have hGrad (v : ℂ) (s : ℝ) : boussinesqLineDerivative v s div x z =
      boussinesqPacket (fun ξ => D v s ξ * Q ξ) 0 x z := by
    have hNear : ∀ᶠ t : ℝ in 𝓝 0, Good (z + t * s) := by
      rcases hGood with h | ⟨hz, h⟩
      · exact Eventually.of_forall (fun _ => Or.inl h)
      · have hPos : ∀ᶠ t : ℝ in 𝓝 0, 0 < z + t * s :=
          (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hz)
        exact hPos.mono (fun _ ht => Or.inr ⟨ht, h⟩)
    have hEq : (fun t : ℝ => div (x + t • v) (z + t * s)) =ᶠ[𝓝 0]
        (fun t : ℝ => boussinesqPacket Q 0 (x + t • v) (z + t * s)) :=
      hNear.mono (fun _ ht => hDiv _ _ ht)
    change deriv (fun t : ℝ => div (x + t • v) (z + t * s)) 0 = _
    rw [hEq.deriv_eq]
    have hZeroCoeff : (fun ξ => D v s ξ * (0 : ℂ)) = 0 := by
      funext ξ
      simp
    simpa only [boussinesqLineDerivative, Pi.zero_apply, zero_mul, add_zero, hZeroCoeff] using
      (hDiff Q 0 hQmAll hQmDamped x v z s hGood).2
  have hLap (C E : ℂ → ℂ) (hAll : Full → boussinesqPacketMoments C E)
      (hDamp : Damped → boussinesqPacketDampedMoments C E) :
      boussinesqLaplacian (boussinesqPacket C E) x z =
        boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * E ξ) 0 x z := by
    rcases hGood with h | ⟨hz, h⟩
    · exact boussinesq_packet_laplacian (hAll h) x z
    · exact boussinesq_packet_laplacian_of_pos (hDamp h) x hz
  have hHLap (v : ℂ) : boussinesqLaplacian (U v) x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * BV v ξ) 0 x z := by
    rw [hUv v]
    exact hLap (AV v) (BV v) (hUmAll v) (hUmDamped v)
  have hVLap : boussinesqLaplacian W x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * B ξ) 0 x z := by
    rw [hW]
    exact hLap A B hWmAll hWmDamped
  refine ⟨fun v => ?_, ?_⟩
  · change (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0
    have hCancel : (μ : ℂ) * boussinesqLaplacian (U v) x z =
        (-((lam + μ : ℝ) : ℂ)) * boussinesqLineDerivative v 0 div x z := by
      rw [hHLap, hGrad]
      unfold boussinesqPacket
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hAway] with ξ hξ
      have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
      unfold BV Q D packetB projectedPressure boussinesqPacketRate a b
      simp only [mul_zero, sub_zero, Complex.ofReal_zero, Pi.zero_apply, zero_mul, add_zero]
      push_cast
      field_simp [hμC, hLC, hrC] <;> ring
    rw [hCancel, neg_mul, neg_add_cancel]
  · change (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0
    have hCancel : (μ : ℂ) * boussinesqLaplacian W x z =
        (-((lam + μ : ℝ) : ℂ)) * boussinesqLineDerivative 0 1 div x z := by
      rw [hVLap, hGrad]
      unfold boussinesqPacket
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      unfold B Q D packetB boussinesqPacketRate a b
      simp only [inner_zero_left, mul_zero, mul_one, zero_sub, Complex.ofReal_zero, Pi.zero_apply,
        zero_mul, add_zero]
      push_cast
      field_simp [hμC, hLC] <;> ring
    rw [hCancel, neg_mul, neg_add_cancel]

/-- The synthesized displacement obeys the actual static Cartesian Navier–Lamé
equation. Both horizontal projections and the inward component are checked by
differentiating the displacement integrals. -/
theorem boussinesq_synthesized_equilibrium {lam μ : ℝ} (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) (z : ℝ)
    (_hz : 0 ≤ z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0 := by
  exact synthesized_equilibrium_of_moments hμ hLamμ x z (Or.inl hP)

/-- Actual Cartesian Navier–Lamé equilibrium at positive depth. The Fourier
spectrum is required to have damped moments only. -/
theorem boussinesq_synthesized_equilibrium_of_pos {lam μ : ℝ} (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hP : boussinesqPressureDampedMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) {z : ℝ} (hz : 0 < z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0 := by
  exact synthesized_equilibrium_of_moments hμ hLamμ x z (Or.inr ⟨hz, hP⟩)

/-- The actual synthesized stresses at positive depth equal the normal and shear
Fourier multipliers. Damping supplies all derivative moments used here. The normal
quantity on the right is outward traction, while the left is Cauchy stress. -/
theorem boussinesq_synthesized_interior_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (p : ℂ → ℝ)
    (hP : boussinesqPressureDampedMoments (𝓕 (fun y => Complex.ofReal (p y))))
    (x : ℂ) {z : ℝ} (hz : 0 < z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, (μ : ℂ) * (boussinesqLineDerivative 0 1 (U v) x z +
      boussinesqLineDerivative v 0 W x z) = boussinesqShearTractionMultiplier p v x z) ∧
    (lam : ℂ) * (boussinesqLineDerivative 1 0 (U 1) x z +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) x z) +
      ((lam + 2 * μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 W x z =
      -boussinesqNormalTractionMultiplier p x z := by
  let P := 𝓕 (fun y : ℂ => Complex.ofReal (p y))
  let aT := -(2 * (lam + μ))⁻¹
  let aN := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let b := (2 * μ)⁻¹
  let A := packetA aN P
  let B := packetB b P
  let AV := fun v => packetA aT (projectedPressure v P)
  let BV := fun v => packetB b (projectedPressure v P)
  let k (ξ : ℂ) := 2 * π * ‖ξ‖
  let Z := fun ξ => Complex.exp (boussinesqPacketRate x z ξ)
  let d := fun (Q R : ℂ → ℂ) v s ξ => boussinesqPacketRate v s ξ * Q ξ + R ξ * (s : ℂ) +
    boussinesqPacketRate v s ξ * R ξ * (z : ℂ)
  let Dw := fun v s ξ => Z ξ * d A B v s ξ
  let Du := fun v w s ξ => Z ξ * d (AV v) (BV v) w s ξ
  have hWmom : boussinesqPacketDampedMoments A B := elastic_packet_damped_moments hP aN b
  have hUmom (v : ℂ) : boussinesqPacketDampedMoments (AV v) (BV v) :=
    elastic_packet_damped_moments (projected_damped_moments hP v) aT b
  have hW (v : ℂ) (s : ℝ) : Integrable (Dw v s) ∧
      boussinesqLineDerivative v s (boussinesqInwardSuperposition lam μ p) x z =
        ∫ ξ, Dw v s ξ := by
    have hEq : boussinesqInwardSuperposition lam μ p = boussinesqPacket A B :=
      funext fun y => funext fun a => mode_inward_packet lam μ p y a hμ hLamμ
    rw [hEq]
    exact packet_interior_derivative hWmom x v hz s
  have hU (v w : ℂ) (s : ℝ) : Integrable (Du v w s) ∧
      boussinesqLineDerivative w s (boussinesqTangentialSuperposition lam μ p v) x z =
        ∫ ξ, Du v w s ξ := by
    have hEq : boussinesqTangentialSuperposition lam μ p v = boussinesqPacket (AV v) (BV v) :=
      funext fun y => funext fun a => mode_tangential_packet lam μ p v y a hμ hLamμ
    rw [hEq]
    exact packet_interior_derivative (hUmom v) x w hz s
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hLamC : (lam : ℂ) + (μ : ℂ) ≠ 0 := by exact_mod_cast hLamμ.ne'
  have hPiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hPhase (ξ : ℂ) : Z ξ = (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
      Complex.ofReal (exp (-(k ξ * z))) := by
    unfold Z k boussinesqPacketRate
    rw [Real.fourierChar_apply, sub_eq_add_neg, Complex.exp_add,
      mul_comm Complex.I (↑(2 * π * ⟪x, ξ⟫_ℝ) : ℂ)]
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  have hShear (v ξ : ℂ) (hξ : ξ ≠ 0) :
      (μ : ℂ) * (Du v 0 1 ξ + Dw v 0 ξ) =
        Z ξ * P ξ * (Complex.I * Complex.ofReal (2 * π * z * ⟪v, ξ⟫_ℝ)) := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Du Dw d A B AV BV packetA packetB projectedPressure boussinesqPacketRate aT aN b
    simp only [inner_zero_left, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
      zero_mul, zero_sub, add_zero, sub_zero]
    push_cast
    field_simp [hμC, hLamC, hPiC, hrC] <;> ring
  have hVertical (ξ : ℂ) (hξ : ξ ≠ 0) :
      Dw 0 1 ξ = Z ξ * P ξ * Complex.ofReal (aT - k ξ * b * z) := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Dw d A B k packetA packetB boussinesqPacketRate aT aN b
    simp only [inner_zero_left, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
      zero_mul, zero_sub]
    push_cast
    field_simp [hμC, hLamC, hPiC, hrC] <;> ring
  have hHorizontal (v ξ : ℂ) (hξ : ξ ≠ 0) :
      Du v v 0 ξ = Z ξ * P ξ * Complex.ofReal (aT + k ξ * b * z) *
        Complex.ofReal ((⟪v, ξ⟫_ℝ / ‖ξ‖) ^ 2) := by
    have hrC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
    unfold Du d AV BV k packetA packetB projectedPressure boussinesqPacketRate aT b
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
    push_cast
    field_simp [hμC, hLamC, hPiC, hrC] <;>
      ring_nf <;> simp only [Complex.I_sq, mul_neg, neg_mul] <;> ring
  have hNormal (ξ : ℂ) (hξ : ξ ≠ 0) :
      (lam : ℂ) * (Du 1 1 0 ξ + Du Complex.I Complex.I 0 ξ) +
        ((lam + 2 * μ : ℝ) : ℂ) * Dw 0 1 ξ =
        -(Z ξ * P ξ * Complex.ofReal (1 + k ξ * z)) := by
    have h1 : ⟪(1 : ℂ), ξ⟫_ℝ = ξ.re := by
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply]
    have hI : ⟪Complex.I, ξ⟫_ℝ = ξ.im := by
      rw [real_inner_eq_re_inner ℂ]
      simp [RCLike.inner_apply, Complex.mul_re]
    have hr := norm_pos_iff.mpr hξ
    have hRadius : (ξ.re / ‖ξ‖) ^ 2 + (ξ.im / ‖ξ‖) ^ 2 = 1 := by
      repeat rw [div_pow]
      rw [← add_div]
      have hNorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hNorm, div_self (pow_ne_zero 2 hr.ne')]
    rw [hHorizontal _ _ hξ, hHorizontal _ _ hξ, hVertical _ hξ, h1, hI,
      ← mul_add, ← Complex.ofReal_add, hRadius, Complex.ofReal_one, mul_one]
    unfold aT b
    push_cast
    field_simp [hμC, hLamC] <;> ring
  dsimp only
  constructor
  · intro v
    rw [(hU v 0 1).2, (hW v 0).2, ← integral_add (hU v 0 1).1 (hW v 0).1, ← integral_const_mul]
    unfold boussinesqShearTractionMultiplier
    apply integral_congr_ae
    filter_upwards [hAway] with ξ hξ
    rw [hShear v ξ hξ, hPhase]
    have hk : k ξ * z = 2 * π * z * ‖ξ‖ := by unfold k; ring
    rw [hk]
    simp only [P, Complex.ofReal_mul]
    ring
  · have hXY : Integrable (fun ξ => Du 1 1 0 ξ + Du Complex.I Complex.I 0 ξ) :=
      (hU 1 1 0).1.add (hU Complex.I Complex.I 0).1
    rw [(hU 1 1 0).2, (hU Complex.I Complex.I 0).2, (hW 0 1).2,
      ← integral_add (hU 1 1 0).1 (hU Complex.I Complex.I 0).1,
      ← integral_const_mul, ← integral_const_mul, ← integral_add
        (hXY.const_mul (lam : ℂ))
        ((hW 0 1).1.const_mul ((lam + 2 * μ : ℝ) : ℂ))]
    unfold boussinesqNormalTractionMultiplier
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hAway] with ξ hξ
    rw [hNormal ξ hξ, hPhase, Complex.ofReal_mul]
    unfold k P
    ring

end Coelestis.Elasticity
