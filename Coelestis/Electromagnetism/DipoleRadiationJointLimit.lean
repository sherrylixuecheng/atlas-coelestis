import Coelestis.Electromagnetism.DipoleRadiationFiniteSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint large-radius and small-excursion dipole limit (EL-12)

Take the radius to infinity and the nonzero harmonic excursion to zero in the
product filter. The opposite charges' stationary electric terms cancel before
normalization. Their retarded times remain distinct at each observation event.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology Matrix

namespace Coelestis.Electromagnetism

/-- Radius- and excursion-scaled coherent electric field at the actual detector. -/
noncomputable def dipoleNormalizedDetectorElectric (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω R ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (R / ε) • (lwElectricField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q (s + R / c) +
    lwElectricField (dipoleHarmonicSource d ω (-ε)) (R • n) c ε₀ (-q) (s + R / c))

/-- Radius- and excursion-scaled coherent magnetic field at the actual detector. -/
noncomputable def dipoleNormalizedDetectorMagnetic (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω R ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (R / ε) • (lwMagneticField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q (s + R / c) +
    lwMagneticField (dipoleHarmonicSource d ω (-ε)) (R • n) c ε₀ (-q) (s + R / c))

private abbrev JointVector := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev JointSphere := Metric.sphere (0 : JointVector) 1
private abbrev JointArguments := ℝ × ℝ × JointVector × JointVector × JointVector × JointVector

private theorem joint_harmonic_lipschitz (d : JointVector) (ω ε : ℝ) (hω : 0 ≤ ω) :
    LipschitzWith ⟨|ε| * ‖d‖ * ω, by positivity⟩ (dipoleHarmonicSource d ω ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dipoleHarmonicSource, dipoleDisplacement, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have h := Real.lipschitzWith_cos.dist_le_mul (ω * u) (ω * v)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_nonneg hω] at h
  calc
    _ ≤ (ω * |u - v|) * (|ε| * ‖d‖) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = (|ε| * ‖d‖ * ω) * |u - v|
      ring

private theorem joint_harmonic_smooth (d : JointVector) (ω ε : ℝ) :
    ContDiff ℝ 2 (dipoleHarmonicSource d ω ε) := by
  unfold dipoleHarmonicSource dipoleDisplacement
  fun_prop

private noncomputable def joint_position (d : JointVector) (ω t : ℝ) : JointVector :=
  Real.cos (ω * t) • d

private noncomputable def joint_velocity (d : JointVector) (ω t : ℝ) : JointVector :=
  (-Real.sin (ω * t) * ω) • d

private theorem joint_position_bound (d : JointVector) (ω t : ℝ) :
    ‖joint_position d ω t‖ ≤ ‖d‖ := by
  simp only [joint_position, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

private theorem joint_velocity_bound (d : JointVector) (ω t : ℝ) (hω : 0 ≤ ω) :
    ‖joint_velocity d ω t‖ ≤ ω * ‖d‖ := by
  simp only [joint_velocity, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hω]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hω (Real.abs_sin_le_one _)) (norm_nonneg _)

private theorem joint_acceleration_bound (d : JointVector) (ω t : ℝ) :
    ‖dipoleHarmonicAcceleration d ω t‖ ≤ ω ^ 2 * ‖d‖ := by
  simp only [dipoleHarmonicAcceleration, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg ω)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)) (norm_nonneg _)

private theorem joint_source_position (d : JointVector) (ω e t : ℝ) :
    dipoleHarmonicSource d ω e t = e • joint_position d ω t := by
  simp only [joint_position, dipoleHarmonicSource, dipoleDisplacement, smul_smul, mul_comm]

private theorem joint_source_velocity (d : JointVector) (ω e t : ℝ) :
    deriv (dipoleHarmonicSource d ω e) t = e • joint_velocity d ω t := by
  have h : deriv (dipoleHarmonicSource d ω e) t = (-Real.sin (ω * t) * ω) • (e • d) :=
    ((((hasDerivAt_id t).const_mul ω).cos).smul_const (e • d)).deriv.trans
      (by simp only [mul_one, id_eq])
  rw [h]
  simp only [joint_velocity, smul_smul, mul_comm]

private theorem joint_source_acceleration (d : JointVector) (ω e t : ℝ) :
    deriv (deriv (dipoleHarmonicSource d ω e)) t = e • dipoleHarmonicAcceleration d ω t := by
  unfold dipoleHarmonicSource
  rw [dipoleDisplacement_deriv_deriv, dipoleDisplacement, dipoleHarmonicAcceleration]
  simp only [smul_smul]
  congr 1
  ring

/-- Uniform shift of the actual retarded time from the center clock. -/
theorem dipole_detector_harmonic_clock
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (R ε s : ℝ)
    {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (hR : 0 ≤ R)
    (hSpeed : |ε| * ‖d‖ * ω < c) :
    |lwRetardedTime (dipoleHarmonicSource d ω ε) (R • n) c (s + R / c) - s| ≤
      |ε| * ‖d‖ / c := by

  let z := dipoleHarmonicSource d ω ε
  let τ := lwRetardedTime z (R • n) c (s + R / c)
  let k : ℝ≥0 := ⟨|ε| * ‖d‖ * ω, by positivity⟩
  have hEq := lwArrivalTime_lwRetardedTime z (R • n) hc (k := k) hSpeed
    (joint_harmonic_lipschitz d ω ε hω.le) (s + R / c)
  change τ + ‖R • n - z τ‖ / c = s + R / c at hEq
  have hShift : τ - s = (R - ‖R • n - z τ‖) / c := by
    rw [sub_div]
    linarith
  have hDist := abs_norm_sub_norm_le (R • n) (R • n - z τ)
  rw [show R • n - (R • n - z τ) = z τ by abel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR, hn, mul_one] at hDist
  have hBound : ‖z τ‖ ≤ |ε| * ‖d‖ := by
    change ‖dipoleHarmonicSource d ω ε τ‖ ≤ _
    rw [joint_source_position, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (joint_position_bound d ω τ) (abs_nonneg _)
  rw [hShift, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (hDist.trans hBound) hc.le

private theorem joint_cross_continuous :
    Continuous (fun p : JointVector × JointVector => lwCross p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have h₁ (j : Fin 3) : Continuous (fun p : JointVector × JointVector => p.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_fst
  have h₂ (j : Fin 3) : Continuous (fun p : JointVector × JointVector => p.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

private theorem joint_cross_at {X : Type*} [TopologicalSpace X] {p : X} {u v : X → JointVector}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) : ContinuousAt (fun x => lwCross (u x) (v x)) p := by
  change ContinuousAt ((fun x : JointVector × JointVector => lwCross x.1 x.2) ∘
    (fun x => (u x, v x))) p
  exact joint_cross_continuous.continuousAt.comp (hu.prodMk hv)

private theorem joint_cross_smul_right (u v : JointVector) (a : ℝ) :
    lwCross u (a • v) = a • lwCross u v := by
  change WithLp.toLp 2 (crossProduct u.ofLp (a • v.ofLp)) = _
  rw [map_smul]
  rfl

private theorem joint_cross_smul_left (u v : JointVector) (a : ℝ) :
    lwCross (a • u) v = a • lwCross u v := by
  change WithLp.toLp 2 (crossProduct (a • u.ofLp) v.ofLp) = _
  rw [map_smul]
  rfl

private theorem joint_cross_add_right (u v w : JointVector) :
    lwCross u (v + w) = lwCross u v + lwCross u w := by
  change WithLp.toLp 2 (crossProduct u.ofLp (v.ofLp + w.ofLp)) = _
  rw [map_add]
  rfl

private theorem joint_cross_add_left (u v w : JointVector) :
    lwCross (u + v) w = lwCross u w + lwCross v w := by
  change WithLp.toLp 2 (crossProduct (u.ofLp + v.ofLp) w.ofLp) = _
  rw [map_add]
  rfl

private theorem joint_cross_self (n : JointVector) : lwCross n n = 0 := by
  change WithLp.toLp 2 (n.ofLp ⨯₃ n.ofLp) = 0
  rw [cross_self]
  rfl

private noncomputable def joint_offset (p : JointArguments) : JointVector :=
  p.2.2.1 - (p.1 * p.2.1) • p.2.2.2.1

private noncomputable def joint_ratio (p : JointArguments) : ℝ := ‖joint_offset p‖⁻¹

private noncomputable def joint_direction (p : JointArguments) : JointVector :=
  joint_ratio p • joint_offset p

private noncomputable def joint_ratio_slope (p : JointArguments) : ℝ :=
  let n := p.2.2.1
  let y := p.2.2.2.1
  (2 * ⟪n, y⟫_ℝ - (p.1 * p.2.1) * ‖y‖ ^ 2) / (‖joint_offset p‖ * (1 + ‖joint_offset p‖))

private noncomputable def joint_direction_slope (p : JointArguments) : JointVector :=
  p.1 • (joint_ratio_slope p • p.2.2.1 - joint_ratio p • p.2.2.2.1)

private noncomputable def joint_kappa (c : ℝ) (p : JointArguments) : ℝ :=
  1 - p.2.1 * (⟪joint_direction p, p.2.2.2.2.1⟫_ℝ / c)

private noncomputable def joint_gamma_factor (c : ℝ) (p : JointArguments) : ℝ :=
  1 - p.2.1 ^ 2 * ‖p.2.2.2.2.1‖ ^ 2 / c ^ 2

private noncomputable def joint_weight (c : ℝ) (p : JointArguments) : ℝ :=
  joint_ratio p ^ 2 * joint_gamma_factor c p / joint_kappa c p ^ 3

private noncomputable def joint_weight_slope (c : ℝ) (p : JointArguments) : ℝ :=
  let κ := joint_kappa c p
  ((p.1 * joint_ratio_slope p) * (joint_ratio p + 1) * joint_gamma_factor c p -
    p.2.1 * ‖p.2.2.2.2.1‖ ^ 2 / c ^ 2 +
    (⟪joint_direction p, p.2.2.2.2.1⟫_ℝ / c) * (1 + κ + κ ^ 2)) / κ ^ 3

private noncomputable def joint_electric (C c : ℝ) (p : JointArguments) : JointVector :=
  (C * p.1) •
      (joint_weight_slope c p • p.2.2.1 +
        joint_weight c p • (joint_direction_slope p - c⁻¹ • p.2.2.2.2.1)) +
    (C * joint_ratio p / (c ^ 2 * joint_kappa c p ^ 3)) •
      lwCross (joint_direction p)
        (lwCross (joint_direction p - (c⁻¹ * p.2.1) • p.2.2.2.2.1) p.2.2.2.2.2)

private noncomputable def joint_magnetic (C c : ℝ) (p : JointArguments) : JointVector :=
  c⁻¹ • (lwCross (joint_direction p) (joint_electric C c p) +
    (C * p.1) • lwCross (joint_direction_slope p) p.2.2.1)

private theorem joint_ratio_difference (p : JointArguments)
    (hn : ‖p.2.2.1‖ = 1) (hp : 0 < ‖joint_offset p‖) :
    joint_ratio p = 1 + p.2.1 * (p.1 * joint_ratio_slope p) := by
  let n := p.2.2.1
  let y := p.2.2.2.1
  let θ := p.1 * p.2.1
  let r := ‖joint_offset p‖
  have hSquare : r ^ 2 = 1 - θ * (2 * ⟪n, y⟫_ℝ - θ * ‖y‖ ^ 2) := by
    change ‖n - θ • y‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y n, real_inner_self_eq_norm_sq]
    have hn' : ‖n‖ = 1 := hn
    rw [hn', one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hFactor : (1 - r) * (1 + r) = θ * (2 * ⟪n, y⟫_ℝ - θ * ‖y‖ ^ 2) := by
    linear_combination -hSquare
  have hr : 0 < r := hp
  change r⁻¹ = 1 + p.2.1 * (p.1 * ((2 * ⟪n, y⟫_ℝ - θ * ‖y‖ ^ 2) / (r * (1 + r))))
  have hr₁ : 0 < 1 + r := by positivity
  field_simp [hr.ne', hr₁.ne']
  dsimp only [θ] at hFactor
  nlinarith only [hFactor]

private theorem joint_direction_difference (p : JointArguments)
    (hn : ‖p.2.2.1‖ = 1) (hp : 0 < ‖joint_offset p‖) :
    joint_direction p = p.2.2.1 + p.2.1 • joint_direction_slope p := by
  have h := joint_ratio_difference p hn hp
  unfold joint_direction joint_direction_slope
  rw [joint_offset, smul_sub, smul_smul, smul_sub]
  rw [show joint_ratio p • p.2.2.1 =
    p.2.2.1 + (p.2.1 * (p.1 * joint_ratio_slope p)) • p.2.2.1 by rw [h, add_smul, one_smul]]
  module

private theorem joint_weight_difference (c : ℝ) (p : JointArguments)
    (hn : ‖p.2.2.1‖ = 1) (hp : 0 < ‖joint_offset p‖) (hκ : joint_kappa c p ≠ 0) :
    joint_weight c p = 1 + p.2.1 * joint_weight_slope c p := by
  let e := p.2.1
  let L := joint_ratio p
  let h := p.1 * joint_ratio_slope p
  let G := joint_gamma_factor c p
  let κ := joint_kappa c p
  let J := ‖p.2.2.2.2.1‖ ^ 2 / c ^ 2
  let B := ⟪joint_direction p, p.2.2.2.2.1⟫_ℝ / c
  have hL : L = 1 + e * h := joint_ratio_difference p hn hp
  have hG : G = 1 - e ^ 2 * J := by dsimp [G, joint_gamma_factor, J, e]; ring
  have hK : κ = 1 - e * B := rfl
  change L ^ 2 * G / κ ^ 3 =
    1 + e * ((h * (L + 1) * G - e * ‖p.2.2.2.2.1‖ ^ 2 / c ^ 2 + B * (1 + κ + κ ^ 2)) / κ ^ 3)
  rw [show e * ‖p.2.2.2.2.1‖ ^ 2 / c ^ 2 = e * J by dsimp [J]; ring]
  have hKne : κ ≠ 0 := hκ
  field_simp [hKne]
  rw [hL, hG, hK]
  ring

private theorem joint_kernel_continuous (C c : ℝ) (hc : c ≠ 0) (p : JointArguments)
    (hp : 0 < ‖joint_offset p‖) (hκ : joint_kappa c p ≠ 0) :
    ContinuousAt (joint_electric C c) p ∧ ContinuousAt (joint_magnetic C c) p := by
  have hρ : Continuous (fun x : JointArguments => x.1) := continuous_fst
  have hε : Continuous (fun x : JointArguments => x.2.1) := by fun_prop
  have hn : Continuous (fun x : JointArguments => x.2.2.1) := by fun_prop
  have hy : Continuous (fun x : JointArguments => x.2.2.2.1) := by fun_prop
  have hv : Continuous (fun x : JointArguments => x.2.2.2.2.1) := by fun_prop
  have ha : Continuous (fun x : JointArguments => x.2.2.2.2.2) := by fun_prop
  have ho : Continuous joint_offset := hn.sub ((hρ.mul hε).smul hy)
  have hr : Continuous (fun x => ‖joint_offset x‖) := ho.norm
  have hL : ContinuousAt joint_ratio p := hr.continuousAt.inv₀ hp.ne'
  have hLook : ContinuousAt joint_direction p := hL.smul ho.continuousAt
  have hℓ : ContinuousAt joint_ratio_slope p := by
    have hNum := ((hn.inner (𝕜 := ℝ) hy).const_mul 2).sub ((hρ.mul hε).mul (hy.norm.pow 2))
    have hDen : Continuous (fun x => ‖joint_offset x‖ * (1 + ‖joint_offset x‖)) :=
      hr.mul (continuous_const.add hr)
    exact hNum.continuousAt.div hDen.continuousAt (mul_pos hp (by positivity)).ne'
  have hD : ContinuousAt joint_direction_slope p := hρ.continuousAt.smul
    ((hℓ.smul hn.continuousAt).sub (hL.smul hy.continuousAt))
  have hDot : ContinuousAt (fun x => ⟪joint_direction x, x.2.2.2.2.1⟫_ℝ / c) p :=
    (hLook.inner (𝕜 := ℝ) hv.continuousAt).div_const c
  have hK : ContinuousAt (joint_kappa c) p :=
    continuousAt_const.sub (hε.continuousAt.mul hDot)
  have hG : Continuous (joint_gamma_factor c) :=
    continuous_const.sub (((hε.pow 2).mul (hv.norm.pow 2)).div_const (c ^ 2))
  have hW : ContinuousAt (joint_weight c) p :=
    ((hL.pow 2).mul hG.continuousAt).div (hK.pow 3) (pow_ne_zero _ hκ)
  have hWs : ContinuousAt (joint_weight_slope c) p := by
    have hOne : ContinuousAt (fun _ : JointArguments => (1 : ℝ)) p := continuousAt_const
    have hu := ((hρ.continuousAt.mul hℓ).mul (hL.add hOne)).mul hG.continuousAt
    have hw := (hε.mul (hv.norm.pow 2)).div_const (c ^ 2)
    have hh := hDot.mul ((hOne.add hK).add (hK.pow 2))
    exact ((hu.sub hw.continuousAt).add hh).div (hK.pow 3) (pow_ne_zero _ hκ)
  have hVel := (hρ.continuousAt.const_mul C).smul
    ((hWs.smul hn.continuousAt).add (hW.smul (hD.sub (hv.continuousAt.const_smul c⁻¹))))
  have hDir := hLook.sub ((hε.continuousAt.const_mul c⁻¹).smul hv.continuousAt)
  have hDen := (hK.pow 3).const_mul (c ^ 2)
  have hAcc := ((hL.const_mul C).div hDen (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hκ))).smul
    (joint_cross_at hLook (joint_cross_at hDir ha.continuousAt))
  have hE : ContinuousAt (joint_electric C c) p := hVel.add hAcc
  exact ⟨hE, ((joint_cross_at hLook hE).add
    ((hρ.continuousAt.const_mul C).smul (joint_cross_at hD hn.continuousAt))).const_smul c⁻¹⟩

private theorem joint_domain_geometry (c : ℝ) (hc : 0 < c) (p : JointArguments)
    (hn : ‖p.2.2.1‖ = 1)
    (hy : |p.1 * p.2.1| * ‖p.2.2.2.1‖ ≤ 1 / 2)
    (hv : |p.2.1| * ‖p.2.2.2.2.1‖ / c ≤ 1 / 2) :
    0 < ‖joint_offset p‖ ∧ 0 < joint_kappa c p := by
  have hLower := norm_sub_norm_le p.2.2.1 ((p.1 * p.2.1) • p.2.2.2.1)
  rw [hn, norm_smul, Real.norm_eq_abs] at hLower
  have hp : 0 < ‖joint_offset p‖ := by unfold joint_offset; linarith
  have hNorm : ‖joint_direction p‖ = 1 := by
    rw [joint_direction, joint_ratio, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hInner : |⟪joint_direction p, p.2.2.2.2.1⟫_ℝ| ≤ ‖p.2.2.2.2.1‖ := by
    simpa [hNorm] using abs_real_inner_le_norm (joint_direction p) p.2.2.2.2.1
  have hκ : p.2.1 * (⟪joint_direction p, p.2.2.2.2.1⟫_ℝ / c) ≤ 1 / 2 := by
    calc
      _ ≤ |p.2.1 * (⟪joint_direction p, p.2.2.2.2.1⟫_ℝ / c)| := le_abs_self _
      _ = |p.2.1| * |⟪joint_direction p, p.2.2.2.2.1⟫_ℝ| / c := by
        rw [abs_mul, abs_div, abs_of_pos hc, mul_div_assoc]
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInner (abs_nonneg _)) hc.le).trans hv
  exact ⟨hp, by unfold joint_kappa; linarith⟩

private noncomputable def joint_small_radius (d : JointVector) (c ω : ℝ) : ℝ :=
  min (1 / (2 * (‖d‖ + 1))) (c / (2 * (ω * ‖d‖ + 1)))

private theorem joint_small_radius_bounds (d : JointVector) {c ω : ℝ}
    (hc : 0 < c) (hω : 0 < ω) :
    0 < joint_small_radius d c ω ∧
      joint_small_radius d c ω * ‖d‖ < 1 / 2 ∧
      joint_small_radius d c ω * (ω * ‖d‖) / c < 1 / 2 := by
  let δ := joint_small_radius d c ω
  have hD : 0 ≤ ‖d‖ := norm_nonneg _
  have hωD : 0 ≤ ω * ‖d‖ := by positivity
  refine ⟨lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have h₁ : δ ≤ 1 / (2 * (‖d‖ + 1)) := min_le_left _ _
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (‖d‖ + 1))).mp h₁
    change δ * ‖d‖ < 1 / 2
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    nlinarith only [h, hδ]
  · have h₂ : δ ≤ c / (2 * (ω * ‖d‖ + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (ω * ‖d‖ + 1))).mp h₂
    change δ * (ω * ‖d‖) / c < 1 / 2
    apply (div_lt_iff₀ hc).mpr
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    nlinarith only [h, hδ]

private noncomputable def joint_domain (d : JointVector) (c ω : ℝ) : Set JointArguments :=
  Set.Icc 0 1 ×ˢ (Set.Icc (-joint_small_radius d c ω) (joint_small_radius d c ω) ×ˢ
    (Metric.sphere (0 : JointVector) 1 ×ˢ (closedBall (0 : JointVector) ‖d‖ ×ˢ
      (closedBall (0 : JointVector) (ω * ‖d‖) ×ˢ closedBall (0 : JointVector) (ω ^ 2 * ‖d‖)))))

private theorem joint_domain_compact (d : JointVector) (c ω : ℝ) :
    IsCompact (joint_domain d c ω) :=
  isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))

private theorem joint_domain_positive (d : JointVector) {c ω : ℝ}
    (hc : 0 < c) (hω : 0 < ω) {p : JointArguments} (h : p ∈ joint_domain d c ω) :
    0 < ‖joint_offset p‖ ∧ 0 < joint_kappa c p := by
  rcases h with ⟨hρ, he, hn, hy, hv, ha⟩
  have hSmall := joint_small_radius_bounds d hc hω
  have hδ : 0 ≤ joint_small_radius d c ω := hSmall.1.le
  have hE : |p.2.1| ≤ joint_small_radius d c ω := abs_le.mpr he
  have hρ' : |p.1| ≤ 1 := by simpa [abs_of_nonneg hρ.1] using hρ.2
  have hy' : ‖p.2.2.2.1‖ ≤ ‖d‖ := by simpa [mem_closedBall, dist_zero_right] using hy
  have hv' : ‖p.2.2.2.2.1‖ ≤ ω * ‖d‖ := by simpa [mem_closedBall, dist_zero_right] using hv
  refine joint_domain_geometry c hc p (mem_sphere_zero_iff_norm.mp hn) ?_ ?_
  · rw [abs_mul]
    calc
      _ ≤ (1 * joint_small_radius d c ω) * ‖d‖ := by gcongr
      _ ≤ _ := by simpa only [one_mul] using hSmall.2.1.le
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul hE hv' (norm_nonneg _) hSmall.1.le) hc.le).trans hSmall.2.2.le

private theorem joint_kernel_bounded (d : JointVector) (C : ℝ) {c ω : ℝ}
    (hc : 0 < c) (hω : 0 < ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ joint_domain d c ω,
      ‖joint_electric C c p‖ ≤ B ∧ ‖joint_magnetic C c p‖ ≤ B := by
  let f (p : JointArguments) := max ‖joint_electric C c p‖ ‖joint_magnetic C c p‖
  have hF : ContinuousOn f (joint_domain d c ω) := by
    intro p hp
    have h := joint_domain_positive d hc hω hp
    have hK := joint_kernel_continuous C c hc.ne' p h.1 h.2.ne'
    have hAt : ContinuousAt f p := hK.1.norm.max hK.2.norm
    exact hAt.continuousWithinAt
  obtain ⟨B, hB⟩ := ((joint_domain_compact d c ω).image_of_continuousOn hF).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun p hp => ⟨?_, ?_⟩⟩
  · exact (le_max_left _ _).trans ((hB (mem_image_of_mem f hp)).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((hB (mem_image_of_mem f hp)).trans (le_max_right _ _))

private noncomputable def joint_detector_args (d n : JointVector) (c ω R e s : ℝ) :
    JointArguments :=
  let τ := lwRetardedTime (dipoleHarmonicSource d ω e) (R • n) c (s + R / c)
  (R⁻¹, e, n, joint_position d ω τ, joint_velocity d ω τ, dipoleHarmonicAcceleration d ω τ)

private theorem joint_detector_args_mem (d n : JointVector) (hn : ‖n‖ = 1)
    {c ω R e s : ℝ} (hω : 0 < ω) (hR : 1 ≤ R) (he : |e| ≤ joint_small_radius d c ω) :
    joint_detector_args d n c ω R e s ∈ joint_domain d c ω := by
  let τ := lwRetardedTime (dipoleHarmonicSource d ω e) (R • n) c (s + R / c)
  change (R⁻¹, e, n, joint_position d ω τ, joint_velocity d ω τ, dipoleHarmonicAcceleration d ω τ) ∈ _
  refine ⟨⟨by positivity, ?_⟩, abs_le.mp he, mem_sphere_zero_iff_norm.mpr hn, ?_, ?_, ?_⟩
  · rw [← one_div]
    exact (div_le_one (zero_lt_one.trans_le hR)).mpr hR
  · simpa [mem_closedBall, dist_zero_right] using joint_position_bound d ω τ
  · simpa [mem_closedBall, dist_zero_right] using joint_velocity_bound d ω τ hω.le
  · simpa [mem_closedBall, dist_zero_right] using joint_acceleration_bound d ω τ

private theorem joint_small_subluminal (d : JointVector) {c ω e : ℝ}
    (hc : 0 < c) (hω : 0 < ω) (he : |e| ≤ joint_small_radius d c ω) :
    |e| * ‖d‖ * ω < c := by
  have hSmall := joint_small_radius_bounds d hc hω
  have h : (|e| * (ω * ‖d‖)) / c < 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hc.le).trans_lt hSmall.2.2
  have ht := (div_lt_iff₀ hc).mp h
  nlinarith only [ht, hc]

private theorem joint_actual_source (d n : JointVector) (hn : ‖n‖ = 1)
    (q R e s : ℝ) {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hR : 1 ≤ R) (he : |e| ≤ joint_small_radius d c ω) :
    let z := dipoleHarmonicSource d ω e
    let p := joint_detector_args d n c ω R e s
    let C := q / (4 * Real.pi * ε₀)
    R • lwElectricField z (R • n) c ε₀ q (s + R / c) =
      (C / R) • n + e • joint_electric C c p ∧
    R • lwMagneticField z (R • n) c ε₀ q (s + R / c) = e • joint_magnetic C c p := by
  let z := dipoleHarmonicSource d ω e
  let k : ℝ≥0 := ⟨|e| * ‖d‖ * ω, by positivity⟩
  let C := q / (4 * Real.pi * ε₀)
  let τ := lwRetardedTime z (R • n) c (s + R / c)
  let Y := joint_position d ω τ
  let V := joint_velocity d ω τ
  let A := dipoleHarmonicAcceleration d ω τ
  let p := joint_detector_args d n c ω R e s
  let ρ := R⁻¹
  let η := joint_direction p
  let L := joint_ratio p
  let κ := joint_kappa c p
  let G := joint_gamma_factor c p
  let W := joint_weight c p
  let D := joint_direction_slope p
  let S := joint_weight_slope c p
  let d' := η - (c⁻¹ * e) • V
  let X := lwCross η (lwCross d' A)
  let E := lwElectricField z (R • n) c ε₀ q (s + R / c)
  let B := lwMagneticField z (R • n) c ε₀ q (s + R / c)
  let w := R • n - z τ
  let r := ‖w‖
  let r₀ := ‖joint_offset p‖
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hSpeed : (k : ℝ) < c := joint_small_subluminal d hc hω he
  have hGeom := joint_domain_positive d hc hω (joint_detector_args_mem d n hn hω hR he (s := s))
  have hr₀ : 0 < r₀ := hGeom.1
  have hκ : 0 < κ := hGeom.2
  have hZ : z τ = e • Y := joint_source_position d ω e τ
  have hV : deriv z τ = e • V := joint_source_velocity d ω e τ
  have hA : deriv (deriv z) τ = e • A := joint_source_acceleration d ω e τ
  have hWvec : w = R • joint_offset p := by
    change R • n - z τ = R • (n - (ρ * e) • Y)
    rw [hZ, smul_sub, smul_smul]
    congr 2
    dsimp only [ρ]
    rw [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
  have hrEq : r = R * r₀ := by
    change ‖w‖ = _
    rw [hWvec, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
  have hr : 0 < r := by rw [hrEq]; exact mul_pos hRpos hr₀
  have hLook : r⁻¹ • w = η := by
    change r⁻¹ • w = r₀⁻¹ • joint_offset p
    rw [hWvec, smul_smul, hrEq]
    congr 1
    field_simp [hRpos.ne', hr₀.ne'] <;> ring
  have hK : lienardAngularKappa c η (deriv z τ) = κ := by
    rw [hV, lienardAngularKappa, real_inner_smul_right]
    change 1 - e * ⟪η, V⟫_ℝ / c = 1 - e * (⟪η, V⟫_ℝ / c)
    ring
  have hG : 1 - ‖deriv z τ‖ ^ 2 / c ^ 2 = G := by
    rw [hV, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have hDir : η - c⁻¹ • deriv z τ = d' := by rw [hV, smul_smul]
  have hOff : R • n ≠ z τ := fun h => (norm_pos_iff.mp hr) (sub_eq_zero.mpr h)
  have hs := joint_harmonic_smooth d ω e
  have hs' : ContDiff ℝ 1 (deriv z) := hs.deriv'
  have h := lw_electric_magnetic_fields z (R • n) q hc hε₀ hSpeed
    (joint_harmonic_lipschitz d ω e hω.le) (hs.differentiable (by norm_num))
    (hs'.differentiable (by norm_num) _) hOff
  have hE : E = (C * G / (κ ^ 3 * r ^ 2)) • d' +
      (C / (c ^ 2 * κ ^ 3 * r)) • lwCross η (lwCross d' (e • A)) := by
    have hNative : E = (C * (1 - ‖deriv z τ‖ ^ 2 / c ^ 2) /
        (lienardAngularKappa c (r⁻¹ • w) (deriv z τ) ^ 3 * r ^ 2)) •
          (r⁻¹ • w - c⁻¹ • deriv z τ) +
        (C / (c ^ 2 * lienardAngularKappa c (r⁻¹ • w) (deriv z τ) ^ 3 * r)) •
          lwCross (r⁻¹ • w) (lwCross (r⁻¹ • w - c⁻¹ • deriv z τ) (deriv (deriv z) τ)) := h.1
    rw [hLook, hK, hG, hDir, hA] at hNative
    exact hNative
  have hB : B = c⁻¹ • lwCross η E := by
    have hNative : B = c⁻¹ • lwCross (r⁻¹ • w) E := h.2
    rwa [hLook] at hNative
  have hScaleV : R * (C * G / (κ ^ 3 * r ^ 2)) = (C / R) * W := by
    rw [hrEq]
    change R * (C * G / (κ ^ 3 * (R * r₀) ^ 2)) = C / R * (r₀⁻¹ ^ 2 * G / κ ^ 3)
    field_simp [hRpos.ne', hr₀.ne', hκ.ne'] <;> ring
  have hScaleA : R * (C / (c ^ 2 * κ ^ 3 * r)) = C * L / (c ^ 2 * κ ^ 3) := by
    rw [hrEq]
    change R * (C / (c ^ 2 * κ ^ 3 * (R * r₀))) = C * r₀⁻¹ / (c ^ 2 * κ ^ 3)
    field_simp [hRpos.ne', hr₀.ne', hκ.ne', hc.ne'] <;> ring
  have hη : η = n + e • D := joint_direction_difference p hn hr₀
  have hWeight : W = 1 + e * S := joint_weight_difference c p hn hr₀ hκ.ne'
  have hd' : d' = n + e • (D - c⁻¹ • V) := by
    change η - (c⁻¹ * e) • V = _
    rw [hη]
    module
  have hExpansion : W • d' = n + e • (S • n + W • (D - c⁻¹ • V)) := by
    rw [hd', smul_add]
    rw [show W • n = n + (e * S) • n by rw [hWeight, add_smul, one_smul]]
    module
  have hEfinal : R • E = (C / R) • n + e • joint_electric C c p := by
    rw [hE, smul_add, smul_smul, hScaleV, joint_cross_smul_right, joint_cross_smul_right]
    rw [show (C / R * W) • d' = (C / R) • (W • d') by rw [smul_smul]]
    rw [hExpansion]
    change (C / R) • (n + e • (S • n + W • (D - c⁻¹ • V))) +
      R • (C / (c ^ 2 * κ ^ 3 * r)) • e • X = _
    rw [smul_smul, hScaleA]
    change _ = (C / R) • n + e • ((C * ρ) • (S • n + W • (D - c⁻¹ • V)) +
      (C * L / (c ^ 2 * κ ^ 3)) • X)
    rw [div_eq_mul_inv C R]
    module
  have hCross : lwCross η n = e • lwCross D n := by
    rw [hη, joint_cross_add_left, joint_cross_self, zero_add, joint_cross_smul_left]
  have hScaleB : R • B = c⁻¹ • lwCross η (R • E) := by
    rw [hB, joint_cross_smul_right, smul_smul, smul_smul, mul_comm]
  refine ⟨hEfinal, ?_⟩
  rw [hScaleB, hEfinal, joint_cross_add_right, joint_cross_smul_right, joint_cross_smul_right, hCross]
  change _ = e • (c⁻¹ • (lwCross η (joint_electric C c p) + (C * ρ) • lwCross D n))
  rw [div_eq_mul_inv C R]
  module

private theorem joint_detector_pair_identity (d n : JointVector) (hn : ‖n‖ = 1)
    (q R e s : ℝ) {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hR : 1 ≤ R) (he : |e| ≤ joint_small_radius d c ω) (he₀ : e ≠ 0) :
    let C := q / (4 * Real.pi * ε₀)
    let pp := joint_detector_args d n c ω R e s
    let pm := joint_detector_args d n c ω R (-e) s
    dipoleNormalizedDetectorElectric d n q ε₀ c ω R e s =
      joint_electric C c pp - joint_electric (-C) c pm ∧
    dipoleNormalizedDetectorMagnetic d n q ε₀ c ω R e s =
      joint_magnetic C c pp - joint_magnetic (-C) c pm := by
  let zp := dipoleHarmonicSource d ω e
  let zm := dipoleHarmonicSource d ω (-e)
  let Cp := q / (4 * Real.pi * ε₀)
  let pp := joint_detector_args d n c ω R e s
  let pm := joint_detector_args d n c ω R (-e) s
  let Ep := lwElectricField zp (R • n) c ε₀ q (s + R / c)
  let Em := lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
  let Bp := lwMagneticField zp (R • n) c ε₀ q (s + R / c)
  let Bm := lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
  have hp := joint_actual_source d n hn q R e s hε₀ hc hω hR he
  have hm := joint_actual_source d n hn (-q) R (-e) s hε₀ hc hω hR
    (by simpa only [abs_neg] using he)
  have hEp : R • Ep = (Cp / R) • n + e • joint_electric Cp c pp := hp.1
  have hEm : R • Em = ((-Cp) / R) • n + (-e) • joint_electric (-Cp) c pm := by
    simpa only [Cp, neg_div] using hm.1
  have hBp : R • Bp = e • joint_magnetic Cp c pp := hp.2
  have hBm : R • Bm = (-e) • joint_magnetic (-Cp) c pm := by
    simpa only [Cp, neg_div] using hm.2
  have hElectric : R • (Ep + Em) =
      e • (joint_electric Cp c pp - joint_electric (-Cp) c pm) := by
    rw [smul_add, hEp, hEm, neg_div]
    module
  have hMagnetic : R • (Bp + Bm) =
      e • (joint_magnetic Cp c pp - joint_magnetic (-Cp) c pm) := by
    rw [smul_add, hBp, hBm]
    module
  change (R / e) • (Ep + Em) = _ ∧ (R / e) • (Bp + Bm) = _
  rw [div_eq_inv_mul, ← smul_smul, ← smul_smul, hElectric, hMagnetic]
  simp only [smul_smul, inv_mul_cancel₀ he₀, one_smul, Cp, pp, pm, and_self]

private abbrev joint_filter : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝[≠] 0

private theorem joint_eventual_domain (d : JointVector) {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) :
    ∀ᶠ p : ℝ × ℝ in joint_filter, 1 ≤ p.1 ∧ |p.2| ≤ joint_small_radius d c ω ∧ p.2 ≠ 0 := by
  have hF : Tendsto (Prod.fst : ℝ × ℝ → ℝ) joint_filter atTop := tendsto_fst
  have hS : Tendsto (Prod.snd : ℝ × ℝ → ℝ) joint_filter (𝓝[≠] 0) := tendsto_snd
  have hS0 := hS.mono_right nhdsWithin_le_nhds
  have hAbs : Tendsto (fun p : ℝ × ℝ => |p.2|) joint_filter (𝓝 (0 : ℝ)) := by
    change Tendsto ((abs : ℝ → ℝ) ∘ Prod.snd) joint_filter (𝓝 0)
    simpa only [abs_zero] using ((continuous_abs.tendsto (0 : ℝ)).comp hS0)
  have hSmall := joint_small_radius_bounds d hc hω
  filter_upwards [hF.eventually (eventually_ge_atTop 1),
    hAbs.eventually (gt_mem_nhds hSmall.1), hS.eventually self_mem_nhdsWithin] with p hp hε hε₀
  exact ⟨hp, hε.le, hε₀⟩

private theorem joint_actual_args_tendsto (d n : JointVector) (hn : ‖n‖ = 1) (s : ℝ)
    {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun p : ℝ × ℝ => joint_detector_args d n c ω p.1 (σ * p.2) s) joint_filter
      (𝓝 (0, 0, n, joint_position d ω s, joint_velocity d ω s, dipoleHarmonicAcceleration d ω s)) := by
  let ε (p : ℝ × ℝ) := σ * p.2
  let τ (p : ℝ × ℝ) :=
    lwRetardedTime (dipoleHarmonicSource d ω (ε p)) (p.1 • n) c (s + p.1 / c)
  have hR : Tendsto (Prod.fst : ℝ × ℝ → ℝ) joint_filter atTop := tendsto_fst
  have hS : Tendsto (Prod.snd : ℝ × ℝ → ℝ) joint_filter (𝓝[≠] 0) := tendsto_snd
  have hε : Tendsto ε joint_filter (𝓝 (0 : ℝ)) := by
    simpa only [ε, mul_zero] using (hS.mono_right nhdsWithin_le_nhds).const_mul σ
  have hτ : Tendsto τ joint_filter (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hMaj : Tendsto (fun p => |ε p| * ‖d‖ / c) joint_filter (𝓝 (0 : ℝ)) := by
      have hAbs : Tendsto (fun p => |ε p|) joint_filter (𝓝 (0 : ℝ)) := by
        change Tendsto ((abs : ℝ → ℝ) ∘ ε) joint_filter (𝓝 0)
        simpa only [abs_zero] using ((continuous_abs.tendsto (0 : ℝ)).comp hε)
      simpa only [zero_mul, zero_div] using (hAbs.mul_const ‖d‖).div_const c
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ hMaj
    filter_upwards [joint_eventual_domain d hc hω] with p hp
    have hSmall : |ε p| ≤ joint_small_radius d c ω := by
      simpa only [ε, abs_mul, hσ, one_mul] using hp.2.1
    rw [Real.dist_eq]
    exact dipole_detector_harmonic_clock d n hn p.1 (ε p) s hc hω (zero_lt_one.le.trans hp.1)
      (joint_small_subluminal d hc hω hSmall)
  have hy : Continuous (joint_position d ω) := by unfold joint_position; fun_prop
  have hv : Continuous (joint_velocity d ω) := by unfold joint_velocity; fun_prop
  have ha : Continuous (dipoleHarmonicAcceleration d ω) := by unfold dipoleHarmonicAcceleration; fun_prop
  have hY : Tendsto (fun p => joint_position d ω (τ p)) joint_filter (𝓝 (joint_position d ω s)) :=
    (hy.tendsto s).comp hτ
  have hV : Tendsto (fun p => joint_velocity d ω (τ p)) joint_filter (𝓝 (joint_velocity d ω s)) :=
    (hv.tendsto s).comp hτ
  have hA : Tendsto (fun p => dipoleHarmonicAcceleration d ω (τ p)) joint_filter
      (𝓝 (dipoleHarmonicAcceleration d ω s)) := (ha.tendsto s).comp hτ
  exact (tendsto_inv_atTop_zero.comp hR).prodMk_nhds (hε.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (hY.prodMk_nhds (hV.prodMk_nhds hA))))

private theorem joint_zero_kernel (n Y V A : JointVector) (hn : ‖n‖ = 1) (C c : ℝ) :
    joint_electric C c (0, 0, n, Y, V, A) = (C / c ^ 2) • lwCross n (lwCross n A) ∧
    joint_magnetic C c (0, 0, n, Y, V, A) =
      radiationMagneticField c n ((C / c ^ 2) • lwCross n (lwCross n A)) := by
  have hOff : joint_offset (0, 0, n, Y, V, A) = n := by
    simp [joint_offset]
  have hRatio : joint_ratio (0, 0, n, Y, V, A) = 1 := by rw [joint_ratio, hOff, hn, inv_one]
  have hLook : joint_direction (0, 0, n, Y, V, A) = n := by
    rw [joint_direction, hRatio, hOff, one_smul]
  have hK : joint_kappa c (0, 0, n, Y, V, A) = 1 := by simp [joint_kappa]
  have hE : joint_electric C c (0, 0, n, Y, V, A) =
      (C / c ^ 2) • lwCross n (lwCross n A) := by
    simp only [joint_electric, hRatio, hLook, hK, mul_zero, zero_smul, zero_add, mul_one,
      one_pow, sub_zero]
  exact ⟨hE, by simp only [joint_magnetic, hLook, hE, mul_zero, zero_smul, add_zero,
    radiationMagneticField, one_div, lwCross]⟩

private theorem joint_zero_pair (d n : JointVector) (hn : ‖n‖ = 1) (q ε₀ c ω s : ℝ) :
    let C := q / (4 * Real.pi * ε₀)
    let p := (0, 0, n, joint_position d ω s, joint_velocity d ω s, dipoleHarmonicAcceleration d ω s)
    let E := larmorField q ε₀ c 1 n (deriv (deriv (dipoleDisplacement ((2 : ℝ) • d) ω)) s)
    joint_electric C c p - joint_electric (-C) c p = E ∧
    joint_magnetic C c p - joint_magnetic (-C) c p = radiationMagneticField c n E := by
  let C := q / (4 * Real.pi * ε₀)
  let a := dipoleHarmonicAcceleration d ω s
  let p : JointArguments := (0, 0, n, joint_position d ω s, joint_velocity d ω s, a)
  let E := larmorField q ε₀ c 1 n (deriv (deriv (dipoleDisplacement ((2 : ℝ) • d) ω)) s)
  let U := (C / c ^ 2) • lwCross n (lwCross n a)
  have hp := joint_zero_kernel n (joint_position d ω s) (joint_velocity d ω s) a hn C c
  have hm := joint_zero_kernel n (joint_position d ω s) (joint_velocity d ω s) a hn (-C) c
  have hEplus : joint_electric C c p = U := hp.1
  have hEminus : joint_electric (-C) c p = -U := by simpa only [U, neg_div, neg_smul] using hm.1
  have hE : E = U - (-U) := by
    have hAccel : deriv (deriv (dipoleDisplacement ((2 : ℝ) • d) ω)) s = (2 : ℝ) • a :=
      joint_source_acceleration d ω 2 s
    change larmorField q ε₀ c 1 n _ = _
    rw [hAccel]
    change (q / (4 * Real.pi * ε₀ * c ^ 2 * 1)) • lwCross n (lwCross n ((2 : ℝ) • a)) = _
    rw [joint_cross_smul_right, joint_cross_smul_right, mul_one, ← div_div]
    dsimp only [U, C]
    module
  have hBplus : joint_magnetic C c p = radiationMagneticField c n U := hp.2
  have hBminus : joint_magnetic (-C) c p = radiationMagneticField c n (-U) := by
    simpa only [U, neg_div, neg_smul] using hm.2
  change joint_electric C c p - joint_electric (-C) c p = E ∧
    joint_magnetic C c p - joint_magnetic (-C) c p = radiationMagneticField c n E
  rw [hEplus, hEminus, hBplus, hBminus, hE]
  refine ⟨rfl, ?_⟩
  change (1 / c) • lwCross n U - (1 / c) • lwCross n (-U) = (1 / c) • lwCross n (U - (-U))
  have hAdd : lwCross n (U - (-U)) = lwCross n U - lwCross n (-U) := by
    change WithLp.toLp 2 (crossProduct n.ofLp (U.ofLp - (-U).ofLp)) = _
    rw [map_sub]
    rfl
  rw [hAdd, smul_sub]

/-- Joint limit of the two actual normalized detector fields. -/
theorem dipole_detector_joint_fields
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    let E := larmorField q ε₀ c 1 n (deriv (deriv (dipoleDisplacement ((2 : ℝ) • d) ω)) s)
    Tendsto (fun p : ℝ × ℝ => dipoleNormalizedDetectorElectric d n q ε₀ c ω p.1 p.2 s)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun p : ℝ × ℝ => dipoleNormalizedDetectorMagnetic d n q ε₀ c ω p.1 p.2 s)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 (radiationMagneticField c n E)) := by

  let C := q / (4 * Real.pi * ε₀)
  let b : JointArguments := (0, 0, n, joint_position d ω s, joint_velocity d ω s, dipoleHarmonicAcceleration d ω s)
  let P (p : ℝ × ℝ) := joint_detector_args d n c ω p.1 p.2 s
  let M (p : ℝ × ℝ) := joint_detector_args d n c ω p.1 (-p.2) s
  have hP : Tendsto P joint_filter (𝓝 b) := by
    simpa only [P, one_mul] using joint_actual_args_tendsto d n hn s hc hω 1 (by norm_num)
  have hM : Tendsto M joint_filter (𝓝 b) := by
    simpa only [M, neg_one_mul] using joint_actual_args_tendsto d n hn s hc hω (-1) (by norm_num)
  have hb : 0 < ‖joint_offset b‖ := by
    simpa [b, joint_offset, hn] using (zero_lt_one : (0 : ℝ) < 1)
  have hk : joint_kappa c b ≠ 0 := by simp [joint_kappa, b]
  have hp := joint_kernel_continuous C c hc.ne' b hb hk
  have hm := joint_kernel_continuous (-C) c hc.ne' b hb hk
  have hEL := (hp.1.tendsto.comp hP).sub (hm.1.tendsto.comp hM)
  have hBL := (hp.2.tendsto.comp hP).sub (hm.2.tendsto.comp hM)
  have hEq := joint_zero_pair d n hn q ε₀ c ω s
  change joint_electric C c b - joint_electric (-C) c b = _ ∧
    joint_magnetic C c b - joint_magnetic (-C) c b = _ at hEq
  rw [hEq.1] at hEL
  rw [hEq.2] at hBL
  constructor
  · apply hEL.congr'
    filter_upwards [joint_eventual_domain d hc hω] with p hp
    exact (joint_detector_pair_identity d n hn q p.1 p.2 s hε₀ hc hω hp.1 hp.2.1 hp.2.2).1.symm
  · apply hBL.congr'
    filter_upwards [joint_eventual_domain d hc hω] with p hp
    exact (joint_detector_pair_identity d n hn q p.1 p.2 s hε₀ hc hω hp.1 hp.2.1 hp.2.2).2.symm

private theorem joint_detector_normalized_flux
    (d n : JointVector) (q ε₀ c ω R e s : ℝ) :
    dipoleDetectorFlux d n q ε₀ c ω e R s / e ^ 2 =
      ⟪poyntingVector ε₀ c (dipoleNormalizedDetectorElectric d n q ε₀ c ω R e s)
        (dipoleNormalizedDetectorMagnetic d n q ε₀ c ω R e s), n⟫_ℝ := by
  let zp := dipoleHarmonicSource d ω e
  let zm := dipoleHarmonicSource d ω (-e)
  let E := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
    lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
  let B := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
    lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
  change R ^ 2 * ⟪(ε₀ * c ^ 2) • lwCross E B, n⟫_ℝ / e ^ 2 =
    ⟪(ε₀ * c ^ 2) • lwCross ((R / e) • E) ((R / e) • B), n⟫_ℝ
  rw [joint_cross_smul_left, joint_cross_smul_right, smul_smul, smul_smul,
    real_inner_smul_left, real_inner_smul_left]
  calc
    _ = (R ^ 2 / e ^ 2) * (ε₀ * c ^ 2 * ⟪lwCross E B, n⟫_ℝ) := by ring
    _ = _ := by rw [← div_pow]; ring

private theorem joint_norm_poynting (ε₀ c : ℝ) (E B n : JointVector) (hn : ‖n‖ = 1)
    (hε₀ : 0 < ε₀) :
    ‖⟪poyntingVector ε₀ c E B, n⟫_ℝ‖ ≤ (ε₀ * c ^ 2) * (‖E‖ * ‖B‖) := by
  have hcros : ‖lwCross E B‖ ≤ ‖E‖ * ‖B‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖(WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp) : JointVector)‖ ^ 2 ≤ (‖E‖ * ‖B‖) ^ 2
    rw [norm_cross_sq, mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  change ‖⟪(ε₀ * c ^ 2) • lwCross E B, n⟫_ℝ‖ ≤ _
  rw [real_inner_smul_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ε₀ * c ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (by simpa [hn] using abs_real_inner_le_norm (lwCross E B) n :
    |⟪lwCross E B, n⟫_ℝ| ≤ ‖lwCross E B‖).trans hcros

private theorem joint_flux_tendsto_angular (d n : JointVector) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun p : ℝ × ℝ => dipoleDetectorFlux d n q ε₀ c ω p.2 p.1 s / p.2 ^ 2) joint_filter
      (𝓝 (dipoleFlux q ε₀ c 1 n ((2 : ℝ) • d) ω s)) := by
  have h := dipole_detector_joint_fields d n hn q s hε₀ hc hω
  have hCross := (joint_cross_continuous.tendsto _).comp (h.1.prodMk_nhds h.2)
  have hFlux := (hCross.const_smul (ε₀ * c ^ 2)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := n))
  simpa only [joint_detector_normalized_flux, dipoleFlux, larmorFlux, poyntingVector, lwCross,
    Function.comp_apply] using hFlux

private theorem joint_inner_limits {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hJ : Tendsto f joint_filter (𝓝 L))
    (hS : ∀ᶠ e : ℝ in 𝓝[≠] 0, Tendsto (fun R => f (R, e)) atTop (𝓝 (g e))) :
    Tendsto g (𝓝[≠] 0) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hNear := (Metric.tendsto_nhds.mp hJ) (δ / 2) (by positivity)
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.mp hNear
  filter_upwards [hV, hS] with e he hR
  have hDist : Tendsto (fun R => dist (f (R, e)) L) atTop (𝓝 (dist (g e) L)) :=
    hR.dist tendsto_const_nhds
  have hBound : dist (g e) L ≤ δ / 2 :=
    le_of_tendsto hDist (hU.mono fun R hR' => (hUV hR' he).le)
  exact hBound.trans_lt (by linarith)

/-- The averaged normalized coherent power converges jointly in radius and
excursion to the electric dipole coefficient. -/
theorem dipole_detector_average_joint_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun p : ℝ × ℝ => dipoleDetectorAveragePower (A • e) q ε₀ c ω p.2 p.1 / p.2 ^ 2)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  let d := A • e
  let C := q / (4 * Real.pi * ε₀)
  let μΩ : Measure JointSphere := (volume : Measure JointVector).toSphere
  let T := 2 * Real.pi / ω
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  let μ := μΩ.prod ν
  let F (p : ℝ × ℝ) (x : JointSphere × ℝ) := dipoleDetectorFlux d x.1.val q ε₀ c ω p.2 p.1 x.2 / p.2 ^ 2
  let G (x : JointSphere × ℝ) := dipoleFlux q ε₀ c 1 x.1.val ((2 : ℝ) • d) ω x.2
  letI : IsFiniteMeasure μΩ := inferInstanceAs (IsFiniteMeasure (volume : Measure JointVector).toSphere)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 T
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μΩ.prod ν))
  have hMeas : ∀ᶠ p : ℝ × ℝ in joint_filter, AEStronglyMeasurable (F p) μ := by
    filter_upwards [joint_eventual_domain d hc hω] with p hp
    have hSmall := joint_small_radius_bounds d hc hω
    have hM : |p.2| * ‖d‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hp.2.1 (norm_nonneg _)).trans hSmall.2.1.le
    have hRad : max 1 (2 * (|p.2| * ‖d‖)) ≤ p.1 := max_le hp.1 (by linarith [hp.1])
    obtain ⟨_, -, hSmooth⟩ := dipole_detector_flux_bound d q p.2 hε₀ hc hω
      (joint_small_subluminal d hc hω hp.2.1)
    exact ((hSmooth p.1 hRad).1.div_const (p.2 ^ 2)).aestronglyMeasurable
  obtain ⟨H₁, hH₁, hpH⟩ := joint_kernel_bounded d C hc hω
  obtain ⟨H₂, hH₂, hmH⟩ := joint_kernel_bounded d (-C) hc hω
  let B := (ε₀ * c ^ 2) * ((H₁ + H₂) * (H₁ + H₂))
  have hBound : ∀ᶠ p : ℝ × ℝ in joint_filter, ∀ᵐ x ∂μ, ‖F p x‖ ≤ B := by
    filter_upwards [joint_eventual_domain d hc hω] with p hp
    exact Filter.Eventually.of_forall fun x => by
      let n := x.1.val
      have hn : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.property
      let pp := joint_detector_args d n c ω p.1 p.2 x.2
      let pm := joint_detector_args d n c ω p.1 (-p.2) x.2
      have hPP : pp ∈ joint_domain d c ω := joint_detector_args_mem d n hn hω hp.1 hp.2.1
      have hPM : pm ∈ joint_domain d c ω :=
        joint_detector_args_mem d n hn hω hp.1 (by simpa only [abs_neg] using hp.2.1)
      have hId := joint_detector_pair_identity d n hn q p.1 p.2 x.2 hε₀ hc hω hp.1 hp.2.1 hp.2.2
      have hE : ‖dipoleNormalizedDetectorElectric d n q ε₀ c ω p.1 p.2 x.2‖ ≤ H₁ + H₂ := by
        rw [hId.1]
        exact (norm_sub_le _ _).trans (add_le_add (hpH pp hPP).1 (hmH pm hPM).1)
      have hM : ‖dipoleNormalizedDetectorMagnetic d n q ε₀ c ω p.1 p.2 x.2‖ ≤ H₁ + H₂ := by
        rw [hId.2]
        exact (norm_sub_le _ _).trans (add_le_add (hpH pp hPP).2 (hmH pm hPM).2)
      change ‖dipoleDetectorFlux d n q ε₀ c ω p.2 p.1 x.2 / p.2 ^ 2‖ ≤ B
      rw [joint_detector_normalized_flux]
      exact (joint_norm_poynting ε₀ c _ _ n hn hε₀).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hE hM (norm_nonneg _) (by positivity)) (by positivity))
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun p => F p x) joint_filter (𝓝 (G x)) :=
    Filter.Eventually.of_forall fun x =>
      joint_flux_tendsto_angular d x.1.val (mem_sphere_zero_iff_norm.mp x.1.property) q x.2 hε₀ hc hω
  have hDom : Integrable (fun _ : JointSphere × ℝ => B) μ := integrable_const B
  let L := (ω / (2 * Real.pi)) * ∫ x, G x ∂μ
  let J (p : ℝ × ℝ) := dipoleDetectorAveragePower d q ε₀ c ω p.2 p.1 / p.2 ^ 2
  have hInt := (tendsto_integral_filter_of_dominated_convergence (fun _ => B) hMeas hBound hDom hLim).const_mul
    (ω / (2 * Real.pi))
  have hJ : Tendsto J joint_filter (𝓝 L) := by
    apply hInt.congr
    intro p
    let K (x : JointSphere × ℝ) := dipoleDetectorFlux d x.1.val q ε₀ c ω p.2 p.1 x.2
    change (ω / (2 * Real.pi)) * (∫ x, K x / p.2 ^ 2 ∂μ) =
      ((ω / (2 * Real.pi)) * ∫ x, K x ∂μ) / p.2 ^ 2
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    ring
  have hSeq := dipole_detector_sequential_limit e he q A hε₀ hc hω
  have hL := joint_inner_limits hJ hSeq.1
  have hEq := tendsto_nhds_unique hL hSeq.2
  rwa [hEq] at hJ

end Coelestis.Electromagnetism
