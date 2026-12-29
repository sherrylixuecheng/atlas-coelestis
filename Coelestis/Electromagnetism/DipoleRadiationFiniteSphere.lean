import Coelestis.Electromagnetism.DipoleRadiationFromRetardedFields
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coherent dipole power through a finite detector sphere (EL-12)

A fixed-center detector sphere of radius `R` is sampled over one time period.
Its surface element is `R² dΩ`, and its electric and magnetic fields are each the
sum of the two actual retarded fields. For fixed subluminal excursion, the mean
flux tends to the far-field angular average. The small-excursion limit is then
taken after the radius limit.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace NNReal Topology Matrix

namespace Coelestis.Electromagnetism

/-- Radius-scaled radial flux from the sum of the actual fields at `(R n,s+R/c)`. -/
noncomputable def dipoleDetectorFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε R s : ℝ) : ℝ :=
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  let E := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
    lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
  let B := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
    lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
  R ^ 2 * ⟪poyntingVector ε₀ c E B, n⟫_ℝ

/-- The detector-sphere flux through one period divided by its duration. -/
noncomputable def dipoleDetectorAveragePower (d : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε R : ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
    dipoleDetectorFlux d p.1.val q ε₀ c ω ε R p.2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi / ω))))

private abbrev DetectorVector := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev DetectorSphere := Metric.sphere (0 : DetectorVector) 1

private theorem detector_cross_continuous :
    Continuous (fun p : DetectorVector × DetectorVector => lwCross p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have h₁ (j : Fin 3) : Continuous (fun p : DetectorVector × DetectorVector => p.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_fst
  have h₂ (j : Fin 3) : Continuous (fun p : DetectorVector × DetectorVector => p.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

private theorem detector_cross_cont {X : Type*} [TopologicalSpace X] {u v : X → DetectorVector}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun p => lwCross (u p) (v p)) := by
  change Continuous ((fun p : DetectorVector × DetectorVector => lwCross p.1 p.2) ∘
    (fun p => (u p, v p)))
  exact detector_cross_continuous.comp (hu.prodMk hv)

private theorem detector_cross_bound (u v : DetectorVector) :
    ‖lwCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖(WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) : DetectorVector)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2
  rw [norm_cross_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

private theorem detector_distance_lower (n w : DetectorVector) (hn : ‖n‖ = 1)
    {M R : ℝ} (hw : ‖w‖ ≤ M) (hR : 0 ≤ R) :
    R - M ≤ ‖R • n - w‖ := by
  have h := norm_sub_norm_le (R • n) w
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hn, mul_one] at h
  linarith

private theorem detector_kappa_lower (n v : DetectorVector) (hn : ‖n‖ = 1)
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hv : ‖v‖ ≤ k) :
    1 - (k : ℝ) / c ≤ lienardAngularKappa c n v := by
  have hInner : ⟪n, v⟫_ℝ ≤ ‖v‖ := by simpa [hn] using real_inner_le_norm n v
  exact sub_le_sub_left (div_le_div_of_nonneg_right (hInner.trans hv) hc.le) 1

private theorem detector_norm_direction (w : DetectorVector) (hw : 0 < ‖w‖) :
    ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']

private noncomputable def detector_closed_electric (C c r : ℝ) (n v a : DetectorVector) :
    DetectorVector :=
  let κ := lienardAngularKappa c n v
  let d := n - c⁻¹ • v
  (C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * r ^ 2)) • d +
    (C / (c ^ 2 * κ ^ 3 * r)) • lwCross n (lwCross d a)

private theorem detector_closed_electric_continuous
    {X : Type*} [TopologicalSpace X] (C c : ℝ) (hc : 0 < c)
    {r : X → ℝ} {n v a : X → DetectorVector}
    (hr : Continuous r) (hn : Continuous n) (hv : Continuous v) (ha : Continuous a)
    (hRadius : ∀ p, 0 < r p) (hGap : ∀ p, 0 < lienardAngularKappa c (n p) (v p)) :
    Continuous (fun p => detector_closed_electric C c (r p) (n p) (v p) (a p)) := by
  let κ (p : X) := lienardAngularKappa c (n p) (v p)
  let d (p : X) := n p - c⁻¹ • v p
  have hκ : Continuous κ := continuous_const.sub ((hn.inner (𝕜 := ℝ) hv).div_const c)
  have hd : Continuous d := hn.sub (hv.const_smul c⁻¹)
  have hVel : Continuous (fun p => C * (1 - ‖v p‖ ^ 2 / c ^ 2) / (κ p ^ 3 * r p ^ 2)) :=
    (continuous_const.mul (continuous_const.sub ((hv.norm.pow 2).div_const (c ^ 2)))).div
      ((hκ.pow 3).mul (hr.pow 2)) (fun p =>
        (mul_pos (pow_pos (hGap p) 3) (pow_pos (hRadius p) 2)).ne')
  have hAcc : Continuous (fun p => C / (c ^ 2 * κ p ^ 3 * r p)) :=
    continuous_const.div ((continuous_const.mul (hκ.pow 3)).mul hr)
      (fun p => (mul_pos (mul_pos (sq_pos_of_pos hc) (pow_pos (hGap p) 3)) (hRadius p)).ne')
  exact (hVel.smul hd).add (hAcc.smul (detector_cross_cont hn (detector_cross_cont hd ha)))

private theorem detector_closed_field_eq (z : ℝ → DetectorVector) (x : DetectorVector)
    (q : ℝ) {ε₀ c t : ℝ} {k : ℝ≥0} (hε₀ : 0 < ε₀) (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hs : ContDiff ℝ 2 z)
    (hOff : x ≠ z (lwRetardedTime z x c t)) :
    let τ := lwRetardedTime z x c t
    let w := x - z τ
    let r := ‖w‖
    let n := r⁻¹ • w
    let e := detector_closed_electric (q / (4 * Real.pi * ε₀)) c r n (deriv z τ) (deriv (deriv z) τ)
    lwElectricField z x c ε₀ q t = e ∧ lwMagneticField z x c ε₀ q t = c⁻¹ • lwCross n e := by
  have hs' : ContDiff ℝ 1 (deriv z) := hs.deriv'
  obtain ⟨hE, hB⟩ := lw_electric_magnetic_fields z x q hc hε₀ hk hz
    (hs.differentiable (by norm_num)) (hs'.differentiable (by norm_num) _) hOff
  dsimp only
  refine ⟨hE, hB.trans ?_⟩
  exact congrArg (fun E : DetectorVector =>
    c⁻¹ • lwCross (‖x - z (lwRetardedTime z x c t)‖⁻¹ • (x - z (lwRetardedTime z x c t))) E) hE

private theorem detector_actual_continuous
    (z : ℝ → DetectorVector) (q : ℝ) {ε₀ c M R : ℝ} {k : ℝ≥0}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hk : (k : ℝ) < c) (hR : M < R)
    (hz : LipschitzWith k z) (hs : ContDiff ℝ 2 z) (hBound : ∀ t : ℝ, ‖z t‖ ≤ M) :
    Continuous (fun p : DetectorSphere × ℝ => lwElectricField z (R • p.1.val) c ε₀ q (p.2 + R / c)) ∧
    Continuous (fun p : DetectorSphere × ℝ => lwMagneticField z (R • p.1.val) c ε₀ q (p.2 + R / c)) := by
  let X (p : DetectorSphere × ℝ) := R • p.1.val
  let T (p : DetectorSphere × ℝ) := p.2 + R / c
  let τ (p : DetectorSphere × ℝ) := lwRetardedTime z (X p) c (T p)
  let w (p : DetectorSphere × ℝ) := X p - z (τ p)
  let r (p : DetectorSphere × ℝ) := ‖w p‖
  let η (p : DetectorSphere × ℝ) := (r p)⁻¹ • w p
  let v (p : DetectorSphere × ℝ) := deriv z (τ p)
  let a (p : DetectorSphere × ℝ) := deriv (deriv z) (τ p)
  let C := q / (4 * Real.pi * ε₀)
  let e (p : DetectorSphere × ℝ) := detector_closed_electric C c (r p) (η p) (v p) (a p)
  have hRpos : 0 < R := ((norm_nonneg (z 0)).trans (hBound 0)).trans_lt hR
  have hr (p : DetectorSphere × ℝ) : 0 < r p :=
    (sub_pos.mpr hR).trans_le
      (detector_distance_lower _ _ (mem_sphere_zero_iff_norm.mp p.1.property) (hBound _) hRpos.le)
  have hK (p : DetectorSphere × ℝ) : 0 < lienardAngularKappa c (η p) (v p) := by
    have hηunit : ‖η p‖ = 1 := detector_norm_direction (w p) (hr p)
    have hSpeed : ‖v p‖ ≤ (k : ℝ) := norm_deriv_le_of_lipschitz hz
    exact (sub_pos.mpr ((div_lt_one hc).mpr hk)).trans_le
      (detector_kappa_lower (η p) (v p) hηunit hc hSpeed)
  have hs' : ContDiff ℝ 1 (deriv z) := hs.deriv'
  have hs'' : ContDiff ℝ 0 (deriv (deriv z)) := hs'.deriv'
  have hFields (p : DetectorSphere × ℝ) :
      lwElectricField z (X p) c ε₀ q (T p) = e p ∧
      lwMagneticField z (X p) c ε₀ q (T p) = c⁻¹ • lwCross (η p) (e p) := by
    have hOff : X p ≠ z (τ p) := fun heq => (norm_pos_iff.mp (hr p)) (sub_eq_zero.mpr heq)
    exact detector_closed_field_eq z (X p) q hε₀ hc hk hz hs hOff
  have hDirection : Continuous (fun p : DetectorSphere × ℝ => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hX : Continuous X := hDirection.const_smul R
  have hT : Continuous T := continuous_snd.add continuous_const
  have hEvent : Continuous (fun p : DetectorSphere × ℝ => (X p, T p)) := hX.prodMk hT
  have hRet : Continuous (fun p : DetectorVector × ℝ => lwRetardedTime z p.1 c p.2) :=
    continuous_lwRetardedTime z hc hk hz
  have hτ : Continuous τ := by
    change Continuous ((fun p : DetectorVector × ℝ => lwRetardedTime z p.1 c p.2) ∘
      (fun p : DetectorSphere × ℝ => (X p, T p)))
    exact hRet.comp hEvent
  have hSource : Continuous (fun p => z (τ p)) := hs.continuous.comp hτ
  have hw : Continuous w := by
    change Continuous (fun p => X p - z (τ p))
    exact hX.sub hSource
  have hr' : Continuous r := hw.norm
  have hInv : Continuous (fun p : DetectorSphere × ℝ => (r p)⁻¹) :=
    hr'.inv₀ fun p => (hr p).ne'
  have hη : Continuous η := hInv.smul hw
  have hv : Continuous v := hs'.continuous.comp hτ
  have ha : Continuous a := hs''.continuous.comp hτ
  have he : Continuous e := detector_closed_electric_continuous C c hc hr' hη hv ha hr hK
  have hBcont : Continuous (fun p => c⁻¹ • lwCross (η p) (e p)) :=
    (detector_cross_cont hη he).const_smul c⁻¹
  change Continuous (fun p => lwElectricField z (X p) c ε₀ q (T p)) ∧
    Continuous (fun p => lwMagneticField z (X p) c ε₀ q (T p))
  exact ⟨he.congr (fun p => (hFields p).1.symm), hBcont.congr (fun p => (hFields p).2.symm)⟩

private noncomputable def detector_field_bound (q ε₀ c k D : ℝ) : ℝ :=
  (|q| / (4 * Real.pi * ε₀)) * (1 + k / c) * (4 + 2 * D / c ^ 2) / (1 - k / c) ^ 3

private theorem detector_single_field_bound
    (z : ℝ → DetectorVector) (n : DetectorVector) (hn : ‖n‖ = 1)
    (q s : ℝ) {ε₀ c M D R : ℝ} {k : ℝ≥0}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hk : (k : ℝ) < c)
    (hR : max 1 (2 * M) ≤ R) (hz : LipschitzWith k z) (hs : ContDiff ℝ 2 z)
    (hBound : ∀ t : ℝ, ‖z t‖ ≤ M) (hAccel : ∀ t : ℝ, ‖deriv (deriv z) t‖ ≤ D) :
    ‖R • lwElectricField z (R • n) c ε₀ q (s + R / c)‖ ≤ detector_field_bound q ε₀ c k D ∧
    ‖R • lwMagneticField z (R • n) c ε₀ q (s + R / c)‖ ≤ detector_field_bound q ε₀ c k D / c := by
  let τ := lwRetardedTime z (R • n) c (s + R / c)
  let w := R • n - z τ
  let r := ‖w‖
  let η := r⁻¹ • w
  let v := deriv z τ
  let a := deriv (deriv z) τ
  let κ := lienardAngularKappa c η v
  let K := 1 - (k : ℝ) / c
  let b := 1 + (k : ℝ) / c
  let d := η - c⁻¹ • v
  let C := q / (4 * Real.pi * ε₀)
  let Q := |q| / (4 * Real.pi * ε₀)
  let G := 1 - ‖v‖ ^ 2 / c ^ 2
  let E := lwElectricField z (R • n) c ε₀ q (s + R / c)
  let B := lwMagneticField z (R • n) c ε₀ q (s + R / c)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : 2 * M ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hRad : R / 2 ≤ r := (show R / 2 ≤ R - M by linarith).trans
    (detector_distance_lower n (z τ) hn (hBound τ) hRpos.le)
  have hr : 0 < r := (by positivity : 0 < R / 2).trans_le hRad
  have hη : ‖η‖ = 1 := detector_norm_direction w hr
  have hv : ‖v‖ ≤ (k : ℝ) := norm_deriv_le_of_lipschitz hz
  have ha : ‖a‖ ≤ D := hAccel τ
  have hD : 0 ≤ D := (norm_nonneg a).trans ha
  have hK : 0 < K := sub_pos.mpr ((div_lt_one hc).mpr hk)
  have hκlo : K ≤ κ := detector_kappa_lower η v hη hc hv
  have hκ : 0 < κ := hK.trans_le hκlo
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hC : |C| = Q := by
    dsimp [C, Q]
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * ε₀)]
  have hG0 : 0 ≤ G := by
    apply sub_nonneg.mpr
    exact (div_le_one (sq_pos_of_pos hc)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) (hv.trans hk.le) 2)
  have hG1 : G ≤ 1 := sub_le_self _ (by positivity)
  have hd : ‖d‖ ≤ b := by
    calc
      _ ≤ ‖η‖ + ‖c⁻¹ • v‖ := norm_sub_le _ _
      _ = 1 + ‖v‖ / c := by
        rw [hη, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]
      _ ≤ _ := add_le_add (le_refl 1) (div_le_div_of_nonneg_right hv hc.le)
  have hCross : ‖lwCross η (lwCross d a)‖ ≤ b * D := by
    calc
      _ ≤ ‖η‖ * ‖lwCross d a‖ := detector_cross_bound _ _
      _ = ‖lwCross d a‖ := by rw [hη, one_mul]
      _ ≤ ‖d‖ * ‖a‖ := detector_cross_bound _ _
      _ ≤ b * D := mul_le_mul hd ha (norm_nonneg _) hb
  have hRr : R / r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
  have hInv : r⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hr).mpr (by linarith)
  have hRr₂ : R / r ^ 2 ≤ 4 := by
    calc
      _ = (R / r) * r⁻¹ := by rw [pow_two, ← div_div, div_eq_mul_inv (R / r)]
      _ ≤ 2 * 2 := mul_le_mul hRr hInv (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hKpow : K ^ 3 ≤ κ ^ 3 := pow_le_pow_left₀ hK.le hκlo 3
  have hKinv : (κ ^ 3)⁻¹ ≤ (K ^ 3)⁻¹ :=
    (inv_le_inv₀ (pow_pos hκ 3) (pow_pos hK 3)).mpr hKpow
  have hOff : R • n ≠ z τ := fun heq => (norm_pos_iff.mp hr) (sub_eq_zero.mpr heq)
  have hs' : ContDiff ℝ 1 (deriv z) := hs.deriv'
  have hFields := lw_electric_magnetic_fields z (R • n) q hc hε₀ hk hz
    (hs.differentiable (by norm_num)) (hs'.differentiable (by norm_num) _) hOff
  have hE : E = (C * G / (κ ^ 3 * r ^ 2)) • d +
      (C / (c ^ 2 * κ ^ 3 * r)) • lwCross η (lwCross d a) := hFields.1
  have hB : B = c⁻¹ • lwCross η E := hFields.2
  have hVel : ‖(R * (C * G / (κ ^ 3 * r ^ 2))) • d‖ ≤
      (Q * (K ^ 3)⁻¹ * 4) * b := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hRpos, abs_div, abs_mul, hC,
      abs_of_nonneg hG0, abs_of_pos (mul_pos (pow_pos hκ 3) (pow_pos hr 2))]
    have hCoef : R * (Q * G / (κ ^ 3 * r ^ 2)) = Q * G * (κ ^ 3)⁻¹ * (R / r ^ 2) := by
      field_simp [hκ.ne', hr.ne'] <;> ring
    rw [hCoef]
    calc
      _ ≤ (Q * 1 * (K ^ 3)⁻¹ * 4) * b := by gcongr
      _ = _ := by ring
  have hAcc : ‖(R * (C / (c ^ 2 * κ ^ 3 * r))) • lwCross η (lwCross d a)‖ ≤
      (Q * (K ^ 3)⁻¹ * 2 / c ^ 2) * (b * D) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hRpos, abs_div, hC,
      abs_of_pos (mul_pos (mul_pos (sq_pos_of_pos hc) (pow_pos hκ 3)) hr)]
    have hCoef : R * (Q / (c ^ 2 * κ ^ 3 * r)) = Q * (κ ^ 3)⁻¹ * (R / r) / c ^ 2 := by
      field_simp [hκ.ne', hr.ne', hc.ne'] <;> ring
    rw [hCoef]
    gcongr
  have hEbound : ‖R • E‖ ≤ detector_field_bound q ε₀ c k D := by
    rw [hE, smul_add, smul_smul, smul_smul]
    refine (norm_add_le _ _).trans ((add_le_add hVel hAcc).trans_eq ?_)
    dsimp only [detector_field_bound, Q, K, b]
    ring
  refine ⟨hEbound, ?_⟩
  change ‖R • B‖ ≤ _
  have hEscale : ‖R • E‖ = R * ‖E‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
  rw [hB, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hRpos, abs_of_pos (inv_pos.mpr hc)]
  calc
    _ ≤ R * (c⁻¹ * (‖η‖ * ‖E‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (detector_cross_bound η E)
        (inv_nonneg.mpr hc.le)) hRpos.le
    _ = ‖R • E‖ / c := by rw [hη, one_mul, hEscale]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hEbound hc.le

private theorem detector_harmonic_lipschitz (d : DetectorVector) (ω ε : ℝ) (hω : 0 ≤ ω) :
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

private theorem detector_harmonic_bound (d : DetectorVector) (ω ε t : ℝ) :
    ‖dipoleHarmonicSource d ω ε t‖ ≤ |ε| * ‖d‖ := by
  simp only [dipoleHarmonicSource, dipoleDisplacement, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private theorem detector_harmonic_accel (d : DetectorVector) (ω ε t : ℝ) :
    ‖deriv (deriv (dipoleHarmonicSource d ω ε)) t‖ ≤ ω ^ 2 * (|ε| * ‖d‖) := by
  rw [dipoleHarmonicSource, dipoleDisplacement_deriv_deriv, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (sq_nonneg ω)]
  exact mul_le_mul_of_nonneg_left (detector_harmonic_bound d ω ε t) (sq_nonneg ω)

private theorem detector_harmonic_smooth (d : DetectorVector) (ω ε : ℝ) :
    ContDiff ℝ 2 (dipoleHarmonicSource d ω ε) := by
  unfold dipoleHarmonicSource dipoleDisplacement
  fun_prop

private theorem detector_poynting_bound (E B n : DetectorVector) (hn : ‖n‖ = 1)
    {ε₀ c R : ℝ} (hε₀ : 0 < ε₀) (hR : 0 ≤ R) :
    ‖R ^ 2 * ⟪poyntingVector ε₀ c E B, n⟫_ℝ‖ ≤
      (ε₀ * c ^ 2) * (‖R • E‖ * ‖R • B‖) := by
  change ‖R ^ 2 * ⟪(ε₀ * c ^ 2) • lwCross E B, n⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg R), real_inner_smul_left,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε₀ * c ^ 2)]
  have hInner : |⟪lwCross E B, n⟫_ℝ| ≤ ‖lwCross E B‖ := by
    simpa [hn] using abs_real_inner_le_norm (lwCross E B) n
  calc
    _ ≤ R ^ 2 * (ε₀ * c ^ 2 * (‖E‖ * ‖B‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hInner.trans (detector_cross_bound E B)) (by positivity)) (sq_nonneg R)
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
      ring

/-- Uniform boundedness on all exterior spheres of sufficiently large radius,
with continuity on each sphere and for all center times. -/
theorem dipole_detector_flux_bound
    (d : EuclideanSpace ℝ (Fin 3)) (q ε : ℝ) {ε₀ c ω : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) (hSpeed : |ε| * ‖d‖ * ω < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, max 1 (2 * (|ε| * ‖d‖)) ≤ R →
        Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
          dipoleDetectorFlux d p.1.val q ε₀ c ω ε R p.2) ∧
        ∀ (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
          ∀ s : ℝ, ‖dipoleDetectorFlux d n q ε₀ c ω ε R s‖ ≤ C := by

  let M := |ε| * ‖d‖
  let D := ω ^ 2 * M
  let k : ℝ≥0 := ⟨M * ω, by dsimp [M]; positivity⟩
  let H := detector_field_bound q ε₀ c k D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 < 1 - (k : ℝ) / c := sub_pos.mpr ((div_lt_one hc).mpr hSpeed)
  have hH : 0 ≤ H := by dsimp [H, detector_field_bound]; positivity
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  have hp : LipschitzWith k zp := detector_harmonic_lipschitz d ω ε hω.le
  have hm : LipschitzWith k zm := by
    simpa only [k, M, zm, abs_neg] using detector_harmonic_lipschitz d ω (-ε) hω.le
  have hpM : ∀ t, ‖zp t‖ ≤ M := detector_harmonic_bound d ω ε
  have hmM : ∀ t, ‖zm t‖ ≤ M := by
    simpa only [M, zm, abs_neg] using detector_harmonic_bound d ω (-ε)
  have hpD : ∀ t, ‖deriv (deriv zp) t‖ ≤ D := detector_harmonic_accel d ω ε
  have hmD : ∀ t, ‖deriv (deriv zm) t‖ ≤ D := by
    simpa only [D, M, zm, abs_neg] using detector_harmonic_accel d ω (-ε)
  have hHm : detector_field_bound (-q) ε₀ c k D = H := by
    simp only [detector_field_bound, H, abs_neg]
  refine ⟨ε₀ * c * (2 * H) ^ 2, by positivity, fun R hR => ⟨?_, ?_⟩⟩
  · have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2 : 2 * M ≤ R := (le_max_right _ _).trans hR
    have hRM : M < R := by linarith
    have hCp := detector_actual_continuous zp q (k := k) hε₀ hc hSpeed hRM hp (detector_harmonic_smooth d ω ε) hpM
    have hCm := detector_actual_continuous zm (-q) (k := k) hε₀ hc hSpeed hRM hm
      (detector_harmonic_smooth d ω (-ε)) hmM
    have hN : Continuous (fun p : DetectorSphere × ℝ => p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hS := (detector_cross_cont (hCp.1.add hCm.1) (hCp.2.add hCm.2)).const_smul (ε₀ * c ^ 2)
    exact continuous_const.mul (hS.inner (𝕜 := ℝ) hN)
  · intro n hn s
    let Ep := lwElectricField zp (R • n) c ε₀ q (s + R / c)
    let Em := lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
    let Bp := lwMagneticField zp (R • n) c ε₀ q (s + R / c)
    let Bm := lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
    have hpF := detector_single_field_bound zp n hn q s (k := k) hε₀ hc hSpeed hR hp
      (detector_harmonic_smooth d ω ε) hpM hpD
    have hmF := detector_single_field_bound zm n hn (-q) s (k := k) hε₀ hc hSpeed hR hm
      (detector_harmonic_smooth d ω (-ε)) hmM hmD
    rw [hHm] at hmF
    have hRpos : 0 ≤ R := (show 0 ≤ (1 : ℝ) by norm_num).trans ((le_max_left _ _).trans hR)
    have hE : ‖R • (Ep + Em)‖ ≤ 2 * H := by
      rw [smul_add]
      exact (norm_add_le _ _).trans ((add_le_add hpF.1 hmF.1).trans_eq (by ring))
    have hB : ‖R • (Bp + Bm)‖ ≤ 2 * H / c := by
      rw [smul_add]
      exact (norm_add_le _ _).trans ((add_le_add hpF.2 hmF.2).trans_eq (by ring))
    calc
      _ ≤ (ε₀ * c ^ 2) * (‖R • (Ep + Em)‖ * ‖R • (Bp + Bm)‖) :=
        detector_poynting_bound (Ep + Em) (Bp + Bm) n hn hε₀ hRpos
      _ ≤ (ε₀ * c ^ 2) * ((2 * H) * (2 * H / c)) := by gcongr
      _ = _ := by field_simp [hc.ne'] <;> ring

private theorem detector_harmonic_deriv (d : DetectorVector) (ω ε t : ℝ) :
    deriv (dipoleHarmonicSource d ω ε) t = (-Real.sin (ω * t) * ω) • (ε • d) := by
  exact ((((hasDerivAt_id t).const_mul ω).cos).smul_const (ε • d)).deriv.trans
    (by simp only [mul_one, id_eq])

private theorem detector_harmonic_field_periodic
    (d n : DetectorVector) (hn : ‖n‖ = 1) (q ε R : ℝ) {ε₀ c ω : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hSpeed : |ε| * ‖d‖ * ω < c) (hExterior : |ε| * ‖d‖ < R) :
    Function.Periodic (fun t => lwElectricField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q t)
        (2 * Real.pi / ω) ∧
    Function.Periodic (fun t => lwMagneticField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q t)
        (2 * Real.pi / ω) := by
  let T := 2 * Real.pi / ω
  let z := dipoleHarmonicSource d ω ε
  let k : ℝ≥0 := ⟨|ε| * ‖d‖ * ω, by positivity⟩
  let x := R • n
  let τ (t : ℝ) := lwRetardedTime z x c t
  have hz : LipschitzWith k z := detector_harmonic_lipschitz d ω ε hω.le
  have hs := detector_harmonic_smooth d ω ε
  have hs' : ContDiff ℝ 1 (deriv z) := hs.deriv'
  have hAngle (t : ℝ) : ω * (t + T) = ω * t + 2 * Real.pi := by
    dsimp [T]
    field_simp [hω.ne'] <;> ring
  have hZ (t : ℝ) : z (t + T) = z t := by
    simp only [z, dipoleHarmonicSource, dipoleDisplacement, hAngle, Real.cos_add_two_pi]
  have hV (t : ℝ) : deriv z (t + T) = deriv z t := by
    simp only [z, detector_harmonic_deriv, hAngle, Real.sin_add_two_pi]
  have hA (t : ℝ) : deriv (deriv z) (t + T) = deriv (deriv z) t := by
    change deriv (deriv (dipoleDisplacement (ε • d) ω)) (t + T) =
      deriv (deriv (dipoleDisplacement (ε • d) ω)) t
    simp only [dipoleDisplacement_deriv_deriv, dipoleDisplacement, hAngle, Real.cos_add_two_pi]
  have hShift (t : ℝ) : τ (t + T) = τ t + T := by
    have hArrival (u : ℝ) : lwArrivalTime z x c (u + T) = lwArrivalTime z x c u + T := by
      unfold lwArrivalTime
      rw [hZ]
      ring
    have hTrue := lwArrivalTime_lwRetardedTime z x hc (k := k) hSpeed hz t
    have hAt : lwArrivalTime z x c (τ t + T) = t + T := by rw [hArrival, hTrue]
    change lwRetardedTime z x c (t + T) = τ t + T
    rw [← hAt]
    exact lwRetardedTime_lwArrivalTime z x hc (k := k) hSpeed hz _
  have hRpos : 0 < R := (show 0 ≤ |ε| * ‖d‖ by positivity).trans_lt hExterior
  have hOff (t : ℝ) : x ≠ z (τ t) := by
    have hLower := detector_distance_lower n (z (τ t)) hn (detector_harmonic_bound d ω ε (τ t)) hRpos.le
    have hPos := (sub_pos.mpr hExterior).trans_le hLower
    exact fun h => (norm_pos_iff.mp hPos) (sub_eq_zero.mpr h)
  have hFields (t : ℝ) := lw_electric_magnetic_fields z x q hc hε₀ (k := k) hSpeed hz
    (hs.differentiable (by norm_num)) (hs'.differentiable (by norm_num) _) (hOff t)
  have hE (t : ℝ) : lwElectricField z x c ε₀ q (t + T) = lwElectricField z x c ε₀ q t := by
    have h := (hFields (t + T)).1
    change lwElectricField z x c ε₀ q (t + T) = _ at h
    change _ = _
    rw [show lwRetardedTime z x c (t + T) = τ t + T from hShift t, hZ, hV, hA] at h
    exact h.trans (hFields t).1.symm
  refine ⟨hE, fun t => ?_⟩
  change lwMagneticField z x c ε₀ q (t + T) = lwMagneticField z x c ε₀ q t
  rw [(hFields (t + T)).2, (hFields t).2, show lwRetardedTime z x c (t + T) = τ t + T from hShift t,
    hZ, hE]


/-- Outside both trajectories the total detector flux has the harmonic period.
The retarded times of the two charges translate separately by that period. -/
theorem dipole_detector_flux_periodic
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q ε R : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hSpeed : |ε| * ‖d‖ * ω < c) (hExterior : |ε| * ‖d‖ < R) :
    Function.Periodic (fun s => dipoleDetectorFlux d n q ε₀ c ω ε R s) (2 * Real.pi / ω) := by
  let T := 2 * Real.pi / ω
  have hp := detector_harmonic_field_periodic d n hn q ε R hε₀ hc hω hSpeed hExterior
  have hm := detector_harmonic_field_periodic d n hn (-q) (-ε) R hε₀ hc hω
    (by simpa only [abs_neg] using hSpeed) (by simpa only [abs_neg] using hExterior)
  intro s
  change dipoleDetectorFlux d n q ε₀ c ω ε R (s + T) = _
  unfold dipoleDetectorFlux
  dsimp only
  rw [show s + T + R / c = (s + R / c) + T by ring]
  have hpE := hp.1 (s + R / c)
  have hpB := hp.2 (s + R / c)
  have hmE := hm.1 (s + R / c)
  have hmB := hm.2 (s + R / c)
  dsimp only at hpE hpB hmE hmB
  dsimp only [T]
  rw [hpE, hpB, hmE, hmB]

/-- The true finite-radius period integral converges to the coherent far-field
integral for every fixed subluminal excursion. -/
theorem dipole_detector_average_at_infinity
    (d : EuclideanSpace ℝ (Fin 3)) (q ε : ℝ) {ε₀ c ω : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) (hSpeed : |ε| * ‖d‖ * ω < c) :
    Tendsto (fun R : ℝ => dipoleDetectorAveragePower d q ε₀ c ω ε R)
      atTop (𝓝 (dipolePairAveragePower d q ε₀ c ω ε)) := by

  let μΩ : Measure DetectorSphere := (volume : Measure DetectorVector).toSphere
  let T := 2 * Real.pi / ω
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  let μ := μΩ.prod ν
  let F (R : ℝ) (p : DetectorSphere × ℝ) := dipoleDetectorFlux d p.1.val q ε₀ c ω ε R p.2
  let G (p : DetectorSphere × ℝ) := dipolePairAngularFlux d p.1.val q ε₀ c ω ε p.2
  letI : IsFiniteMeasure μΩ := inferInstanceAs (IsFiniteMeasure (volume : Measure DetectorVector).toSphere)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 T
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μΩ.prod ν))
  obtain ⟨C, -, hC⟩ := dipole_detector_flux_bound d q ε hε₀ hc hω hSpeed
  have hEventually : ∀ᶠ R : ℝ in atTop, max 1 (2 * (|ε| * ‖d‖)) ≤ R :=
    eventually_ge_atTop _
  have hMeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) μ :=
    hEventually.mono fun R hR => (hC R hR).1.aestronglyMeasurable
  have hBound : ∀ᶠ R : ℝ in atTop, ∀ᵐ p ∂μ, ‖F R p‖ ≤ C :=
    hEventually.mono fun R hR => Filter.Eventually.of_forall fun p =>
      (hC R hR).2 p.1.val (mem_sphere_zero_iff_norm.mp p.1.property) p.2
  have hLim : ∀ᵐ p ∂μ, Tendsto (fun R => F R p) atTop (𝓝 (G p)) :=
    Filter.Eventually.of_forall fun p =>
      dipole_pair_far_flux d p.1.val (mem_sphere_zero_iff_norm.mp p.1.property) q ε p.2 hε₀ hc hω hSpeed
  have hDom : Integrable (fun _ : DetectorSphere × ℝ => C) μ := integrable_const C
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ => C) hMeas hBound hDom hLim).const_mul
    (ω / (2 * Real.pi))

/-- For harmonic excursions along a unit axis, the radius limits exist for every
sufficiently small excursion and their normalized values converge to the dipole
coefficient. This is a sequential large-radius, small-excursion limit. -/
theorem dipole_detector_sequential_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    (∀ᶠ ε : ℝ in 𝓝[≠] 0,
      Tendsto (fun R : ℝ => dipoleDetectorAveragePower (A • e) q ε₀ c ω ε R / ε ^ 2)
        atTop (𝓝 (dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2))) ∧
    Tendsto (fun ε : ℝ => dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  refine ⟨?_, dipole_pair_average_axial_limit e he q A hε₀ hc hω⟩
  have hCont : Continuous (fun ε : ℝ => |ε| * ‖A • e‖ * ω) := by fun_prop
  have hSpeed : Tendsto (fun ε : ℝ => |ε| * ‖A • e‖ * ω) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using hCont.tendsto 0
  have hEvent : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| * ‖A • e‖ * ω < c :=
    (hSpeed.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hEvent] with ε hε
  exact (dipole_detector_average_at_infinity (A • e) q ε hε₀ hc hω hε).div_const (ε ^ 2)

end Coelestis.Electromagnetism
