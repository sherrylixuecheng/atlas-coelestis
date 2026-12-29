import Coelestis.Electromagnetism.LienardRadiatedFlux
import Coelestis.Electromagnetism.DipoleRadiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Leading dipole radiation from two retarded point-charge fields (EL-12)

The observation direction is measured from a fixed center, and the reception event
at radius `R` is `(R n, s + R/c)`. Each source has its own plane-wave limit of the
retarded time. The far fields of the opposite charges are added before taking
the radial Poynting flux. The period average integrates that far-field limit
over solid angle and center time before taking the small-displacement limit.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace NNReal Topology Matrix

namespace Coelestis.Electromagnetism

/-- The arrival time after subtracting the common radial flight time in direction `n`. -/
noncomputable def dipolePlaneArrival (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (c u : ℝ) : ℝ :=
  u - ⟪n, z u⟫_ℝ / c

/-- The limiting emission time for an observer sent to infinity along a ray. -/
noncomputable def dipoleFarRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (c s : ℝ) : ℝ :=
  Function.invFun (dipolePlaneArrival z n c) s

/-- The coefficient of the received inverse-distance field at fixed center time. -/
noncomputable def dipoleFarAmplitude (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (q ε₀ c s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let u := dipoleFarRetardedTime z n c s
  lienardRadiationAmplitude q ε₀ c n (deriv z u) (deriv (deriv z) u)

/-- One member of the harmonic pair. The other has the negative amplitude. -/
noncomputable def dipoleHarmonicSource (d : EuclideanSpace ℝ (Fin 3)) (ω ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  dipoleDisplacement (ε • d) ω

/-- The coherent electric field amplitude of the two opposite charges. -/
noncomputable def dipolePairFarAmplitude (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  dipoleFarAmplitude (dipoleHarmonicSource d ω ε) n q ε₀ c s +
    dipoleFarAmplitude (dipoleHarmonicSource d ω (-ε)) n (-q) ε₀ c s

/-- Radial radiation power per solid angle and per unit time at the detector. -/
noncomputable def dipolePairAngularFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : ℝ :=
  ε₀ * c * ‖dipolePairFarAmplitude d n q ε₀ c ω ε s‖ ^ 2

/-- The coefficient of the displacement amplitude in the harmonic acceleration. -/
noncomputable def dipoleHarmonicAcceleration (d : EuclideanSpace ℝ (Fin 3)) (ω s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (-(ω ^ 2) * Real.cos (ω * s)) • d

/-- The coherent far field with its common factor `ε` removed analytically, so it
extends through `ε = 0`. Each term still uses its own limiting retarded time. -/
noncomputable def dipoleNormalizedAmplitude (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  let up := dipoleFarRetardedTime zp n c s
  let um := dipoleFarRetardedTime zm n c s
  lienardRadiationAmplitude q ε₀ c n (deriv zp up) (dipoleHarmonicAcceleration d ω up) +
    lienardRadiationAmplitude q ε₀ c n (deriv zm um) (dipoleHarmonicAcceleration d ω um)

/-- The coefficient of `ε²` in the coherent far-field flux. -/
noncomputable def dipoleNormalizedFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : ℝ :=
  ε₀ * c * ‖dipoleNormalizedAmplitude d n q ε₀ c ω ε s‖ ^ 2

/-- Solid-angle integral of the received far-field flux over one center-time
period, divided by the length of the period. -/
noncomputable def dipolePairAveragePower (d : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε : ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
    dipolePairAngularFlux d p.1.val q ε₀ c ω ε p.2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi / ω))))

private abbrev DipoleVector := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev DipoleSphere := Metric.sphere (0 : DipoleVector) 1

/-- Uniform rationalization of the distance correction at a fixed-center observer. -/
theorem dipole_centered_distance_error
    (n w : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    {M R : ℝ} (hw : ‖w‖ ≤ M) (hR : M < R) :
    0 ≤ ‖R • n - w‖ - R + ⟪n, w⟫_ℝ ∧
      ‖R • n - w‖ - R + ⟪n, w⟫_ℝ ≤ M ^ 2 / (2 * (R - M)) := by
  let d := ‖R • n - w‖
  let b := ⟪n, w⟫_ℝ
  have hn₂ : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hb : b ≤ M := by
    calc
      b ≤ ‖w‖ := by simpa [b, hn] using real_inner_le_norm n w
      _ ≤ M := hw
  have hLin : R - b ≤ d := by
    have h := real_inner_le_norm n (R • n - w)
    rw [hn, one_mul, inner_sub_right, real_inner_smul_right, hn₂, mul_one] at h
    exact h
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have hSquare : d ^ 2 = R ^ 2 - 2 * R * b + ‖w‖ ^ 2 := by
    dsimp [d, b]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm w n, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hn,
      mul_one, sq_abs]
    ring
  have hProduct : (d - R + b) * (d + (R - b)) = ‖w‖ ^ 2 - b ^ 2 := by
    nlinarith only [hSquare]
  have hNonneg : 0 ≤ d - R + b := by linarith
  have hBracket : 2 * (R - M) ≤ d + (R - b) := by linarith
  have hDom : (d - R + b) * (2 * (R - M)) ≤ M ^ 2 := by
    calc
      _ ≤ (d - R + b) * (d + (R - b)) := mul_le_mul_of_nonneg_left hBracket hNonneg
      _ = ‖w‖ ^ 2 - b ^ 2 := hProduct
      _ ≤ M ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2, sq_nonneg b]
  exact ⟨hNonneg, (le_div_iff₀ (by linarith : 0 < 2 * (R - M))).mpr hDom⟩

private theorem plane_inner_lipschitz (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) {k : ℝ≥0} (hz : LipschitzWith k z)
    (u v : ℝ) : |⟪n, z u - z v⟫_ℝ| ≤ (k : ℝ) * |u - v| := by
  calc
    _ ≤ ‖z u - z v‖ := by simpa [hn] using abs_real_inner_le_norm n (z u - z v)
    _ ≤ _ := by simpa only [dist_eq_norm, Real.norm_eq_abs] using hz.dist_le_mul u v

private theorem plane_arrival_inverse_lower (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hz : LipschitzWith k z) (u v : ℝ) :
    (1 - (k : ℝ) / c) * |u - v| ≤
      |dipolePlaneArrival z n c u - dipolePlaneArrival z n c v| := by
  have hSum : u - v = (dipolePlaneArrival z n c u - dipolePlaneArrival z n c v) +
      ⟪n, z u - z v⟫_ℝ / c := by
    unfold dipolePlaneArrival
    rw [inner_sub_right]
    ring
  have hAbs := abs_add_le (dipolePlaneArrival z n c u - dipolePlaneArrival z n c v)
    (⟪n, z u - z v⟫_ℝ / c)
  rw [← hSum, abs_div, abs_of_pos hc] at hAbs
  have hLip := div_le_div_of_nonneg_right (plane_inner_lipschitz z n hn hz u v) hc.le
  calc
    _ = |u - v| - ((k : ℝ) * |u - v|) / c := by ring
    _ ≤ _ := by linarith

private theorem plane_arrival_bijective (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    Function.Bijective (dipolePlaneArrival z n c) := by
  have hSlope : 0 < 1 - (k : ℝ) / c := sub_pos.mpr ((div_lt_one hc).mpr hk)
  refine ⟨fun u v huv => ?_, fun s => ?_⟩
  · have h := plane_arrival_inverse_lower z n hn hc hz u v
    rw [huv, sub_self, abs_zero] at h
    have h0 := nonpos_of_mul_nonpos_right h hSlope
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  · let F (u : ℝ) := s + ⟪n, z u⟫_ℝ / c
    have hContract : ContractingWith (k / ⟨c, hc.le⟩) F := by
      constructor
      · change ((k : ℝ) / c) < 1
        exact (div_lt_one hc).mpr hk
      · apply LipschitzWith.of_dist_le_mul
        intro u v
        rw [Real.dist_eq, Real.dist_eq]
        change |s + ⟪n, z u⟫_ℝ / c - (s + ⟪n, z v⟫_ℝ / c)| ≤
          ((k : ℝ) / c) * |u - v|
        rw [show s + ⟪n, z u⟫_ℝ / c - (s + ⟪n, z v⟫_ℝ / c) =
          ⟪n, z u - z v⟫_ℝ / c by rw [inner_sub_right]; ring,
          abs_div, abs_of_pos hc]
        calc
          _ ≤ ((k : ℝ) * |u - v|) / c :=
            div_le_div_of_nonneg_right (plane_inner_lipschitz z n hn hz u v) hc.le
          _ = _ := by ring
    let u := hContract.fixedPoint F
    have hFix : F u = u := hContract.fixedPoint_isFixedPt
    refine ⟨u, ?_⟩
    change u - ⟪n, z u⟫_ℝ / c = s
    change s + ⟪n, z u⟫_ℝ / c = u at hFix
    linarith

/-- For a uniformly subluminal source, the limiting plane arrival equation has a
unique emission time. Bounded displacement controls its shift and the convergence
of the actual retarded time uniformly in direction and center time. -/
theorem dipole_centered_retarded_time
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) {c M : ℝ} {k : ℝ≥0} (s : ℝ)
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hBound : ∀ u : ℝ, ‖z u‖ ≤ M) :
    let u := dipoleFarRetardedTime z n c s
    dipolePlaneArrival z n c u = s ∧
      (∀ r : ℝ, dipolePlaneArrival z n c r = s → r = u) ∧
      |u - s| ≤ M / c ∧
      (∀ R > M, |lwRetardedTime z (R • n) c (s + R / c) - u| ≤
        M ^ 2 / (2 * (R - M) * (c - (k : ℝ)))) ∧
      Tendsto (fun R : ℝ => lwRetardedTime z (R • n) c (s + R / c)) atTop (𝓝 u) := by
  let u := dipoleFarRetardedTime z n c s
  let rTime (R : ℝ) := lwRetardedTime z (R • n) c (s + R / c)
  have hBij := plane_arrival_bijective z n hn hc hk hz
  have hu : dipolePlaneArrival z n c u = s := Function.rightInverse_invFun hBij.surjective s
  have hM : 0 ≤ M := (norm_nonneg (z s)).trans (hBound s)
  have hGap : 0 < c - (k : ℝ) := sub_pos.mpr hk
  have hShift : |u - s| ≤ M / c := by
    have hu' : u - s = ⟪n, z u⟫_ℝ / c := by
      change u - ⟪n, z u⟫_ℝ / c = s at hu
      linarith
    rw [hu', abs_div, abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    exact ((by simpa [hn] using abs_real_inner_le_norm n (z u)) : |⟪n, z u⟫_ℝ| ≤ ‖z u‖).trans (hBound u)
  have hEstimate (R : ℝ) (hR : M < R) :
      |rTime R - u| ≤ M ^ 2 / (2 * (R - M) * (c - (k : ℝ))) := by
    let δ := ‖R • n - z (rTime R)‖ - R + ⟪n, z (rTime R)⟫_ℝ
    have hδ : 0 ≤ δ ∧ δ ≤ M ^ 2 / (2 * (R - M)) :=
      dipole_centered_distance_error n (z (rTime R)) hn (hBound _) hR
    have hActual := lwArrivalTime_lwRetardedTime z (R • n) hc hk hz (s + R / c)
    change rTime R + ‖R • n - z (rTime R)‖ / c = s + R / c at hActual
    have hDifference : dipolePlaneArrival z n c (rTime R) - s = -δ / c := by
      unfold dipolePlaneArrival δ
      linear_combination hActual
    have hLower := plane_arrival_inverse_lower z n hn hc hz (rTime R) u
    rw [hu, hDifference, abs_div, abs_neg, abs_of_nonneg hδ.1, abs_of_pos hc] at hLower
    have hScale : ((1 - (k : ℝ) / c) * |rTime R - u|) * c =
        (c - (k : ℝ)) * |rTime R - u| := by field_simp [hc.ne'] <;> ring
    have hProduct := mul_le_mul_of_nonneg_right hLower hc.le
    rw [hScale, div_mul_cancel₀ _ hc.ne'] at hProduct
    calc
      _ ≤ (M ^ 2 / (2 * (R - M))) / (c - (k : ℝ)) :=
        (le_div_iff₀ hGap).mpr (by simpa only [mul_comm] using hProduct.trans hδ.2)
      _ = _ := div_div _ _ _
  refine ⟨hu, fun r hr => hBij.injective (hr.trans hu.symm), hShift, hEstimate, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hSub : Tendsto (fun R : ℝ => R - M) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-M) tendsto_id
  have hInv : Tendsto (fun R : ℝ => (R - M)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hSub
  have hLim : Tendsto (fun R : ℝ => (M ^ 2 / (2 * (c - (k : ℝ)))) * (R - M)⁻¹) atTop
      (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using hInv.const_mul (M ^ 2 / (2 * (c - (k : ℝ))))
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ hLim
  filter_upwards [eventually_gt_atTop M] with R hR
  rw [Real.dist_eq]
  calc
    _ ≤ M ^ 2 / (2 * (R - M) * (c - (k : ℝ))) := hEstimate R hR
    _ = _ := by field_simp [(sub_pos.mpr hR).ne', hGap.ne'] <;> ring

private theorem dipole_cross_continuous :
    Continuous (fun p : DipoleVector × DipoleVector => lwCross p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have h₁ (j : Fin 3) : Continuous (fun p : DipoleVector × DipoleVector => p.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_fst
  have h₂ (j : Fin 3) : Continuous (fun p : DipoleVector × DipoleVector => p.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

set_option maxHeartbeats 500000 in
private theorem dipole_cross_tendsto {ι : Type*} {l : Filter ι}
    {u v : ι → DipoleVector} {a b : DipoleVector}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => lwCross (u i) (v i)) l (𝓝 (lwCross a b)) := by
  have hPair : Tendsto (fun i => (u i, v i)) l (𝓝 (a, b)) := hu.prodMk_nhds hv
  change Tendsto ((fun p : DipoleVector × DipoleVector => lwCross p.1 p.2) ∘
    (fun i => (u i, v i))) l (𝓝 (lwCross a b))
  exact (dipole_cross_continuous.tendsto (a, b)).comp hPair

private theorem dipole_cross_smul_right (n a : DipoleVector) (r : ℝ) :
    lwCross n (r • a) = r • lwCross n a := by
  change WithLp.toLp 2 (crossProduct n.ofLp (r • a.ofLp)) = _
  rw [map_smul]
  rfl

private theorem dipole_cross_add_right (n a b : DipoleVector) :
    lwCross n (a + b) = lwCross n a + lwCross n b := by
  change WithLp.toLp 2 (crossProduct n.ofLp (a.ofLp + b.ofLp)) = _
  rw [map_add]
  rfl

private theorem dipole_kappa_pos {c : ℝ} (hc : 0 < c) {n v : DipoleVector}
    (hn : ‖n‖ = 1) (hv : ‖v‖ < c) : 0 < lienardAngularKappa c n v := by
  have h : ⟪n, v⟫_ℝ ≤ ‖v‖ := by simpa [hn] using real_inner_le_norm n v
  exact sub_pos.mpr ((div_lt_one hc).mpr (h.trans_lt hv))

private theorem dipole_amp_tendsto {ι : Type*} {l : Filter ι} (q ε₀ c : ℝ)
    {ns vs as : ι → DipoleVector} {n v a : DipoleVector}
    (hκ : lienardAngularKappa c n v ≠ 0) (hc : c ≠ 0) (hε₀ : ε₀ ≠ 0)
    (hn : Tendsto ns l (𝓝 n)) (hv : Tendsto vs l (𝓝 v)) (ha : Tendsto as l (𝓝 a)) :
    Tendsto (fun t => lienardRadiationAmplitude q ε₀ c (ns t) (vs t) (as t)) l
      (𝓝 (lienardRadiationAmplitude q ε₀ c n v a)) := by
  have hK : Tendsto (fun t => lienardAngularKappa c (ns t) (vs t)) l
      (𝓝 (lienardAngularKappa c n v)) :=
    tendsto_const_nhds.sub ((hn.inner hv).div_const c)
  have hne : 4 * Real.pi * ε₀ * c ^ 2 * lienardAngularKappa c n v ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hε₀)
      (pow_ne_zero _ hc)) (pow_ne_zero _ hκ)
  have hCoeff := (tendsto_const_nhds (x := q)).div
    ((tendsto_const_nhds (x := 4 * Real.pi * ε₀ * c ^ 2)).mul (hK.pow 3)) hne
  exact hCoeff.smul (dipole_cross_tendsto hn (dipole_cross_tendsto
    (hn.sub (hv.const_smul c⁻¹)) ha))

/-- The actual fields on a fixed-center observation ray, scaled by radius, tend to
the acceleration amplitude evaluated at this source's limiting retarded time. -/
theorem dipole_centered_far_fields
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) {c ε₀ M : ℝ} {k : ℝ≥0} (q s : ℝ)
    (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hSmooth : ContDiff ℝ 2 z)
    (hBound : ∀ u : ℝ, ‖z u‖ ≤ M) :
    let amp := dipoleFarAmplitude z n q ε₀ c s
    Tendsto (fun R : ℝ => R • lwElectricField z (R • n) c ε₀ q (s + R / c))
      atTop (𝓝 amp) ∧
    Tendsto (fun R : ℝ => R • lwMagneticField z (R • n) c ε₀ q (s + R / c))
      atTop (𝓝 (c⁻¹ • lwCross n amp)) := by
  let u := dipoleFarRetardedTime z n c s
  let τ (R : ℝ) := lwRetardedTime z (R • n) c (s + R / c)
  let w (R : ℝ) := R • n - z (τ R)
  let r (R : ℝ) := ‖w R‖
  let p (R : ℝ) := R⁻¹ • w R
  let η (R : ℝ) := ‖p R‖⁻¹ • p R
  let L (R : ℝ) := ‖p R‖⁻¹
  let V (R : ℝ) := deriv z (τ R)
  let A (R : ℝ) := deriv (deriv z) (τ R)
  let v := deriv z u
  let a := deriv (deriv z) u
  let C := q / (4 * Real.pi * ε₀)
  let vel (n₀ v₀ : DipoleVector) :=
    (C * (1 - ‖v₀‖ ^ 2 / c ^ 2) / lienardAngularKappa c n₀ v₀ ^ 3) • (n₀ - c⁻¹ • v₀)
  have hM : 0 ≤ M := (norm_nonneg (z s)).trans (hBound s)
  have ht : Tendsto τ atTop (𝓝 u) := (dipole_centered_retarded_time z n hn s hc hk hz hBound).2.2.2.2
  have hZ : Tendsto (fun R => z (τ R)) atTop (𝓝 (z u)) :=
    hSmooth.continuous.continuousAt.tendsto.comp ht
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hP : Tendsto p atTop (𝓝 n) := by
    have h := (tendsto_const_nhds (x := n)).sub (hInv.smul hZ)
    have h' : Tendsto (fun R => n - R⁻¹ • z (τ R)) atTop (𝓝 n) := by
      simpa only [zero_smul, sub_zero] using h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change n - R⁻¹ • z (τ R) = R⁻¹ • (R • n - z (τ R))
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hPNorm : Tendsto (fun R => ‖p R‖) atTop (𝓝 (1 : ℝ)) := by simpa only [hn] using hP.norm
  have hLS : Tendsto L atTop (𝓝 (1 : ℝ)) := by
    simpa only [L, inv_one] using hPNorm.inv₀ one_ne_zero
  have hEtaS : Tendsto η atTop (𝓝 n) := by
    simpa only [one_smul] using hLS.smul hP
  have hDSmooth : ContDiff ℝ 1 (deriv z) := hSmooth.deriv'
  have hASmooth : ContDiff ℝ 0 (deriv (deriv z)) := hDSmooth.deriv'
  have hVS : Tendsto V atTop (𝓝 v) := hDSmooth.continuous.continuousAt.tendsto.comp ht
  have hAS : Tendsto A atTop (𝓝 a) := hASmooth.continuous.continuousAt.tendsto.comp ht
  have hv : ‖v‖ < c := (norm_deriv_le_of_lipschitz hz).trans_lt hk
  have hK : 0 < lienardAngularKappa c n v := dipole_kappa_pos hc hn hv
  have hKS : Tendsto (fun R => lienardAngularKappa c (η R) (V R)) atTop
      (𝓝 (lienardAngularKappa c n v)) :=
    tendsto_const_nhds.sub ((hEtaS.inner hVS).div_const c)
  have hVel : Tendsto (fun R => vel (η R) (V R)) atTop (𝓝 (vel n v)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ((hVS.norm.pow 2).div_const (c ^ 2)))).div
      (hKS.pow 3) (pow_ne_zero _ hK.ne')).smul (hEtaS.sub (hVS.const_smul c⁻¹))
  have hAmp := dipole_amp_tendsto q ε₀ c hK.ne' hc.ne' hε₀.ne' hEtaS hVS hAS
  have hTotal : Tendsto (fun R =>
      (L R ^ 2 * R⁻¹) • vel (η R) (V R) +
        L R • lienardRadiationAmplitude q ε₀ c (η R) (V R) (A R))
      atTop (𝓝 (dipoleFarAmplitude z n q ε₀ c s)) := by
    change Tendsto _ atTop (𝓝 (lienardRadiationAmplitude q ε₀ c n v a))
    simpa only [mul_zero, zero_smul, one_smul, zero_add] using
      ((((hLS.pow 2).mul hInv).smul hVel).add (hLS.smul hAmp))
  have hFields (R : ℝ) (hR : M < R) :
      R • lwElectricField z (R • n) c ε₀ q (s + R / c) =
        (L R ^ 2 * R⁻¹) • vel (η R) (V R) +
          L R • lienardRadiationAmplitude q ε₀ c (η R) (V R) (A R) ∧
      lwMagneticField z (R • n) c ε₀ q (s + R / c) =
        c⁻¹ • lwCross (η R) (lwElectricField z (R • n) c ε₀ q (s + R / c)) := by
    have hR₀ := hM.trans_lt hR
    have hr : 0 < r R := by
      apply norm_pos_iff.mpr
      intro heq
      have hzEq : R • n = z (τ R) := sub_eq_zero.mp heq
      have hzNorm := hBound (τ R)
      rw [← hzEq, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀, hn, mul_one] at hzNorm
      exact (not_le_of_gt hR) hzNorm
    have hNormP : ‖p R‖ = R⁻¹ * r R := by
      simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₀), r]
    have hL : L R = R / r R := by
      change ‖p R‖⁻¹ = _
      rw [hNormP]
      field_simp [hR₀.ne', hr.ne'] <;> ring
    have hEta : η R = (r R)⁻¹ • w R := by
      change L R • (R⁻¹ • w R) = _
      rw [smul_smul, hL]
      congr 1
      field_simp [hR₀.ne', hr.ne'] <;> ring
    have hOutside : R • n ≠ z (τ R) := fun h => (norm_pos_iff.mp hr) (sub_eq_zero.mpr h)
    have hF := lw_electric_magnetic_fields z (R • n) q hc hε₀ hk hz
      (hSmooth.differentiable (by norm_num)) (hDSmooth.differentiable (by norm_num) _) hOutside
    dsimp only at hF
    change _ = (C * (1 - ‖V R‖ ^ 2 / c ^ 2) /
        (lienardAngularKappa c ((r R)⁻¹ • w R) (V R) ^ 3 * r R ^ 2)) •
          ((r R)⁻¹ • w R - c⁻¹ • V R) +
        (C / (c ^ 2 * lienardAngularKappa c ((r R)⁻¹ • w R) (V R) ^ 3 * r R)) •
          lwCross ((r R)⁻¹ • w R) (lwCross ((r R)⁻¹ • w R - c⁻¹ • V R) (A R)) ∧
      _ = c⁻¹ • lwCross ((r R)⁻¹ • w R) _ at hF
    rw [← hEta] at hF
    refine ⟨?_, hF.2⟩
    let κ := lienardAngularKappa c (η R) (V R)
    have hη : ‖η R‖ = 1 := by
      rw [hEta, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    have hκ : 0 < κ :=
      dipole_kappa_pos hc hη ((norm_deriv_le_of_lipschitz hz).trans_lt hk)
    rw [hF.1, smul_add, smul_smul, smul_smul, hL]
    simp only [vel, lienardRadiationAmplitude, smul_smul]
    congr 1 <;> congr 1 <;> dsimp only [C, κ] <;>
      field_simp [Real.pi_ne_zero, hε₀.ne', hc.ne', hR₀.ne', hr.ne', hκ.ne'] <;> ring
  have hE : Tendsto (fun R : ℝ => R • lwElectricField z (R • n) c ε₀ q (s + R / c))
      atTop (𝓝 (dipoleFarAmplitude z n q ε₀ c s)) :=
    hTotal.congr' (by filter_upwards [eventually_gt_atTop M] with R hR; exact (hFields R hR).1.symm)
  refine ⟨hE, ?_⟩
  have hB := (dipole_cross_tendsto hEtaS hE).const_smul c⁻¹
  apply hB.congr'
  filter_upwards [eventually_gt_atTop M] with R hR
  change c⁻¹ • lwCross (η R) (R • lwElectricField z (R • n) c ε₀ q (s + R / c)) =
    R • lwMagneticField z (R • n) c ε₀ q (s + R / c)
  rw [(hFields R hR).2, dipole_cross_smul_right, smul_smul, smul_smul, mul_comm]

private theorem harmonic_source_contDiff (d : DipoleVector) (ω ε : ℝ) :
    ContDiff ℝ 2 (dipoleHarmonicSource d ω ε) := by
  unfold dipoleHarmonicSource dipoleDisplacement
  fun_prop

private theorem harmonic_source_bound (d : DipoleVector) (ω ε t : ℝ) :
    ‖dipoleHarmonicSource d ω ε t‖ ≤ |ε| * ‖d‖ := by
  simp only [dipoleHarmonicSource, dipoleDisplacement, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private theorem harmonic_source_lipschitz (d : DipoleVector) (ω ε : ℝ) (hω : 0 ≤ ω) :
    LipschitzWith ⟨|ε| * ‖d‖ * ω, by positivity⟩ (dipoleHarmonicSource d ω ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dipoleHarmonicSource, dipoleDisplacement, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs, Real.dist_eq, NNReal.coe_mk]
  have h := Real.lipschitzWith_cos.dist_le_mul (ω * u) (ω * v)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_nonneg hω] at h
  calc
    _ ≤ (ω * |u - v|) * (|ε| * ‖d‖) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = (|ε| * ‖d‖ * ω) * |u - v|
      ring

private theorem dipole_triple (n d a : DipoleVector) :
    lwCross n (lwCross d a) = ⟪n, a⟫_ℝ • d - ⟪n, d⟫_ℝ • a := by
  have hDot (u v : DipoleVector) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hDot, hDot, dotProduct_comm n.ofLp d.ofLp]
  change WithLp.toLp 2 (n.ofLp ⨯₃ (d.ofLp ⨯₃ a.ofLp)) = _
  rw [cross_cross_eq_smul_sub_smul']
  rfl

private theorem dipole_amplitude_transverse (q ε₀ c : ℝ) (n v a : DipoleVector) :
    ⟪n, lienardRadiationAmplitude q ε₀ c n v a⟫_ℝ = 0 := by
  rw [lienardRadiationAmplitude, dipole_triple, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem dipole_poynting_scaled (ε₀ c r : ℝ) (E B : DipoleVector) :
    poyntingVector ε₀ c (r • E) (r • B) = r ^ 2 • poyntingVector ε₀ c E B := by
  change (ε₀ * c ^ 2) • lwCross (r • E) (r • B) = r ^ 2 • ((ε₀ * c ^ 2) • lwCross E B)
  have hLeft : lwCross (r • E) B = r • lwCross E B := by
    change WithLp.toLp 2 (crossProduct (r • E.ofLp) B.ofLp) = _
    rw [map_smul]
    rfl
  rw [dipole_cross_smul_right, hLeft, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The actual opposite-charge fields are added before forming the Poynting vector. -/
theorem dipole_pair_far_flux
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q ε s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hSpeed : |ε| * ‖d‖ * ω < c) :
    let zp := dipoleHarmonicSource d ω ε
    let zm := dipoleHarmonicSource d ω (-ε)
    Tendsto (fun R : ℝ =>
      let E := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
        lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
      let B := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
        lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
      R ^ 2 * ⟪poyntingVector ε₀ c E B, n⟫_ℝ) atTop
      (𝓝 (dipolePairAngularFlux d n q ε₀ c ω ε s)) := by
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  let k : ℝ≥0 := ⟨|ε| * ‖d‖ * ω, by positivity⟩
  let Ap := dipoleFarAmplitude zp n q ε₀ c s
  let Am := dipoleFarAmplitude zm n (-q) ε₀ c s
  let A := Ap + Am
  have hp := dipole_centered_far_fields zp n hn (k := k) q s hc hε₀ hSpeed
    (harmonic_source_lipschitz d ω ε hω.le) (harmonic_source_contDiff d ω ε)
    (harmonic_source_bound d ω ε)
  have hkm : LipschitzWith k zm := by
    simpa only [abs_neg] using harmonic_source_lipschitz d ω (-ε) hω.le
  have hm := dipole_centered_far_fields zm n hn (k := k) (-q) s hc hε₀ hSpeed
    hkm (harmonic_source_contDiff d ω (-ε)) (harmonic_source_bound d ω (-ε))
  let E (R : ℝ) := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
    lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
  let B (R : ℝ) := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
    lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
  have hE : Tendsto (fun R => R • E R) atTop (𝓝 A) := by
    simpa only [E, smul_add] using hp.1.add hm.1
  have hB : Tendsto (fun R => R • B R) atTop (𝓝 (c⁻¹ • lwCross n A)) := by
    simpa only [A, B, smul_add, dipole_cross_add_right] using hp.2.add hm.2
  have hS : Tendsto (fun R => poyntingVector ε₀ c (R • E R) (R • B R)) atTop
      (𝓝 (poyntingVector ε₀ c A (c⁻¹ • lwCross n A))) :=
    (dipole_cross_tendsto hE hB).const_smul (ε₀ * c ^ 2)
  have hPerp : ⟪n, A⟫_ℝ = 0 := by
    dsimp only [A, Ap, Am, dipoleFarAmplitude]
    simp only [inner_add_right, dipole_amplitude_transverse, add_zero]
  have hFlux := hS.inner (𝕜 := ℝ) (tendsto_const_nhds (x := n))
  change Tendsto (fun R => R ^ 2 * ⟪poyntingVector ε₀ c (E R) (B R), n⟫_ℝ)
    atTop (𝓝 (ε₀ * c * ‖A‖ ^ 2))
  have hBForm : c⁻¹ • lwCross n A = radiationMagneticField c n A := by
    rw [← one_div]
    rfl
  rw [hBForm, poyntingVector_radiation hc.ne' hPerp] at hFlux
  simpa only [dipole_poynting_scaled, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one] using hFlux

private theorem harmonic_source_deriv (d : DipoleVector) (ω ε s : ℝ) :
    deriv (dipoleHarmonicSource d ω ε) s = (-Real.sin (ω * s) * ω) • (ε • d) := by
  exact ((((hasDerivAt_id s).const_mul ω).cos).smul_const (ε • d)).deriv.trans
    (by simp only [mul_one, id_eq])

private theorem harmonic_source_accel (d : DipoleVector) (ω ε s : ℝ) :
    deriv (deriv (dipoleHarmonicSource d ω ε)) s =
      ε • dipoleHarmonicAcceleration d ω s := by
  unfold dipoleHarmonicSource
  rw [dipoleDisplacement_deriv_deriv, dipoleDisplacement, dipoleHarmonicAcceleration]
  simp only [smul_smul]
  congr 1
  ring

private theorem dipole_amp_smul (q ε₀ c r : ℝ) (n v a : DipoleVector) :
    lienardRadiationAmplitude q ε₀ c n v (r • a) =
      r • lienardRadiationAmplitude q ε₀ c n v a := by
  simp only [lienardRadiationAmplitude, dipole_cross_smul_right, smul_smul]
  rw [mul_comm]

private theorem dipole_amp_charge_neg (q ε₀ c : ℝ) (n v a : DipoleVector) :
    lienardRadiationAmplitude (-q) ε₀ c n v a =
      -lienardRadiationAmplitude q ε₀ c n v a := by
  simp only [lienardRadiationAmplitude, neg_div, neg_smul]

private theorem dipole_pair_amp_factor (d n : DipoleVector) (q ε₀ c ω ε s : ℝ) :
    dipolePairFarAmplitude d n q ε₀ c ω ε s =
      ε • dipoleNormalizedAmplitude d n q ε₀ c ω ε s := by
  simp only [dipolePairFarAmplitude, dipoleFarAmplitude, dipoleNormalizedAmplitude,
    harmonic_source_accel, dipole_amp_smul, dipole_amp_charge_neg, smul_add]
  simp only [neg_smul, smul_neg, neg_neg]

/-- Exact factorization, including zero amplitude. The signs of charge and
acceleration both reverse in the second summand, so the leading fields add. -/
theorem dipole_pair_flux_factorization
    (d n : EuclideanSpace ℝ (Fin 3)) (q ε₀ c ω ε s : ℝ) :
    dipolePairAngularFlux d n q ε₀ c ω ε s =
      ε ^ 2 * dipoleNormalizedFlux d n q ε₀ c ω ε s := by
  rw [dipolePairAngularFlux, dipole_pair_amp_factor, dipoleNormalizedFlux, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem harmonic_eventually_slow (d : DipoleVector) {c ω : ℝ} (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝 0, |ε| * ‖d‖ * ω < c / 2 := by
  have hCont : Continuous (fun ε : ℝ => |ε| * ‖d‖ * ω) := by fun_prop
  have hLim : Tendsto (fun ε : ℝ => |ε| * ‖d‖ * ω) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero, zero_mul] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  exact hLim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 2))

private theorem harmonic_far_time_limit (d n : DipoleVector) (hn : ‖n‖ = 1)
    {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (s : ℝ) :
    Tendsto (fun ε : ℝ => dipoleFarRetardedTime (dipoleHarmonicSource d ω ε) n c s)
      (𝓝 0) (𝓝 s) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hCont : Continuous (fun ε : ℝ => |ε| * ‖d‖ / c) := by fun_prop
  have hLim : Tendsto (fun ε : ℝ => |ε| * ‖d‖ / c) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero, zero_mul, zero_div] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ hLim
  filter_upwards [harmonic_eventually_slow d (ω := ω) hc] with ε hSmall
  have hSpeed : |ε| * ‖d‖ * ω < c := hSmall.trans (by linarith)
  rw [Real.dist_eq]
  let k : ℝ≥0 := ⟨|ε| * ‖d‖ * ω, by positivity⟩
  exact (dipole_centered_retarded_time (dipoleHarmonicSource d ω ε) n hn (k := k) s hc hSpeed
    (harmonic_source_lipschitz d ω ε hω.le) (harmonic_source_bound d ω ε)).2.2.1

private theorem harmonic_rest_flux (d n : DipoleVector) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hc : 0 < c) :
    ε₀ * c * ‖lienardRadiationAmplitude q ε₀ c n 0 (dipoleHarmonicAcceleration d ω s) +
      lienardRadiationAmplitude q ε₀ c n 0 (dipoleHarmonicAcceleration d ω s)‖ ^ 2 =
    dipoleFlux q ε₀ c 1 n (2 • d) ω s := by
  have hK : lienardAngularKappa c n 0 = 1 := by simp [lienardAngularKappa]
  have hTwo : (2 : ℕ) • d = (2 : ℝ) • d := (two_nsmul d).trans (two_smul ℝ d).symm
  have hH : deriv (deriv (dipoleDisplacement (2 • d) ω)) s =
      (2 : ℝ) • dipoleHarmonicAcceleration d ω s := by
    rw [hTwo]
    exact harmonic_source_accel d ω 2 s
  have hL : larmorField q ε₀ c 1 n (deriv (deriv (dipoleDisplacement (2 • d) ω)) s) =
      lienardRadiationAmplitude q ε₀ c n 0 (dipoleHarmonicAcceleration d ω s) +
      lienardRadiationAmplitude q ε₀ c n 0 (dipoleHarmonicAcceleration d ω s) := by
    rw [hH, ← two_smul ℝ]
    have hEq (a : DipoleVector) :
        larmorField q ε₀ c 1 n a = lienardRadiationAmplitude q ε₀ c n 0 a := by
      simp only [larmorField, lienardRadiationAmplitude, mul_one, hK, one_pow, smul_zero,
        sub_zero, lwCross]
    rw [hEq, dipole_amp_smul]
  rw [dipoleFlux, larmorFlux, hL, poyntingVector_radiation hc.ne']
  · simp [real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  · simp only [inner_add_right, dipole_amplitude_transverse, add_zero]

/-- The small-displacement angular limit at fixed center time. The equivalent
electric dipole has moment coefficient `q • (2 • d)`. -/
theorem dipole_pair_normalized_angular_limit
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipoleNormalizedFlux d n q ε₀ c ω ε s)
      (𝓝 0) (𝓝 (dipoleFlux q ε₀ c 1 n (2 • d) ω s)) := by
  let u (ε : ℝ) := dipoleFarRetardedTime (dipoleHarmonicSource d ω ε) n c s
  let V (ε : ℝ) := deriv (dipoleHarmonicSource d ω ε) (u ε)
  let A (ε : ℝ) := dipoleHarmonicAcceleration d ω (u ε)
  let F (ε : ℝ) := lienardRadiationAmplitude q ε₀ c n (V ε) (A ε)
  have hU : Tendsto u (𝓝 0) (𝓝 s) := harmonic_far_time_limit d n hn hc hω s
  have hVel : Tendsto V (𝓝 0) (𝓝 (0 : DipoleVector)) := by
    have hSin := (((Real.continuous_sin.tendsto (ω * s)).comp (hU.const_mul ω)).neg).mul_const ω
    have hId : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
    have hDis := hId.smul (tendsto_const_nhds (x := d))
    simpa only [V, harmonic_source_deriv, zero_smul, smul_zero, Function.comp_apply] using hSin.smul hDis
  have hA : Tendsto A (𝓝 0) (𝓝 (dipoleHarmonicAcceleration d ω s)) := by
    have hCont : Continuous (dipoleHarmonicAcceleration d ω) := by
      unfold dipoleHarmonicAcceleration
      fun_prop
    exact hCont.continuousAt.tendsto.comp hU
  have hK : lienardAngularKappa c n 0 ≠ 0 := by simp [lienardAngularKappa]
  have hF : Tendsto F (𝓝 0) (𝓝 (lienardRadiationAmplitude q ε₀ c n 0
      (dipoleHarmonicAcceleration d ω s))) :=
    dipole_amp_tendsto q ε₀ c hK hc.ne' hε₀.ne' tendsto_const_nhds hVel hA
  have hNeg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hTotal := hF.add (hF.comp hNeg)
  have hFlux := (hTotal.norm.pow 2).const_mul (ε₀ * c)
  exact (harmonic_rest_flux d n hn q s hc) ▸ hFlux

private theorem dipole_sphere_norm (n : DipoleSphere) : ‖n.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private theorem far_time_continuous (z : ℝ → DipoleVector) {c M : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hBound : ∀ t : ℝ, ‖z t‖ ≤ M) :
    Continuous (fun p : DipoleSphere × ℝ => dipoleFarRetardedTime z p.1.val c p.2) := by
  have hM : 0 ≤ M := (norm_nonneg (z 0)).trans (hBound 0)
  have hSlope : 0 < 1 - (k : ℝ) / c := sub_pos.mpr ((div_lt_one hc).mpr hk)
  let K : ℝ≥0 := ⟨(1 + M / c) / (1 - (k : ℝ) / c), by positivity⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro p p'
  let u := dipoleFarRetardedTime z p.1.val c p.2
  let u' := dipoleFarRetardedTime z p'.1.val c p'.2
  have hu : dipolePlaneArrival z p.1.val c u = p.2 :=
    Function.rightInverse_invFun (plane_arrival_bijective z p.1.val (dipole_sphere_norm p.1) hc hk hz).surjective _
  have hu' : dipolePlaneArrival z p'.1.val c u' = p'.2 :=
    Function.rightInverse_invFun (plane_arrival_bijective z p'.1.val (dipole_sphere_norm p'.1) hc hk hz).surjective _
  have hDiff : p.2 - dipolePlaneArrival z p.1.val c u' =
      (p.2 - p'.2) + ⟪p.1.val - p'.1.val, z u'⟫_ℝ / c := by
    unfold dipolePlaneArrival at hu' ⊢
    rw [inner_sub_left, sub_div]
    linarith
  have hLower := plane_arrival_inverse_lower z p.1.val (dipole_sphere_norm p.1) hc hz u u'
  rw [hu, hDiff] at hLower
  have hInner : |⟪p.1.val - p'.1.val, z u'⟫_ℝ| ≤ ‖p.1.val - p'.1.val‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound u') (norm_nonneg _))
  have hNorm : ‖p.1.val - p'.1.val‖ ≤ dist p p' := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hTime : |p.2 - p'.2| ≤ dist p p' := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  have hDiv : |⟪p.1.val - p'.1.val, z u'⟫_ℝ / c| ≤ (M / c) * dist p p' := by
    rw [abs_div, abs_of_pos hc]
    calc
      _ ≤ (‖p.1.val - p'.1.val‖ * M) / c := div_le_div_of_nonneg_right hInner hc.le
      _ ≤ (dist p p' * M) / c :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNorm hM) hc.le
      _ = _ := by ring
  have hSum := (abs_add_le (p.2 - p'.2) (⟪p.1.val - p'.1.val, z u'⟫_ℝ / c)).trans
    (add_le_add hTime hDiv)
  change dist u u' ≤ ((K : ℝ) * dist p p')
  rw [Real.dist_eq]
  calc
    _ ≤ _ := (le_div_iff₀ hSlope).mpr (by simpa only [mul_comm] using hLower)
    _ ≤ (dist p p' + M / c * dist p p') / (1 - (k : ℝ) / c) :=
      div_le_div_of_nonneg_right hSum hSlope.le
    _ = _ := by
      change _ = ((1 + M / c) / (1 - (k : ℝ) / c)) * dist p p'
      ring

private theorem harmonic_normalized_continuous (d : DipoleVector) (q ε : ℝ)
    {ε₀ c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (hε₀ : 0 < ε₀)
    (hSpeed : |ε| * ‖d‖ * ω < c) :
    Continuous (fun p : DipoleSphere × ℝ => dipoleNormalizedFlux d p.1.val q ε₀ c ω ε p.2) := by
  have hN : Continuous (fun p : DipoleSphere × ℝ => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hF (e : ℝ) (he : |e| * ‖d‖ * ω < c) :
      Continuous (fun p : DipoleSphere × ℝ =>
        let z := dipoleHarmonicSource d ω e
        let u := dipoleFarRetardedTime z p.1.val c p.2
        lienardRadiationAmplitude q ε₀ c p.1.val (deriv z u) (dipoleHarmonicAcceleration d ω u)) := by
    let k : ℝ≥0 := ⟨|e| * ‖d‖ * ω, by positivity⟩
    have hU := far_time_continuous (dipoleHarmonicSource d ω e) (k := k) hc he
      (harmonic_source_lipschitz d ω e hω.le) (harmonic_source_bound d ω e)
    have hD : Continuous (deriv (dipoleHarmonicSource d ω e)) := by
      have hEq : deriv (dipoleHarmonicSource d ω e) =
          fun t => (-Real.sin (ω * t) * ω) • (e • d) := funext (harmonic_source_deriv d ω e)
      rw [hEq]
      fun_prop
    have hA : Continuous (dipoleHarmonicAcceleration d ω) := by
      unfold dipoleHarmonicAcceleration
      fun_prop
    apply continuous_iff_continuousAt.mpr
    intro p
    apply dipole_amp_tendsto q ε₀ c _ hc.ne' hε₀.ne'
      hN.continuousAt.tendsto (hD.comp hU).continuousAt.tendsto (hA.comp hU).continuousAt.tendsto
    exact (dipole_kappa_pos hc (dipole_sphere_norm p.1)
      ((norm_deriv_le_of_lipschitz (harmonic_source_lipschitz d ω e hω.le)).trans_lt he)).ne'
  exact (continuous_const.mul (((hF ε hSpeed).add
    (hF (-ε) (by simpa only [abs_neg] using hSpeed))).norm.pow 2))

private theorem dipole_triple_bound (n u a : DipoleVector) (hn : ‖n‖ = 1) :
    ‖lwCross n (lwCross u a)‖ ≤ 2 * ‖u‖ * ‖a‖ := by
  rw [dipole_triple]
  calc
    _ ≤ ‖⟪n, a⟫_ℝ • u‖ + ‖⟪n, u⟫_ℝ • a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖u‖ + ‖u‖ * ‖a‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by simpa [hn] using abs_real_inner_le_norm n a) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by simpa [hn] using abs_real_inner_le_norm n u) (norm_nonneg _))
    _ = _ := by ring

private theorem harmonic_normalized_bound (d n : DipoleVector) (hn : ‖n‖ = 1)
    (q ε s : ℝ) {ε₀ c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (hε₀ : 0 < ε₀)
    (hSmall : |ε| * ‖d‖ * ω < c / 2) :
    ‖dipoleNormalizedFlux d n q ε₀ c ω ε s‖ ≤
      ε₀ * c * (48 * (|q| / (4 * Real.pi * ε₀ * c ^ 2)) * (ω ^ 2 * ‖d‖)) ^ 2 := by
  let C := |q| / (4 * Real.pi * ε₀ * c ^ 2)
  let A := ω ^ 2 * ‖d‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCoeff : 0 < 4 * Real.pi * ε₀ * c ^ 2 := by positivity
  have hOne (e : ℝ) (he : |e| * ‖d‖ * ω < c / 2) :
      let z := dipoleHarmonicSource d ω e
      let u := dipoleFarRetardedTime z n c s
      ‖lienardRadiationAmplitude q ε₀ c n (deriv z u) (dipoleHarmonicAcceleration d ω u)‖ ≤
        24 * C * A := by
    dsimp only
    let z := dipoleHarmonicSource d ω e
    let u := dipoleFarRetardedTime z n c s
    let v := deriv z u
    let a := dipoleHarmonicAcceleration d ω u
    let κ := lienardAngularKappa c n v
    change ‖lienardRadiationAmplitude q ε₀ c n v a‖ ≤ _
    have hv : ‖v‖ < c / 2 :=
      (norm_deriv_le_of_lipschitz (harmonic_source_lipschitz d ω e hω.le)).trans_lt he
    have hκ : 1 / 2 ≤ κ := by
      have hInner : ⟪n, v⟫_ℝ ≤ ‖v‖ := by simpa [hn] using real_inner_le_norm n v
      have hHalf : ⟪n, v⟫_ℝ / c ≤ 1 / 2 := (div_le_iff₀ hc).mpr (by linarith)
      change 1 / 2 ≤ 1 - ⟪n, v⟫_ℝ / c
      linarith
    have hκpos : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
    have hD : ‖n - c⁻¹ • v‖ ≤ 3 / 2 := by
      have h := norm_sub_le n (c⁻¹ • v)
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at h
      have hv' : c⁻¹ * ‖v‖ ≤ 1 / 2 := by
        rw [← div_eq_inv_mul]
        exact (div_le_iff₀ hc).mpr (by linarith)
      linarith
    have ha : ‖a‖ ≤ A := by
      dsimp [a, A, dipoleHarmonicAcceleration]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)) (norm_nonneg _)
    have hInv : (κ ^ 3)⁻¹ ≤ 8 := by
      have hκcube := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hκ 3
      calc
        _ ≤ ((1 / 2 : ℝ) ^ 3)⁻¹ :=
          (inv_le_inv₀ (pow_pos hκpos 3) (by norm_num)).mpr hκcube
        _ = _ := by norm_num
    have hCross : ‖lwCross n (lwCross (n - c⁻¹ • v) a)‖ ≤ 3 * A := by
      calc
        _ ≤ 2 * ‖n - c⁻¹ • v‖ * ‖a‖ := dipole_triple_bound n _ _ hn
        _ ≤ 2 * (3 / 2) * A := by gcongr
        _ = 3 * A := by ring
    rw [lienardRadiationAmplitude, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hCoeff (pow_pos hκpos 3))]
    change |q| / (4 * Real.pi * ε₀ * c ^ 2 * κ ^ 3) *
      ‖lwCross n (lwCross (n - c⁻¹ • v) a)‖ ≤ _
    rw [← div_div, div_eq_mul_inv C]
    calc
      _ ≤ (C * 8) * (3 * A) := by gcongr
      _ = _ := by ring
  have hp := hOne ε hSmall
  have hm := hOne (-ε) (by simpa only [abs_neg] using hSmall)
  have hTotal : ‖dipoleNormalizedAmplitude d n q ε₀ c ω ε s‖ ≤ 48 * C * A := by
    unfold dipoleNormalizedAmplitude
    dsimp only
    exact (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold dipoleNormalizedFlux; positivity),
    dipoleNormalizedFlux]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hTotal 2) (by positivity)

private theorem normalized_flux_zero (d n : DipoleVector) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hc : 0 < c) :
    dipoleNormalizedFlux d n q ε₀ c ω 0 s = dipoleFlux q ε₀ c 1 n (2 • d) ω s := by
  have hZ : dipoleHarmonicSource d ω 0 = fun _ => 0 := by
    funext t
    simp [dipoleHarmonicSource, dipoleDisplacement]
  have hArrival : dipolePlaneArrival (dipoleHarmonicSource d ω 0) n c = id := by
    funext t
    simp [dipolePlaneArrival, hZ]
  have hU : dipoleFarRetardedTime (dipoleHarmonicSource d ω 0) n c s = s := by
    rw [dipoleFarRetardedTime, hArrival]
    exact Function.leftInverse_invFun Function.injective_id s
  simpa only [dipoleNormalizedFlux, dipoleNormalizedAmplitude, neg_zero, hU,
    harmonic_source_deriv, zero_smul, smul_zero] using harmonic_rest_flux d n hn q s hc

/-- The leading period-averaged power of the pair of actual harmonic point
charges, expressed through the dipole moment coefficient `2 q d`. -/
theorem dipole_pair_average_power_limit (d : EuclideanSpace ℝ (Fin 3)) (q : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipolePairAveragePower d q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (‖q • ((2 : ℝ) • d)‖ ^ 2 * ω ^ 4 / (12 * Real.pi * ε₀ * c ^ 3))) := by
  let μΩ : Measure DipoleSphere := (volume : Measure DipoleVector).toSphere
  let T := 2 * Real.pi / ω
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  let μ := μΩ.prod ν
  let F (ε : ℝ) (p : DipoleSphere × ℝ) := dipoleNormalizedFlux d p.1.val q ε₀ c ω ε p.2
  let G (p : DipoleSphere × ℝ) := dipoleFlux q ε₀ c 1 p.1.val (2 • d) ω p.2
  let B : ℝ := ε₀ * c * (48 * (|q| / (4 * Real.pi * ε₀ * c ^ 2)) * (ω ^ 2 * ‖d‖)) ^ 2
  have hT : 0 < T := by dsimp [T]; positivity
  letI : IsFiniteMeasure μΩ := inferInstanceAs (IsFiniteMeasure (volume : Measure DipoleVector).toSphere)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 T
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μΩ.prod ν))
  have hMeas : ∀ᶠ ε : ℝ in 𝓝 0, AEStronglyMeasurable (F ε) μ := by
    filter_upwards [harmonic_eventually_slow d (ω := ω) hc] with ε hSpeed
    exact (harmonic_normalized_continuous d q ε hc hω hε₀
      (hSpeed.trans (by linarith))).aestronglyMeasurable
  have hBound : ∀ᶠ ε : ℝ in 𝓝 0, ∀ᵐ p ∂μ, ‖F ε p‖ ≤ B := by
    filter_upwards [harmonic_eventually_slow d (ω := ω) hc] with ε hSpeed
    exact Filter.Eventually.of_forall fun p =>
      harmonic_normalized_bound d p.1.val (dipole_sphere_norm p.1) q ε p.2 hc hω hε₀ hSpeed
  have hLim : ∀ᵐ p ∂μ, Tendsto (fun ε => F ε p) (𝓝 0) (𝓝 (G p)) :=
    Filter.Eventually.of_forall fun p =>
      dipole_pair_normalized_angular_limit d p.1.val (dipole_sphere_norm p.1) q p.2 hε₀ hc hω
  have hDom : Integrable (fun _ : DipoleSphere × ℝ => B) μ := integrable_const B
  have hInt := tendsto_integral_filter_of_dominated_convergence (fun _ => B) hMeas hBound hDom hLim
  have hG : G = F 0 := by
    funext p
    exact (normalized_flux_zero d p.1.val (dipole_sphere_norm p.1) q p.2 hc).symm
  have hIntG : Integrable G μ := by
    rw [hG]
    have hz : (|0| : ℝ) * ‖d‖ * ω < c / 2 := by simp only [abs_zero, zero_mul]; positivity
    exact hDom.mono' (harmonic_normalized_continuous d q 0 hc hω hε₀
      (hz.trans (by linarith))).aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      harmonic_normalized_bound d p.1.val (dipole_sphere_norm p.1) q 0 p.2 hc hω hε₀ hz)
  have hAngular (t : ℝ) : (∫ n : DipoleSphere, G (n, t) ∂μΩ) =
      dipolePower q ε₀ c 1 (2 • d) ω t := by
    simp only [G, μΩ, dipolePower, larmorPower, dipoleFlux, one_pow, mul_one]
  have hAvg : ω / (2 * Real.pi) * (∫ p, G p ∂μ) =
      ‖q • ((2 : ℝ) • d)‖ ^ 2 * ω ^ 4 / (12 * Real.pi * ε₀ * c ^ 3) := by
    calc
      _ = dipoleAveragePower q ε₀ c 1 (2 • d) ω := by
        rw [show μ = μΩ.prod ν from rfl, integral_prod_symm G hIntG]
        simp_rw [hAngular]
        unfold dipoleAveragePower
        rw [intervalIntegral.integral_of_le hT.le]
      _ = _ := by
        rw [show (2 : ℕ) • d = (2 : ℝ) • d from (two_nsmul d).trans (two_smul ℝ d).symm]
        exact dipoleAveragePower_eq hε₀ hc zero_lt_one _ hω
  rw [← hAvg]
  refine ((hInt.const_mul (ω / (2 * Real.pi))).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hNe : ε ≠ 0 := hε
  unfold dipolePairAveragePower
  simp_rw [dipole_pair_flux_factorization]
  rw [integral_const_mul]
  change (ω / (2 * Real.pi)) * (∫ p, F ε p ∂μ) =
    (ω / (2 * Real.pi)) * (ε ^ 2 * ∫ p, F ε p ∂μ) / ε ^ 2
  field_simp [hNe] <;> ring

/-- For excursions `±ε A cos(ωs) e` along a unit axis, the leading mean power
is the harmonic dipole coefficient for moment amplitude `2 q ε A`. -/
theorem dipole_pair_average_axial_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  have h := dipole_pair_average_power_limit (A • e) q hε₀ hc hω
  convert h using 2
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    he, mul_one, mul_pow, sq_abs]
  ring

end Coelestis.Electromagnetism
