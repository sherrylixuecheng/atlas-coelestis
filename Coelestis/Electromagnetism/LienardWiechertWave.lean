import Coelestis.Electromagnetism.LienardWiechert
import Coelestis.Electromagnetism.LienardWiechertGauge
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace

/-!
# EL-14 · Liénard–Wiechert potentials solve the inhomogeneous wave equations (link to EL-08)

**Theory.** The Liénard–Wiechert potentials of a point charge `q` on a trajectory `z` are the
retarded solutions of the inhomogeneous wave equations in Lorenz gauge,
`c⁻² ∂ₜ² Φ - Δ Φ = ρ / ε₀` and `c⁻² ∂ₜ² A - Δ A = μ₀ J`, with `ρ = q δ³(x - z(t))`,
`J = q ż(t) δ³(x - z(t))` and `μ₀ = 1 / (ε₀ c²)`.

**Version.** Distributional, on compactly supported smooth complex test fields on
`ℝ × Space 3` (Physlib's `𝓓(⊤, ℂ)`), with the test field paired against the potential as the
iterated integral `∫ dx ∫ dt` (space outer). Trajectory differentiable everywhere with global
Lipschitz bound `k < c`; any `c > 0`, `ε₀ > 0`. The vector equation is stated componentwise.
The potentials are `lwScalarField` and `lwVectorField` of `Electromagnetism.LienardWiechert`
(EL-14.4–EL-14.15).

**Setting and assumptions.** `EuclideanSpace ℝ (Fin 3)` is identified with Physlib's
`Space 3` by the coordinate isometry `lwSpace`. The wave operator acts classically on the test
field: `c⁻² deriv (deriv ·)` in time minus Mathlib's Laplacian `Δ` in space.

**Proof sketch.** For `c = 1`, Physlib's massless advanced solution `G_adv` (EL-08) inverts the
wave operator on test fields (`advancedSolution_testOperator`). Kirchhoff's closed form
(`solution_zero_mass_three`) and polar coordinates (`Space.integral_volume_eq_spherical_integral`)
turn `G_adv φ (s, y)` into `∫ dv φ(s + |v|, y + v) / (4π|v|)`. Fubini along the measure-preserving
shear `(s, v) ↦ (s, z s + v)` exchanges the worldline and space integrals; the integrand is
dominated by `|v|⁻¹` on a ball times a bounded interval in `s` (the support is bounded because
`k < 1`). The one-dimensional change of variables `t = s + |x - z s|` (EL-14.4) gives the
Liénard–Wiechert field at almost every `x` (the worldline is Lebesgue-null, EL-14.13). General `c`
follows by rescaling time, `τ = c t`, in the trajectory and the test field.

**Not covered.** The Lorenz gauge condition for the Liénard–Wiechert pair, the joint
`(x, t)` Lebesgue integral in place of the iterated one, and fields `E`, `B` (EL-13).

Catalogue: EL-14.16 (`lw_scalar_wave_equation`), EL-14.17 (`lw_vector_wave_equation`).
Source of the kernel identity used: C. Galeriu, arXiv:2302.13404, Eqs. (1)–(3).
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace
open scoped NNReal InnerProductSpace Distributions Laplacian

set_option autoImplicit false

-- ==== R-EL14 (Claude Opus 5.5 medium, 2026-12-26) ====

/-- The identification of the Atlas coordinate space `EuclideanSpace ℝ (Fin 3)` with Physlib's
`Space 3` (same coordinates). -/
noncomputable abbrev lwSpace : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Space 3 := Space.basis.repr.symm

/-- Proof auxiliary: a compactly supported space-time test field is bounded and its support lies
in a box `|t| ≤ C`, `‖y‖ ≤ C`. -/
theorem lw_testFunction_bound (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ (∀ p, ‖ψ p‖ ≤ M) ∧
      ∀ p : ℝ × Space 3, ψ p ≠ 0 → |p.1| ≤ C ∧ ‖p.2‖ ≤ C := by
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × Space 3)
  refine ⟨max C 0, M, le_max_right _ _, (norm_nonneg _).trans (hM 0), hM, fun p hp => ?_⟩
  have hmem := hC (subset_tsupport _ hp)
  rw [mem_closedBall_zero_iff] at hmem
  refine ⟨?_, ((norm_snd_le p).trans hmem).trans (le_max_left _ _)⟩
  have := ((norm_fst_le p).trans hmem).trans (le_max_left C 0)
  simpa [Real.norm_eq_abs] using this

/-- Proof auxiliary: **Kirchhoff kernel of the advanced solution.** Physlib's massless advanced
solution in three space dimensions is the integral of the source against the advanced kernel
`δ(t' - t - |v|) / (4π |v|)`. -/
theorem advancedSolution_zero_mass_three_eq (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (s : ℝ)
    (y : Space 3) :
    KleinGordon.advancedSolution ℂ ψ 0 s y =
      ∫ v : Space 3, ((4 * Real.pi * ‖v‖)⁻¹ : ℝ) • ψ (s + ‖v‖, y + v) := by
  obtain ⟨C, M, hC0, hM0, hM, hC⟩ := lw_testFunction_bound ψ
  set G : Sphere3.Sph → ℝ → ℂ := fun n r =>
    ((r / (4 * Real.pi) : ℝ) : ℂ) * ψ (s + r, y + r • n.1) with hG
  have hleft : KleinGordon.advancedSolution ℂ ψ 0 s y =
      ∫ r in Set.Ioi 0, ∫ n, G n r ∂Sphere3.sphereMeasure := by
    rw [KleinGordon.advancedSolution, KleinGordon.solution_zero_mass_three,
      ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ici]
    refine (integral_sub_left_eq_self _ volume (-s)).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    by_cases hr : 0 ≤ r
    · rw [Set.indicator_of_mem (show -s - r ∈ Set.Iic (-s) by simp [hr]),
        Set.indicator_of_mem (Set.mem_Ici.2 hr)]
      simp only [WaveEquation.Kirchhoff.wavePropagator, WaveEquation.Kirchhoff.sphericalIntegral, G]
      rw [integral_const_mul, show -s - (-s - r) = r by ring, one_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
      simp only [TimeSlice.slice_apply, TimeSlice.reflect_apply, neg_sub, sub_neg_eq_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (show -s - r ∉ Set.Iic (-s) by simp; linarith),
        Set.indicator_of_notMem (show r ∉ Set.Ici 0 by simpa using hr)]
  have hint : Integrable (fun v : Space 3 => ((4 * Real.pi * ‖v‖)⁻¹ : ℝ) • ψ (s + ‖v‖, y + v)) := by
    have hb := Sphere3.integrable_inv_norm_mul (k := fun _ : Space 3 => M / (4 * Real.pi))
      continuous_const (‖y‖ + C + 1)
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((measurable_const.mul measurable_norm).inv).aestronglyMeasurable.smul
        (ψ.continuous.comp (by fun_prop)).aestronglyMeasurable
    · by_cases hψ : ψ (s + ‖v‖, y + v) = 0
      · rw [hψ, smul_zero, norm_zero]
        exact Set.indicator_nonneg (fun v _ => by positivity) v
      · obtain ⟨-, h2⟩ := hC _ hψ
        have hv : ‖v‖ < ‖y‖ + C + 1 := by
          have := norm_sub_le (y + v) y
          rw [add_sub_cancel_left] at this
          linarith
        rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hv), norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (by positivity), smul_eq_mul, mul_inv]
        calc (4 * Real.pi)⁻¹ * ‖v‖⁻¹ * ‖ψ (s + ‖v‖, y + v)‖
            ≤ (4 * Real.pi)⁻¹ * ‖v‖⁻¹ * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
          _ = ‖v‖⁻¹ * (M / (4 * Real.pi)) := by ring
  have hGint : Integrable (Function.uncurry G)
      (Sphere3.sphereMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (Function.uncurry G) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul (ψ.continuous.comp (by fun_prop))
    set K := (|s| + C) / (4 * Real.pi) * M with hK
    have hK0 : 0 ≤ K := by positivity
    have hb : Integrable (fun p : Sphere3.Sph × ℝ =>
        (1 : ℝ) * (Set.Icc (-s - C) (C - s)).indicator (fun _ => K) p.2)
        (Sphere3.sphereMeasure.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((integrable_indicator_iff measurableSet_Icc).2
          (continuous_const.integrableOn_Icc)).restrict
    refine hb.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨n, r⟩ := p
    simp only [G, Function.uncurry_apply_pair, one_mul]
    by_cases hψ : ψ (s + r, y + r • n.1) = 0
    · rw [hψ, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hK0) _
    · obtain ⟨h1, -⟩ := hC _ hψ
      have hab := abs_le.1 h1
      simp only at hab
      have hr : |r| ≤ |s| + C :=
        abs_le.2 ⟨by linarith [le_abs_self s], by linarith [neg_abs_le s]⟩
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith, by linarith⟩), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
      exact mul_le_mul (div_le_div_of_nonneg_right hr (by positivity)) (hM _) (norm_nonneg _)
        (by positivity)
  rw [hleft, Space.integral_volume_eq_spherical_integral _ hint]
  symm
  calc _ = ∫ n : Sphere3.Sph, ∫ r in Set.Ioi 0, G n r ∂volume ∂Sphere3.sphereMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
        dsimp only
        rw [← integral_subtype_comap measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        have hr : (0 : ℝ) < r.1 := r.2
        simp only [G]
        rw [Space.norm_smul_sphere n hr.le, smul_smul, Complex.real_smul]
        congr 1
        push_cast
        field_simp
    _ = ∫ r in Set.Ioi 0, ∫ n, G n r ∂Sphere3.sphereMeasure := integral_integral_swap hGint

/-- Proof auxiliary: support bounds for the sheared point-source integrand. -/
theorem lw_shear_support_bound {zS : ℝ → Space 3} {k : ℝ≥0} (hk : (k : ℝ) < 1)
    (hz : LipschitzWith k zS) {C : ℝ} (hC0 : 0 ≤ C) {s : ℝ} {v : Space 3}
    (h1 : |s + ‖v‖| ≤ C) (h2 : ‖zS s + v‖ ≤ C) :
    |s| ≤ C + (2 * C + ‖zS 0‖) / (1 - k) ∧
      ‖v‖ ≤ C + ‖zS 0‖ + k * (C + (2 * C + ‖zS 0‖) / (1 - k)) := by
  have hzs : ‖zS s‖ ≤ ‖zS 0‖ + k * |s| := by
    have h := hz.dist_le_mul s 0
    rw [dist_eq_norm, Real.dist_eq, sub_zero] at h
    have := norm_sub_norm_le (zS s) (zS 0)
    linarith
  have hv : ‖v‖ ≤ C + ‖zS 0‖ + k * |s| := by
    have := norm_sub_le (zS s + v) (zS s)
    rw [add_sub_cancel_left] at this
    linarith
  have hδ : 0 < 1 - (k : ℝ) := by linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (2 * C + ‖zS 0‖) / (1 - k) := ⟨_, rfl⟩
  rw [← hQdef]
  have hq : 0 ≤ Q := hQdef ▸ div_nonneg (by positivity) hδ.le
  have hQ : 2 * C + ‖zS 0‖ = Q * (1 - k) := by rw [hQdef, div_mul_cancel₀ _ hδ.ne']
  have hab := abs_le.1 h1
  have hS : |s| ≤ C + Q := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      linarith [norm_nonneg v]
    · rw [abs_of_neg hs] at hv ⊢
      have h3 : (-s) * (1 - k) ≤ Q * (1 - k) := by nlinarith
      have := le_of_mul_le_mul_right h3 hδ
      linarith
  exact ⟨hS, hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS k.2))⟩

/-- Proof auxiliary: **the weighted Liénard–Wiechert pairing is the advanced solution on the
worldline.** For `c = 1`, a bounded measurable weight `w` along the worldline and every compact
space-time test field `φ`, `∫ dx ∫ dt φ(t, x) Φ_LW(x, t) w(t_r) = (q / ε₀) ∫ ds (G_adv φ)(s, z s) w(s)`. -/
theorem lw_weighted_pairing_eq_advanced (z : ℝ → EuclideanSpace ℝ (Fin 3)) {ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < 1) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    {w : ℝ → ℝ} {W : ℝ} (hw : Measurable w) (hW : ∀ s, |w s| ≤ W)
    (φ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, φ (t, lwSpace x) *
        ((lwScalarField z x 1 ε₀ q t * w (lwRetardedTime z x 1 t) : ℝ) : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) *
        ∫ s, KleinGordon.advancedSolution ℂ φ 0 s (lwSpace (z s)) * (w s : ℂ) := by
  set zS : ℝ → Space 3 := fun s => lwSpace (z s) with hzS
  have hzS_lip : LipschitzWith k zS := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [zS, LinearIsometryEquiv.dist_map]
    exact hz.dist_le_mul a b
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  set K : ℝ := q / (4 * Real.pi * ε₀) with hK
  set I : ℝ → Space 3 → ℂ := fun s y =>
    φ (s + ‖y - zS s‖, y) * ((K * ‖y - zS s‖⁻¹ * w s : ℝ) : ℂ) with hI
  -- the one-dimensional change of variables at almost every point
  have hstep1 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
      (∫ t, φ (t, lwSpace x) *
        ((lwScalarField z x 1 ε₀ q t * w (lwRetardedTime z x 1 t) : ℝ) : ℂ)) =
      ∫ s, I s (lwSpace x) := by
    filter_upwards [ae_ne_worldline z hz] with x hx
    obtain ⟨hinj, hsurj⟩ := lw_arrival_bijective z x one_pos hk hz hx
    have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun s _ => (lw_arrival_time_derivative z x one_pos hk hz (hd s) (hx s)).1.hasDerivWithinAt)
      hinj.injOn (fun t => φ (t, lwSpace x) *
        ((lwScalarField z x 1 ε₀ q t * w (lwRetardedTime z x 1 t) : ℝ) : ℂ))
    simp only [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov
    rw [hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have hκ := (lw_arrival_time_derivative z x one_pos hk hz (hd s) (hx s)).2
    have hRpos : 0 < ‖x - z s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx s))
    have hlt : ⟪x - z s, deriv z s⟫_ℝ < ‖x - z s‖ := by
      have := (div_lt_one (mul_pos one_pos hRpos)).1 (sub_pos.1 hκ)
      linarith
    have hne : ‖x - z s‖ - ⟪x - z s, deriv z s⟫_ℝ ≠ 0 := by linarith
    have hnorm : ‖lwSpace x - zS s‖ = ‖x - z s‖ := by
      simp only [zS]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    simp only [I, hnorm, lwScalarField]
    rw [lwRetardedTime_arrival z x one_pos hk hz hx s]
    simp only [lwArrivalTime, div_one, one_mul]
    rw [abs_of_pos (by simpa using hκ), Complex.real_smul, ← mul_assoc, mul_comm (_ : ℂ) (φ _),
      mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [hK]
    field_simp
  -- measurability and integrability of the point-source integrand, by the shear `y = z s + v`
  have hσ : MeasurePreserving (fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun s v => zS s + v)
      (((hzS_lip.continuous.comp continuous_fst).add continuous_snd).measurable)
      (Filter.Eventually.of_forall fun s => map_add_left_eq_self volume (zS s))
  have hI_meas : AEStronglyMeasurable (Function.uncurry I) (volume.prod volume) := by
    have hzc := hzS_lip.continuous
    have h1 : Continuous fun p : ℝ × Space 3 => φ (p.1 + ‖p.2 - zS p.1‖, p.2) :=
      φ.continuous.comp (by fun_prop)
    have hc : Continuous fun p : ℝ × Space 3 => ‖p.2 - zS p.1‖ := by fun_prop
    have h2 : Measurable fun p : ℝ × Space 3 => ((K * ‖p.2 - zS p.1‖⁻¹ * w p.1 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        ((measurable_const.mul hc.measurable.inv).mul (hw.comp measurable_fst))
    exact (h1.measurable.mul h2).aestronglyMeasurable
  have hIint : Integrable (Function.uncurry I) (volume.prod volume) := by
    refine (hσ.integrable_comp hI_meas).1 ?_
    obtain ⟨C, M, hC0, hM0, hM, hC⟩ := lw_testFunction_bound φ
    set S := C + (2 * C + ‖zS 0‖) / (1 - k) with hS
    set Rw := C + ‖zS 0‖ + k * S + 1 with hRw
    have hb : Integrable (fun p : ℝ × Space 3 =>
        (Set.Icc (-S) S).indicator (fun _ => M * |K| * W) p.1 *
          (Metric.ball (0 : Space 3) Rw).indicator (fun v => ‖v‖⁻¹ • (1 : ℝ)) p.2)
        (volume.prod volume) :=
      Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
        continuous_const.integrableOn_Icc) (Sphere3.integrable_inv_norm_mul continuous_const Rw)
    refine hb.mono' (hI_meas.comp_measurePreserving hσ) (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨s, v⟩ := p
    simp only [Function.comp_apply, Function.uncurry_apply_pair, I, add_sub_cancel_left]
    by_cases hφ : φ (s + ‖v‖, zS s + v) = 0
    · rw [hφ, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
    · obtain ⟨h1, h2⟩ := hC _ hφ
      obtain ⟨hs, hv⟩ := lw_shear_support_bound hk hzS_lip hC0 h1 h2
      rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hs)),
        Set.indicator_of_mem (mem_ball_zero_iff.2 (by linarith)), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_norm, smul_eq_mul, mul_one]
      calc ‖φ (s + ‖v‖, zS s + v)‖ * (|K| * ‖v‖⁻¹ * |w s|)
          ≤ M * (|K| * ‖v‖⁻¹ * W) :=
            mul_le_mul (hM _) (mul_le_mul_of_nonneg_left (hW s) (by positivity)) (by positivity) hM0
        _ = M * |K| * W * ‖v‖⁻¹ := by ring
  -- the inner space integral is the Kirchhoff kernel of the advanced solution
  have hstep4 : ∀ s, ∫ y, I s y =
      ((q / ε₀ : ℝ) : ℂ) * (KleinGordon.advancedSolution ℂ φ 0 s (zS s) * (w s : ℂ)) := by
    intro s
    calc ∫ y, I s y = ∫ v, I s (zS s + v) := (integral_add_left_eq_self (fun y => I s y) (zS s)).symm
      _ = ∫ v : Space 3, ((q / ε₀ * w s : ℝ) : ℂ) *
            (((4 * Real.pi * ‖v‖)⁻¹ : ℝ) • φ (s + ‖v‖, zS s + v)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          simp only [I, add_sub_cancel_left]
          rw [Complex.real_smul, ← mul_assoc, mul_comm _ (φ _), ← Complex.ofReal_mul]
          congr 2
          rw [hK, mul_inv]
          field_simp
      _ = ((q / ε₀ * w s : ℝ) : ℂ) * KleinGordon.advancedSolution ℂ φ 0 s (zS s) := by
          rw [integral_const_mul, advancedSolution_zero_mass_three_eq]
      _ = _ := by push_cast; ring
  calc ∫ x, ∫ t, φ (t, lwSpace x) *
        ((lwScalarField z x 1 ε₀ q t * w (lwRetardedTime z x 1 t) : ℝ) : ℂ)
      = ∫ x, ∫ s, I s (lwSpace x) := integral_congr_ae hstep1
    _ = ∫ y, ∫ s, I s y :=
        lwSpace.measurePreserving.integral_comp lwSpace.toHomeomorph.measurableEmbedding
          (fun y => ∫ s, I s y)
    _ = ∫ s, ∫ y, I s y := (integral_integral_swap hIint).symm
    _ = ∫ s, ((q / ε₀ : ℝ) : ℂ) *
          (KleinGordon.advancedSolution ℂ φ 0 s (zS s) * (w s : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep4)
    _ = _ := integral_const_mul _ _

/-- Proof auxiliary: the test field rescaled in time, `ψ̃(τ, y) = ψ(τ / c, y)`. -/
noncomputable def lwTimeRescale (c : ℝ) (hc : 0 < c) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    𝓓((⊤ : Opens (ℝ × Space 3)), ℂ) where
  toFun p := ψ (c⁻¹ * p.1, p.2)
  contDiff' := ψ.contDiff.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  hasCompactSupport' := ψ.hasCompactSupport.comp_homeomorph
    (Homeomorph.prodCongr (Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')) (Homeomorph.refl _))
  tsupport_subset' := fun _ _ => trivial

theorem lwTimeRescale_apply (c : ℝ) (hc : 0 < c) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ))
    (p : ℝ × Space 3) : lwTimeRescale c hc ψ p = ψ (c⁻¹ * p.1, p.2) := rfl

/-- Proof auxiliary: the unit-speed wave operator on the rescaled field is the speed-`c` wave
operator `c⁻² ∂ₜ² - Δ` on the original field. -/
theorem lw_testOperator_timeRescale {c : ℝ} (hc : 0 < c) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ))
    (τ : ℝ) (y : Space 3) :
    KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0 (τ, y) =
      ((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun t => ψ (t, y)) (c⁻¹ * τ) -
        Δ (fun y => ψ (c⁻¹ * τ, y)) y := by
  rw [KleinGordon.testOperator_apply]
  simp only [lwTimeRescale_apply, zero_smul, add_zero]
  have h1 : deriv (fun s => ψ (c⁻¹ * s, y)) =
      fun s => c⁻¹ • deriv (fun t => ψ (t, y)) (c⁻¹ * s) := by
    funext s
    exact deriv_comp_mul_left c⁻¹ (fun t => ψ (t, y)) s
  have h2 : deriv (fun s => c⁻¹ • deriv (fun t => ψ (t, y)) (c⁻¹ * s)) τ =
      c⁻¹ • (c⁻¹ • deriv (deriv fun t => ψ (t, y)) (c⁻¹ * τ)) := by
    rw [deriv_fun_const_smul_field]
    congr 1
    exact deriv_comp_mul_left c⁻¹ (deriv fun t => ψ (t, y)) τ
  rw [h1, h2, smul_smul]
  congr 2
  rw [sq, mul_inv]

/-- Proof auxiliary: the time-rescaled trajectory `σ ↦ z (σ / c)` has Lipschitz bound `k / c`. -/
theorem lw_rescale_lipschitz (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c)
    (hz : LipschitzWith k z) :
    LipschitzWith ⟨(k : ℝ) / c, div_nonneg k.2 hc.le⟩ (fun σ => z (c⁻¹ * σ)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    show dist (z (c⁻¹ * a)) (z (c⁻¹ * b)) ≤ (k : ℝ) / c * dist a b
    calc dist (z (c⁻¹ * a)) (z (c⁻¹ * b)) ≤ k * dist (c⁻¹ * a) (c⁻¹ * b) := hz.dist_le_mul _ _
      _ = (k : ℝ) / c * dist a b := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos hc]
        ring

/-- Proof auxiliary: the Liénard–Wiechert potential for light speed `c` is the unit-speed
potential of the time-rescaled trajectory, at the rescaled time. -/
theorem lw_timeRescale_field (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lwRetardedTime (fun σ => z (c⁻¹ * σ)) x 1 (c * t) = c * lwRetardedTime z x c t ∧
      lwScalarField (fun σ => z (c⁻¹ * σ)) x 1 ε₀ q (c * t) = lwScalarField z x c ε₀ q t := by
  set s := lwRetardedTime z x c t with hsdef
  have hs : lwArrivalTime z x c s = t := lwArrivalTime_lwRetardedTime z x hc hk hz t
  have hk' : (((⟨(k : ℝ) / c, div_nonneg k.2 hc.le⟩ : ℝ≥0)) : ℝ) < 1 := by
    show (k : ℝ) / c < 1
    rwa [div_lt_one hc]
  have harr : lwArrivalTime (fun σ => z (c⁻¹ * σ)) x 1 (c * s) = c * t := by
    simp only [lwArrivalTime] at hs ⊢
    rw [inv_mul_cancel_left₀ hc.ne', ← hs]
    field_simp
  have hret : lwRetardedTime (fun σ => z (c⁻¹ * σ)) x 1 (c * t) = c * s := by
    rw [← harr]
    exact lwRetardedTime_lwArrivalTime _ x one_pos hk' (lw_rescale_lipschitz z hc hz) _
  refine ⟨hret, ?_⟩
  have hderiv : deriv (fun σ => z (c⁻¹ * σ)) (c * s) = c⁻¹ • deriv z s := by
    rw [deriv_comp_mul_left c⁻¹ z (c * s), inv_mul_cancel_left₀ hc.ne']
  simp only [lwScalarField]
  rw [hret, hderiv, inv_mul_cancel_left₀ hc.ne', real_inner_smul_right, div_one]
  congr 3
  rw [← hsdef]
  ring

/-- Proof auxiliary: **weighted Liénard–Wiechert wave equation for light speed `c`.** -/
theorem lw_weighted_wave_equation (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) {w : ℝ → ℝ} {W : ℝ} (hw : Measurable w) (hW : ∀ s, |w s| ≤ W)
    (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) *
        ((lwScalarField z x c ε₀ q t * w (lwRetardedTime z x c t) : ℝ) : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (w s : ℂ) := by
  have hk' : (((⟨(k : ℝ) / c, div_nonneg k.2 hc.le⟩ : ℝ≥0)) : ℝ) < 1 := by
    show (k : ℝ) / c < 1
    rwa [div_lt_one hc]
  have hd' : Differentiable ℝ (fun σ => z (c⁻¹ * σ)) :=
    hd.comp (differentiable_const _ |>.mul differentiable_id)
  have h := lw_weighted_pairing_eq_advanced (fun σ => z (c⁻¹ * σ)) q hε₀ hk'
    (lw_rescale_lipschitz z hc hz) hd' (w := fun σ => w (c⁻¹ * σ)) (W := W)
    (hw.comp (measurable_const_mul c⁻¹)) (fun σ => hW _)
    (KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0)
  have hL : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∫ τ, KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0 (τ, lwSpace x) *
        ((lwScalarField (fun σ => z (c⁻¹ * σ)) x 1 ε₀ q τ *
          w (c⁻¹ * lwRetardedTime (fun σ => z (c⁻¹ * σ)) x 1 τ) : ℝ) : ℂ)) =
      (c : ℂ) * ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) *
        ((lwScalarField z x c ε₀ q t * w (lwRetardedTime z x c t) : ℝ) : ℂ) := by
    intro x
    set F : ℝ → ℂ := fun τ => KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0 (τ, lwSpace x) *
        ((lwScalarField (fun σ => z (c⁻¹ * σ)) x 1 ε₀ q τ *
          w (c⁻¹ * lwRetardedTime (fun σ => z (c⁻¹ * σ)) x 1 τ) : ℝ) : ℂ) with hF
    have hcomp := Measure.integral_comp_mul_left F c
    have hpt : ∀ t, F (c * t) = (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) *
        ((lwScalarField z x c ε₀ q t * w (lwRetardedTime z x c t) : ℝ) : ℂ) := by
      intro t
      obtain ⟨hret, hfield⟩ := lw_timeRescale_field z (ε₀ := ε₀) q hc hk hz x t
      simp only [hF]
      rw [lw_testOperator_timeRescale, inv_mul_cancel_left₀ hc.ne', hret, hfield,
        inv_mul_cancel_left₀ hc.ne']
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hcomp
    rw [hcomp, abs_of_pos (inv_pos.2 hc), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  have hR : ∫ σ, KleinGordon.advancedSolution ℂ (KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0)
        0 σ (lwSpace (z (c⁻¹ * σ))) * (w (c⁻¹ * σ) : ℂ) =
      (c : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (w s : ℂ) := by
    have hcomp := Measure.integral_comp_mul_left (fun s => ψ (s, lwSpace (z s)) * (w s : ℂ)) c⁻¹
    rw [inv_inv, abs_of_pos hc, Complex.real_smul] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only
    rw [KleinGordon.advancedSolution_testOperator ℂ _ le_rfl, lwTimeRescale_apply]
  simp_rw [hL] at h
  rw [integral_const_mul, hR] at h
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  apply mul_left_cancel₀ hc0
  rw [h]
  ring

/-- **Liénard–Wiechert scalar potential solves the inhomogeneous wave equation.**
For a differentiable trajectory with Lipschitz bound `k < c`, the potential `Φ_LW` satisfies
`c⁻² ∂ₜ² Φ_LW - Δ Φ_LW = ρ / ε₀` with `ρ = q δ³(x - z(t))`, as distributions: for every compact
space-time test field `ψ`, `∫ dx ∫ dt (c⁻² ∂ₜ²ψ - Δψ)(t, x) Φ_LW(x, t) = (q / ε₀) ∫ ds ψ(s, z s)`. -/
theorem lw_scalar_wave_equation (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwScalarField z x c ε₀ q t : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) := by
  have h := lw_weighted_wave_equation z q hc hε₀ hk hz hd (w := fun _ => 1) (W := 1)
    measurable_const (fun _ => by simp) ψ
  simpa only [mul_one, Complex.ofReal_one] using h

/-- **Liénard–Wiechert vector potential solves the inhomogeneous wave equation.**
Componentwise `c⁻² ∂ₜ² A_i - Δ A_i = μ₀ J_i` with `μ₀ = 1 / (ε₀ c²)` and
`J = q ż(t) δ³(x - z(t))`, as distributions:
`∫ dx ∫ dt (c⁻² ∂ₜ²ψ - Δψ)(t, x) A_i(x, t) = (q / (ε₀ c²)) ∫ ds ψ(s, z s) ż_i(s)`. -/
theorem lw_vector_wave_equation (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (i : Fin 3) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwVectorField z x c ε₀ q t i : ℂ) =
      ((q / (ε₀ * c ^ 2) : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (deriv z s i : ℂ) := by
  have hw : Measurable fun s => deriv z s i / c ^ 2 :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp (measurable_deriv z)).div_const _
  have hW : ∀ s, |deriv z s i / c ^ 2| ≤ k / c ^ 2 := fun s => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2)]
    exact div_le_div_of_nonneg_right
      ((PiLp.norm_apply_le (deriv z s) i).trans (norm_deriv_le_of_lipschitz hz)) (by positivity)
  have h := lw_weighted_wave_equation z q hc hε₀ hk hz hd hw hW ψ
  have hfun : ∀ x t, (lwVectorField z x c ε₀ q t i : ℂ) =
      ((lwScalarField z x c ε₀ q t * (deriv z (lwRetardedTime z x c t) i / c ^ 2) : ℝ) : ℂ) := by
    intro x t
    simp only [lwVectorField, PiLp.smul_apply, smul_eq_mul]
    congr 1
    ring
  simp_rw [hfun]
  rw [h]
  have hR : (∫ s, ψ (s, lwSpace (z s)) * ((deriv z s i / c ^ 2 : ℝ) : ℂ)) =
      ((c ^ 2)⁻¹ : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (deriv z s i : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    push_cast
    ring
  rw [hR]
  push_cast
  ring

end Coelestis.Electromagnetism
