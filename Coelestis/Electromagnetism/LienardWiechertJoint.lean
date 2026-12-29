import Coelestis.Electromagnetism.LienardWiechertGaugeDistribution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# EL-14 · Liénard–Wiechert potentials as space-time functions: local integrability and joint pairings

**Theory.** The Liénard–Wiechert potentials `Φ_LW`, `A_LW` of a point charge are locally integrable
functions on space-time, so they define distributions; tested against compactly supported smooth
fields, the inhomogeneous wave equations (EL-14.16/EL-14.17) and the Lorenz gauge condition
(EL-14.19) hold with the joint Lebesgue integral over `ℝ³ × ℝ`.

**Version.** `Φ_LW` and `A_LW` are `lwScalarField`, `lwVectorField` as functions of `(x, t)` on
`EuclideanSpace ℝ (Fin 3) × ℝ` with Lebesgue measure; local integrability is Mathlib's
`LocallyIntegrable`. The trajectory is differentiable everywhere with global Lipschitz bound
`k < c`; `c > 0`, `ε₀ > 0`. The joint pairings use the same test fields `𝓓(⊤, ℂ)`, the same
identification `lwSpace` and the same differential operators as EL-14.16, EL-14.17 and EL-14.19.

**Proof sketch.** Joint measurability of `Φ_LW` follows from the continuity of the retarded time
(EL-14.9) and the measurability of `ż`. For a bounded measurable weight `H` supported in a box,
Tonelli and the one-dimensional change of variables `t = s + |x - z s|/c` at almost every `x`
(EL-14.13) turn `∫∫ |Φ_LW H|` into `∫ dy ∫ ds |H| K / |y - z s|`, which is finite by the shear
`(s, v) ↦ (s, z s + v)` and the integrability of `|v|⁻¹` on a ball. Fubini (`integral_prod`) then
turns the iterated identities into joint ones.

Catalogue: EL-14.20 (`lw_potentials_locallyIntegrable`); the joint-integral forms
`lw_scalar_wave_equation_joint`, `lw_vector_wave_equation_joint` and `lw_lorenz_gauge_distrib_joint`
restate EL-14.16, EL-14.17 and EL-14.19 and are not numbered separately.
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace Filter
open scoped NNReal InnerProductSpace Distributions Topology Laplacian ENNReal

set_option autoImplicit false

-- ==== R-EL14 joint space-time integrals (Claude Opus 5.5 medium, 2026-12-26) ====

/-- Proof auxiliary: the Liénard–Wiechert scalar potential is jointly measurable in `(x, t)`. -/
theorem lw_scalarField_measurable (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwScalarField z p.1 c ε₀ q p.2) := by
  have htr := continuous_lwRetardedTime z hc hk hz
  have hw : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      p.1 - z (lwRetardedTime z p.1 c p.2) :=
    continuous_fst.sub (hz.continuous.comp htr)
  have hv : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      deriv z (lwRetardedTime z p.1 c p.2) :=
    (measurable_deriv z).comp htr.measurable
  unfold lwScalarField
  exact measurable_const.div (measurable_const.mul (hw.norm.measurable.sub
    ((Measurable.inner hw.measurable hv).div_const c)))

/-- Proof auxiliary: **space-time integrability of the Liénard–Wiechert potential against a
bounded weight of bounded support.** `H` is evaluated at the event `(t, x)` and the retarded
time. -/
theorem lw_spacetime_integrable (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) {H : (ℝ × Space 3) × ℝ → ℂ} (hH : Measurable H) {C M : ℝ}
    (hC0 : 0 ≤ C) (hM : ∀ a, ‖H a‖ ≤ M) (hC : ∀ a, H a ≠ 0 → |a.1.1| ≤ C ∧ ‖a.1.2‖ ≤ C) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (lwScalarField z p.1 c ε₀ q p.2 : ℂ) *
      H ((p.2, lwSpace p.1), lwRetardedTime z p.1 c p.2)) (volume.prod volume) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((0, 0), 0))
  set zS : ℝ → Space 3 := fun s => lwSpace (z s) with hzS
  have hzS_lip : LipschitzWith k zS := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [zS, LinearIsometryEquiv.dist_map]
    exact hz.dist_le_mul a b
  set B : ℝ := q / (4 * Real.pi * ε₀) with hB
  set F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun p => (lwScalarField z p.1 c ε₀ q p.2 : ℂ) *
      H ((p.2, lwSpace p.1), lwRetardedTime z p.1 c p.2) with hF
  have htr := continuous_lwRetardedTime z hc hk hz
  have hFm : Measurable F :=
    (Complex.measurable_ofReal.comp (lw_scalarField_measurable z q hc hk hz)).mul
      (hH.comp ((measurable_snd.prodMk (lwSpace.continuous.measurable.comp measurable_fst)).prodMk
        htr.measurable))
  set I : ℝ → Space 3 → ℂ := fun s y =>
    H ((s + ‖y - zS s‖ / c, y), s) * ((B * ‖y - zS s‖⁻¹ : ℝ) : ℂ) with hI
  have hc' : Continuous fun p : ℝ × Space 3 => ‖p.2 - zS p.1‖ :=
    (continuous_snd.sub (hzS_lip.continuous.comp continuous_fst)).norm
  have hI_meas : Measurable (Function.uncurry I) := by
    show Measurable fun p : ℝ × Space 3 =>
      H ((p.1 + ‖p.2 - zS p.1‖ / c, p.2), p.1) * ((B * ‖p.2 - zS p.1‖⁻¹ : ℝ) : ℂ)
    exact (hH.comp ((((continuous_fst.add (hc'.div_const c)).prodMk continuous_snd).measurable).prodMk
      measurable_fst)).mul (Complex.measurable_ofReal.comp (measurable_const.mul hc'.measurable.inv))
  have hσ : MeasurePreserving (fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun s v => zS s + v)
      (((hzS_lip.continuous.comp continuous_fst).add continuous_snd).measurable)
      (Eventually.of_forall fun s => map_add_left_eq_self volume (zS s))
  set S := C + ((c + 1) * C + ‖zS 0‖) / (c - k) with hS
  set Rw := C + ‖zS 0‖ + k * S + 1 with hRw
  have hJeq : ∀ s v, I s (zS s + v) = H ((s + ‖v‖ / c, zS s + v), s) * ((B * ‖v‖⁻¹ : ℝ) : ℂ) := by
    intro s v
    simp only [I, add_sub_cancel_left]
  have hIσ : Integrable (Function.uncurry I ∘ fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2))
      (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × Space 3 =>
        (Set.Icc (-S) S).indicator (fun _ => M * |B|) p.1 *
          (Metric.ball (0 : Space 3) Rw).indicator (fun v => ‖v‖⁻¹ • (1 : ℝ)) p.2)
        (volume.prod volume) :=
      Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
        continuous_const.integrableOn_Icc) (Sphere3.integrable_inv_norm_mul continuous_const Rw)
    refine hb.mono' (hI_meas.aestronglyMeasurable.comp_measurePreserving hσ)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨s, v⟩ := p
    simp only [Function.comp_apply, Function.uncurry_apply_pair]
    rw [hJeq]
    by_cases hH0 : H ((s + ‖v‖ / c, zS s + v), s) = 0
    · rw [hH0, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
    · obtain ⟨h1, h2⟩ := hC _ hH0
      obtain ⟨hs, hv⟩ := lw_shear_support_bound_c hc hk hzS_lip hC0 h1 h2
      rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hs)),
        Set.indicator_of_mem (mem_ball_zero_iff.2 (by linarith)), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, smul_eq_mul, mul_one]
      calc ‖H ((s + ‖v‖ / c, zS s + v), s)‖ * (|B| * ‖v‖⁻¹)
          ≤ M * (|B| * ‖v‖⁻¹) := mul_le_mul_of_nonneg_right (hM _) (by positivity)
        _ = M * |B| * ‖v‖⁻¹ := by ring
  have hIint : Integrable (Function.uncurry I) (volume.prod volume) :=
    (hσ.integrable_comp hI_meas.aestronglyMeasurable).1 hIσ
  -- Tonelli in `t`, by the one-dimensional change of variables at almost every point
  have hstep : ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
      (∫⁻ t, ‖F (x, t)‖ₑ) = ∫⁻ s, ‖I s (lwSpace x)‖ₑ := by
    filter_upwards [ae_ne_worldline z hz] with x hx
    obtain ⟨hinj, hsurj⟩ := lw_arrival_bijective z x hc hk hz hx
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun s _ => (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).1.hasDerivWithinAt)
      hinj.injOn (fun t => ‖F (x, t)‖ₑ)
    simp only [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov
    rw [hcov]
    refine lintegral_congr fun s => ?_
    have hκ := (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).2
    have hRpos : 0 < ‖x - z s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx s))
    have hlt : ⟪x - z s, deriv z s⟫_ℝ < c * ‖x - z s‖ :=
      (div_lt_one (mul_pos hc hRpos)).1 (by linarith)
    have hne : ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ ≠ 0 := by
      have : 0 < ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ := by linarith [mul_comm c ‖x - z s‖]
      exact this.ne'
    have hnorm : ‖lwSpace x - zS s‖ = ‖x - z s‖ := by
      simp only [zS]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hval : |1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)| • F (x, lwArrivalTime z x c s) =
        I s (lwSpace x) := by
      simp only [hF, I, hnorm, lwScalarField]
      rw [lwRetardedTime_arrival z x hc hk hz hx s]
      simp only [lwArrivalTime]
      rw [abs_of_pos hκ, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_comm (_ : ℂ) (H _)]
      congr 2
      rw [hB]
      field_simp
    rw [← hval, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_abs]
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖F p‖ₑ ∂(volume.prod volume) < ∞
  have hsymm := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space 3)))
    (fun p : ℝ × Space 3 => ‖Function.uncurry I p‖ₑ) hI_meas.eNorm.aemeasurable
  simp only [Function.uncurry_apply_pair] at hsymm
  rw [lintegral_prod _ hFm.eNorm.aemeasurable, lintegral_congr_ae hstep,
    lwSpace.measurePreserving.lintegral_comp_emb lwSpace.toHomeomorph.measurableEmbedding
      (fun y => ∫⁻ s, ‖I s y‖ₑ), ← hsymm]
  exact hIint.2

/-- **Local integrability of the Liénard–Wiechert potentials.** For a differentiable trajectory
with Lipschitz bound `k < c`, the scalar and vector potentials are locally integrable functions of
the event `(x, t) ∈ ℝ³ × ℝ`, singular worldline included. -/
theorem lw_potentials_locallyIntegrable (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) :
    LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwScalarField z p.1 c ε₀ q p.2) ∧
      LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwVectorField z p.1 c ε₀ q p.2) := by
  have hΦm := lw_scalarField_measurable (ε₀ := ε₀) z q hc hk hz
  have hΦ : LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      lwScalarField z p.1 c ε₀ q p.2) := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3) × ℝ)
    refine IntegrableOn.mono_set ?_ hR
    rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    set Hb : (ℝ × Space 3) × ℝ → ℂ := fun a => if |a.1.1| ≤ R ∧ ‖a.1.2‖ ≤ R then 1 else 0 with hHb
    have hHbm : Measurable Hb := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_fst))
        measurable_const).inter (measurableSet_le
          (continuous_norm.measurable.comp (measurable_snd.comp measurable_fst)) measurable_const)
    have hint := lw_spacetime_integrable z q hc hε₀ hk hz hd hHbm (C := max R 0) (M := 1)
      (le_max_right _ _)
      (fun a => by simp only [Hb]; split_ifs <;> simp)
      (fun a ha => by
        simp only [Hb] at ha
        split_ifs at ha with h
        · exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩
        · exact absurd rfl ha)
    refine hint.mono ((hΦm.indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
      (Eventually.of_forall fun p => le_of_eq ?_)
    by_cases hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3) × ℝ) R
    · rw [Set.indicator_of_mem hp]
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hp
      simp [Hb, hp.1, hp.2]
    · rw [Set.indicator_of_notMem hp]
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hp
      simp only [Hb, LinearIsometryEquiv.norm_map]
      split_ifs with h
      · exact absurd ⟨h.2, h.1⟩ hp
      · simp
  refine ⟨hΦ, ?_⟩
  have htr := continuous_lwRetardedTime z hc hk hz
  have hv : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      deriv z (lwRetardedTime z p.1 c p.2) :=
    (measurable_deriv z).comp htr.measurable
  refine (hΦ.smul ((k : ℝ) / c ^ 2)).mono
    (((hΦm.div_const (c ^ 2)).smul hv).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  simp only [lwVectorField, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_pos (pow_pos hc 2), NNReal.abs_eq]
  have hvk := norm_deriv_le_of_lipschitz hz (x₀ := lwRetardedTime z p.1 c p.2)
  calc |lwScalarField z p.1 c ε₀ q p.2| / c ^ 2 * ‖deriv z (lwRetardedTime z p.1 c p.2)‖
      ≤ |lwScalarField z p.1 c ε₀ q p.2| / c ^ 2 * k :=
        mul_le_mul_of_nonneg_left hvk (by positivity)
    _ = (k : ℝ) / c ^ 2 * |lwScalarField z p.1 c ε₀ q p.2| := by ring

/-- **EL-14.16 with the joint space-time integral.** -/
theorem lw_scalar_wave_equation_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwScalarField z p.1 c ε₀ q p.2 : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) := by
  set T := KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0 with hT
  have hop : ∀ (t : ℝ) (y : Space 3), (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, y)) t -
      Δ (fun y => ψ (t, y)) y) = T (c * t, y) := by
    intro t y
    rw [hT, lw_testOperator_timeRescale, inv_mul_cancel_left₀ hc.ne']
  obtain ⟨CT, MT, hCT0, hMT0, hMT, hCT⟩ := lw_testFunction_bound T
  set H : (ℝ × Space 3) × ℝ → ℂ := fun a => T (c * a.1.1, a.1.2) with hH
  have hHm : Measurable H :=
    (T.continuous.comp ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))).measurable
  have hint := lw_spacetime_integrable z q hc hε₀ hk hz hd hHm (C := CT / c + CT) (M := MT)
    (by positivity) (fun a => hMT _) (fun a ha => by
      obtain ⟨h1, h2⟩ := hCT _ ha
      refine ⟨?_, h2.trans (le_add_of_nonneg_left (by positivity))⟩
      have : |a.1.1| ≤ CT / c := by
        rw [le_div_iff₀ hc]
        simpa [abs_mul, abs_of_pos hc, mul_comm] using h1
      linarith [div_nonneg hCT0 hc.le])
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwScalarField z x c ε₀ q t : ℂ) =
      (lwScalarField z x c ε₀ q t : ℂ) * H ((t, lwSpace x), lwRetardedTime z x c t) := by
    intro x t
    rw [hop, mul_comm]
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwScalarField z p.1 c ε₀ q p.2 : ℂ)) =
      fun p => (lwScalarField z p.1 c ε₀ q p.2 : ℂ) *
        H ((p.2, lwSpace p.1), lwRetardedTime z p.1 c p.2) :=
    funext fun p => hpt p.1 p.2
  rw [hfun]
  refine (MeasureTheory.integral_prod _ hint).trans ?_
  rw [← lw_scalar_wave_equation z q hc hε₀ hk hz hd ψ]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun t => (hpt x t).symm))

/-- **EL-14.17 with the joint space-time integral.** -/
theorem lw_vector_wave_equation_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (i : Fin 3) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwVectorField z p.1 c ε₀ q p.2 i : ℂ) =
      ((q / (ε₀ * c ^ 2) : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (deriv z s i : ℂ) := by
  set T := KleinGordon.testOperator ℂ (lwTimeRescale c hc ψ) 0 with hT
  have hop : ∀ (t : ℝ) (y : Space 3), (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, y)) t -
      Δ (fun y => ψ (t, y)) y) = T (c * t, y) := by
    intro t y
    rw [hT, lw_testOperator_timeRescale, inv_mul_cancel_left₀ hc.ne']
  obtain ⟨CT, MT, hCT0, hMT0, hMT, hCT⟩ := lw_testFunction_bound T
  set H : (ℝ × Space 3) × ℝ → ℂ := fun a =>
    T (c * a.1.1, a.1.2) * ((deriv z a.2 i / c ^ 2 : ℝ) : ℂ) with hH
  have hHm : Measurable H :=
    (T.continuous.comp ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))).measurable.mul (Complex.measurable_ofReal.comp
        ((((PiLp.continuous_apply 2 _ i).measurable.comp (measurable_deriv z)).comp
          measurable_snd).div_const _))
  have hint := lw_spacetime_integrable z q hc hε₀ hk hz hd hHm (C := CT / c + CT)
    (M := MT * (k / c ^ 2)) (by positivity)
    (fun a => by
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (pow_pos hc 2)]
      exact mul_le_mul (hMT _) (div_le_div_of_nonneg_right ((PiLp.norm_apply_le _ i).trans
        (norm_deriv_le_of_lipschitz hz)) (by positivity)) (by positivity) hMT0)
    (fun a ha => by
      have ha' : T (c * a.1.1, a.1.2) ≠ 0 := fun h0 => ha (by simp only [H, h0, zero_mul])
      obtain ⟨h1, h2⟩ := hCT _ ha'
      refine ⟨?_, h2.trans (le_add_of_nonneg_left (by positivity))⟩
      have : |a.1.1| ≤ CT / c := by
        rw [le_div_iff₀ hc]
        simpa [abs_mul, abs_of_pos hc, mul_comm] using h1
      linarith [div_nonneg hCT0 hc.le])
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwVectorField z x c ε₀ q t i : ℂ) =
      (lwScalarField z x c ε₀ q t : ℂ) * H ((t, lwSpace x), lwRetardedTime z x c t) := by
    intro x t
    rw [hop]
    simp only [H, lwVectorField, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwVectorField z p.1 c ε₀ q p.2 i : ℂ)) =
      fun p => (lwScalarField z p.1 c ε₀ q p.2 : ℂ) *
        H ((p.2, lwSpace p.1), lwRetardedTime z p.1 c p.2) :=
    funext fun p => hpt p.1 p.2
  rw [hfun]
  refine (MeasureTheory.integral_prod _ hint).trans ?_
  rw [← lw_vector_wave_equation z q hc hε₀ hk hz hd i ψ]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun t => (hpt x t).symm))

/-- **EL-14.19 with the joint space-time integral.** -/
theorem lw_lorenz_gauge_distrib_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      ((((c ^ 2)⁻¹ * lwScalarField z p.1 c ε₀ q p.2 : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace p.1)) p.2 +
      ∑ i, (lwVectorField z p.1 c ε₀ q p.2 i : ℂ) *
        deriv (fun r : ℝ => ψ (p.2, lwSpace (p.1 + r • EuclideanSpace.single i (1 : ℝ)))) 0) =
      0 := by
  obtain ⟨C, M, hC0, hM0, hM, hC⟩ := lw_testField_fderiv_bound ψ
  set H : (ℝ × Space 3) × ℝ → ℂ := fun a =>
    (((c ^ 2)⁻¹ : ℝ) : ℂ) * fderiv ℝ ψ a.1 (1, lwSpace (deriv z a.2)) with hH
  have hHm : Measurable H :=
    measurable_const.mul (lw_fderiv_velocity_measurable ψ z continuous_fst measurable_snd)
  have hint := lw_spacetime_integrable z q hc hε₀ hk hz hd hHm hC0 (M := (c ^ 2)⁻¹ * (M * (1 + k)))
    (fun a => by
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (pow_pos hc 2))]
      exact mul_le_mul_of_nonneg_left (lw_fderiv_velocity_norm_le ψ hM hM0 z hz _ _)
        (by positivity))
    (fun a ha => hC _ (Or.inr fun hD0 => ha (by
      simp only [H]
      rw [hD0]
      simp)))
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      ((((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t +
      ∑ i, (lwVectorField z x c ε₀ q t i : ℂ) *
        deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0) =
      (lwScalarField z x c ε₀ q t : ℂ) * H ((t, lwSpace x), lwRetardedTime z x c t) := by
    intro x t
    rw [lw_gauge_integrand_eq]
    simp only [H]
    push_cast
    ring
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ((((c ^ 2)⁻¹ * lwScalarField z p.1 c ε₀ q p.2 : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace p.1)) p.2 +
      ∑ i, (lwVectorField z p.1 c ε₀ q p.2 i : ℂ) *
        deriv (fun r : ℝ => ψ (p.2, lwSpace (p.1 + r • EuclideanSpace.single i (1 : ℝ)))) 0)) =
      fun p => (lwScalarField z p.1 c ε₀ q p.2 : ℂ) *
        H ((p.2, lwSpace p.1), lwRetardedTime z p.1 c p.2) :=
    funext fun p => hpt p.1 p.2
  rw [hfun]
  refine (MeasureTheory.integral_prod _ hint).trans ?_
  rw [← lw_lorenz_gauge_distrib z q hc hε₀ hk hz hd ψ]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun t => (hpt x t).symm))

end Coelestis.Electromagnetism
