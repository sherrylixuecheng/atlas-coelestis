import Coelestis.Electromagnetism.LienardWiechertWave
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# EL-14 · Lorenz gauge condition for the Liénard–Wiechert potentials, as distributions

**Theory.** The Liénard–Wiechert potentials of a point charge satisfy the Lorenz gauge condition
`c⁻² ∂ₜΦ + ∇·A = 0` as distributions on space-time, including across the worldline.

**Version.** Distributional, in the same setting as EL-14.16/EL-14.17: compactly supported smooth
complex test fields `ψ` on `ℝ × Space 3` (Physlib's `𝓓(⊤, ℂ)`), `EuclideanSpace ℝ (Fin 3)`
identified with `Space 3` by the coordinate isometry `lwSpace`, and the pairing written as the
iterated integral `∫ dx ∫ dt` (space outer). Sign convention: the distribution
`c⁻² ∂ₜΦ + ∇·A` acts on `ψ` as `-∫ dx ∫ dt (c⁻² Φ ∂ₜψ + Σᵢ Aᵢ ∂ᵢψ)`; the theorem states that the
integral vanishes. `∂ₜψ` is the ordinary derivative along the time line and `∂ᵢψ` the ordinary
derivative along the `i`-th coordinate line. The trajectory is differentiable everywhere with
global Lipschitz bound `k < c`; `c > 0`, `ε₀ > 0`. No second derivative of `z` is assumed (the
pointwise EL-14.18 needs `z̈` at the retarded time; the distributional form does not).

**Proof sketch.** Write `A = c⁻² Φ ż(t_r)`, so the integrand is `c⁻² Φ(x, t) · Dψ(t, x)(1, ż(t_r))`.
The one-dimensional change of variables `t = s + |x - z s|/c` (as in EL-14.4) turns the time
integral at almost every `x` (EL-14.13) into `∫ ds (c⁻² K / |x - z s|) Dψ(s + |x - z s|/c, x)(1, ż s)`.
Fubini along the measure-preserving shear `(s, v) ↦ (s, z s + v)`, with domination by `|v|⁻¹` on a
ball times a bounded interval in `s` (support bound from `k < c`), exchanges the order to
`∫ dv (c⁻² K / |v|) ∫ ds d/ds [ψ(s + |v|/c, z s + v)]`. The inner integral of a derivative of a
compactly supported function vanishes. This is the point-source continuity equation
`∂ₜρ + ∇·J = 0` transported by the retarded kernel; no integration by parts near the worldline is
needed.

**Not covered.** The joint `(x, t)` Lebesgue integral in place of the iterated one.

Catalogue: EL-14.19 (`lw_lorenz_gauge_distrib`).
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace Filter
open scoped NNReal InnerProductSpace Distributions Topology

set_option autoImplicit false

-- ==== R-EL14 distributional gauge (Claude Opus 5.5 medium, 2026-12-26) ====

/-- Proof auxiliary: the derivative of a compact space-time test field is bounded and vanishes
outside a box `|t| ≤ C`, `‖y‖ ≤ C` that also contains the support of the field. -/
theorem lw_testField_fderiv_bound (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ (∀ p, ‖fderiv ℝ ψ p‖ ≤ M) ∧
      ∀ p : ℝ × Space 3, (ψ p ≠ 0 ∨ fderiv ℝ ψ p ≠ 0) → |p.1| ≤ C ∧ ‖p.2‖ ≤ C := by
  have hcD : Continuous (fderiv ℝ ψ) := ψ.contDiff.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hcD.bounded_above_of_compact_support (ψ.hasCompactSupport.fderiv ℝ)
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × Space 3)
  refine ⟨max C 0, M, le_max_right _ _, (norm_nonneg _).trans (hM 0), hM, fun p hp => ?_⟩
  have hts : p ∈ tsupport ψ := by
    rcases hp with hp | hp
    · exact subset_tsupport _ hp
    · exact support_fderiv_subset ℝ hp
  have hmem := hC hts
  rw [mem_closedBall_zero_iff] at hmem
  refine ⟨?_, ((norm_snd_le p).trans hmem).trans (le_max_left _ _)⟩
  have := ((norm_fst_le p).trans hmem).trans (le_max_left C 0)
  simpa [Real.norm_eq_abs] using this

/-- Proof auxiliary: support bound for the sheared point-source integrand at light speed `c`. -/
theorem lw_shear_support_bound_c {zS : ℝ → Space 3} {c : ℝ} {k : ℝ≥0} (hc : 0 < c)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k zS) {C : ℝ} (hC0 : 0 ≤ C) {s : ℝ} {v : Space 3}
    (h1 : |s + ‖v‖ / c| ≤ C) (h2 : ‖zS s + v‖ ≤ C) :
    |s| ≤ C + ((c + 1) * C + ‖zS 0‖) / (c - k) ∧
      ‖v‖ ≤ C + ‖zS 0‖ + k * (C + ((c + 1) * C + ‖zS 0‖) / (c - k)) := by
  have hzs : ‖zS s‖ ≤ ‖zS 0‖ + k * |s| := by
    have h := hz.dist_le_mul s 0
    rw [dist_eq_norm, Real.dist_eq, sub_zero] at h
    have := norm_sub_norm_le (zS s) (zS 0)
    linarith
  have hv : ‖v‖ ≤ C + ‖zS 0‖ + k * |s| := by
    have := norm_sub_le (zS s + v) (zS s)
    rw [add_sub_cancel_left] at this
    linarith
  have hδ : 0 < c - (k : ℝ) := by linarith
  have hQ0 : 0 ≤ ((c + 1) * C + ‖zS 0‖) / (c - k) := div_nonneg (by positivity) hδ.le
  have hab := abs_le.1 h1
  have hvc0 : 0 ≤ ‖v‖ / c := div_nonneg (norm_nonneg _) hc.le
  have hS : |s| ≤ C + ((c + 1) * C + ‖zS 0‖) / (c - k) := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      linarith
    · rw [abs_of_neg hs] at hv ⊢
      have h' : -C - s ≤ ‖v‖ / c := by linarith
      have hvc : c * (-C - s) ≤ ‖v‖ := by
        calc c * (-C - s) ≤ c * (‖v‖ / c) := mul_le_mul_of_nonneg_left h' hc.le
          _ = ‖v‖ := by field_simp
      have h3 : (-s) * (c - k) ≤ (c + 1) * C + ‖zS 0‖ := by nlinarith
      have := (le_div_iff₀ hδ).2 h3
      linarith
  exact ⟨hS, hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS k.2))⟩


/-- Proof auxiliary: the space-time derivative of a test field in the direction `(1, u)` splits
into the time derivative and the coordinate derivatives weighted by the components of `u`. -/
theorem lw_fderiv_velocity_eq (ψ : ℝ × Space 3 → ℂ) (p : ℝ × Space 3)
    (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ ψ p (1, lwSpace u) = fderiv ℝ ψ p (1, 0) +
      ∑ i, (u i : ℂ) * fderiv ℝ ψ p (0, lwSpace (EuclideanSpace.single i (1 : ℝ))) := by
  have hvec : ((1 : ℝ), lwSpace u) = ((1 : ℝ), (0 : Space 3)) +
      ∑ i, u i • ((0 : ℝ), lwSpace (EuclideanSpace.single i (1 : ℝ))) := by
    have hu : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three]
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
    conv_lhs => rw [hu]
    simp [map_sum, map_smul]
  rw [hvec, map_add, map_sum]
  simp only [map_smul, Complex.real_smul]

/-- Proof auxiliary: measurability of the test-field derivative along the velocity direction. -/
theorem lw_fderiv_velocity_measurable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ))
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) {f : α → ℝ × Space 3} {g : α → ℝ} (hf : Continuous f)
    (hg : Measurable g) :
    Measurable fun a => fderiv ℝ ψ (f a) (1, lwSpace (deriv z (g a))) := by
  have hcD : Continuous (fderiv ℝ ψ) := ψ.contDiff.continuous_fderiv (by simp)
  have hfun : (fun a => fderiv ℝ ψ (f a) (1, lwSpace (deriv z (g a)))) = fun a =>
      fderiv ℝ ψ (f a) (1, 0) + ∑ i, (deriv z (g a) i : ℂ) *
        fderiv ℝ ψ (f a) (0, lwSpace (EuclideanSpace.single i (1 : ℝ))) :=
    funext fun a => lw_fderiv_velocity_eq ψ (f a) (deriv z (g a))
  rw [hfun]
  refine ((hcD.comp hf).clm_apply continuous_const).measurable.add ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Complex.measurable_ofReal.comp ((PiLp.continuous_apply 2 _ i).measurable.comp
    ((measurable_deriv z).comp hg))).mul ((hcD.comp hf).clm_apply continuous_const).measurable

/-- Proof auxiliary: bound on the test-field derivative along the velocity direction. -/
theorem lw_fderiv_velocity_norm_le (ψ : ℝ × Space 3 → ℂ) {M : ℝ}
    (hM : ∀ p, ‖fderiv ℝ ψ p‖ ≤ M) (hM0 : 0 ≤ M) (z : ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℝ≥0}
    (hz : LipschitzWith k z) (p : ℝ × Space 3) (s : ℝ) :
    ‖fderiv ℝ ψ p (1, lwSpace (deriv z s))‖ ≤ M * (1 + k) := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM p) ?_ (norm_nonneg _) hM0)
  rw [Prod.norm_def]
  refine max_le (by simp) ?_
  rw [LinearIsometryEquiv.norm_map]
  have := norm_deriv_le_of_lipschitz hz (x₀ := s)
  linarith

/-- Proof auxiliary: the gauge integrand is `c⁻² Φ_LW` times the derivative of the test field
along `(1, ż(t_r))`. -/
theorem lw_gauge_integrand_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) (c ε₀ q : ℝ)
    (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ((((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t +
      ∑ i, (lwVectorField z x c ε₀ q t i : ℂ) *
        deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0) =
      (((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        fderiv ℝ ψ (t, lwSpace x) (1, lwSpace (deriv z (lwRetardedTime z x c t))) := by
  have hψd : Differentiable ℝ ψ := ψ.contDiff.differentiable (by simp)
  have ht : deriv (fun τ => ψ (τ, lwSpace x)) t = fderiv ℝ ψ (t, lwSpace x) (1, 0) :=
    ((hψd (t, lwSpace x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (lwSpace x)))).deriv
  have hsp : ∀ i, deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0 =
      fderiv ℝ ψ (t, lwSpace x) (0, lwSpace (EuclideanSpace.single i (1 : ℝ))) := by
    intro i
    set e := lwSpace (EuclideanSpace.single i (1 : ℝ)) with he
    have hY : HasDerivAt (fun r : ℝ => (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ))))
        ((0 : ℝ), e) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => lwSpace x + r • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (lwSpace x)
      refine ((hasDerivAt_const (0 : ℝ) t).prodMk h1).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_)
      simp [e, map_add, map_smul]
    have h := (hψd (t, lwSpace (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hY
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  rw [ht, Finset.sum_congr rfl fun i _ => by rw [hsp i], lw_fderiv_velocity_eq]
  simp only [lwVectorField, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Proof auxiliary: along each sheared line `s ↦ (s + |v|/c, z s + v)` the test field
derivative in the direction `(1, ż s)` is an exact derivative of compact support, so its
integral vanishes. -/
theorem lw_gauge_line_integral (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (v : Space 3) :
    ∫ s, fderiv ℝ ψ (s + ‖v‖ / c, lwSpace (z s) + v) (1, lwSpace (deriv z s)) = 0 := by
  have hψd : Differentiable ℝ ψ := ψ.contDiff.differentiable (by simp)
  set zS : ℝ → Space 3 := fun s => lwSpace (z s) with hzS
  have hzS_lip : LipschitzWith k zS := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [zS, LinearIsometryEquiv.dist_map]
    exact hz.dist_le_mul a b
  obtain ⟨C, M, hC0, hM0, hM, hC⟩ := lw_testField_fderiv_bound ψ
  set S := C + ((c + 1) * C + ‖zS 0‖) / (c - k) with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ ((c + 1) * C + ‖zS 0‖) / (c - k) := div_nonneg (by positivity) (by linarith)
    linarith
  set f : ℝ → ℂ := fun s => ψ (s + ‖v‖ / c, zS s + v) with hf
  set g : ℝ → ℂ := fun s => fderiv ℝ ψ (s + ‖v‖ / c, zS s + v) (1, lwSpace (deriv z s)) with hg
  have hderiv : ∀ s, HasDerivAt f (g s) s := by
    intro s
    have hzd : HasDerivAt zS (lwSpace (deriv z s)) s := by
      have := (lwSpace.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
        s (hd s).hasDerivAt
      simpa [zS, Function.comp_def] using this
    have hγ : HasDerivAt (fun s => (s + ‖v‖ / c, zS s + v)) ((1 : ℝ), lwSpace (deriv z s)) s :=
      ((hasDerivAt_id s).add_const _).prodMk (hzd.add_const v)
    exact (hψd _).hasFDerivAt.comp_hasDerivAt s hγ
  have hzero : ∀ s, S < |s| → f s = 0 ∧ g s = 0 := by
    intro s hs
    constructor
    · by_contra hψ0
      obtain ⟨h1, h2⟩ := hC _ (Or.inl hψ0)
      have := (lw_shear_support_bound_c hc hk hzS_lip hC0 h1 h2).1
      linarith
    · by_contra hG0
      obtain ⟨h1, h2⟩ := hC _ (Or.inr fun hD0 => hG0 (show fderiv ℝ ψ (s + ‖v‖ / c, zS s + v)
        (1, lwSpace (deriv z s)) = 0 by rw [hD0]; rfl))
      have := (lw_shear_support_bound_c hc hk hzS_lip hC0 h1 h2).1
      linarith
  have hint : Integrable g := by
    have hb : Integrable ((Set.Icc (-S) S).indicator fun _ : ℝ => M * (1 + k)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    have hmeas : Measurable g := lw_fderiv_velocity_measurable ψ z (f := fun s => (s + ‖v‖ / c, zS s + v))
      ((continuous_id.add continuous_const).prodMk (hzS_lip.continuous.add continuous_const))
      measurable_id
    refine hb.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    by_cases hs : |s| ≤ S
    · rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hs))]
      exact lw_fderiv_velocity_norm_le ψ hM hM0 z hz _ _
    · rw [(hzero s (lt_of_not_ge hs)).2, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hbot : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-S)] with s hs
    exact ((hzero s (by rw [abs_of_neg (by linarith)]; linarith)).1).symm
  have htop : Tendsto f atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop S] with s hs
    exact ((hzero s (by rw [abs_of_pos (by linarith)]; exact hs)).1).symm
  have := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_zero] at this
  exact this

/-- **Lorenz gauge condition for the Liénard–Wiechert potentials, as distributions.**
For a differentiable trajectory with Lipschitz bound `k < c` and every compact space-time test
field `ψ`, `∫ dx ∫ dt (c⁻² Φ_LW ∂ₜψ + Σᵢ A_LW,i ∂ᵢψ)(x, t) = 0`; that is,
`c⁻² ∂ₜΦ_LW + ∇·A_LW = 0` in the sense of distributions. -/
theorem lw_lorenz_gauge_distrib (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, ((((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t +
      ∑ i, (lwVectorField z x c ε₀ q t i : ℂ) *
        deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0) = 0 := by
  set zS : ℝ → Space 3 := fun s => lwSpace (z s) with hzS
  have hzS_lip : LipschitzWith k zS := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [zS, LinearIsometryEquiv.dist_map]
    exact hz.dist_le_mul a b
  set B : ℝ := q / (4 * Real.pi * ε₀) with hB
  -- the point-source integrand
  set I : ℝ → Space 3 → ℂ := fun s y =>
    fderiv ℝ ψ (s + ‖y - zS s‖ / c, y) (1, lwSpace (deriv z s)) *
      (((c ^ 2)⁻¹ * B * ‖y - zS s‖⁻¹ : ℝ) : ℂ) with hI
  -- one-dimensional change of variables at almost every point
  have hstep1 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
      (∫ t, (((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        fderiv ℝ ψ (t, lwSpace x) (1, lwSpace (deriv z (lwRetardedTime z x c t)))) =
        ∫ s, I s (lwSpace x) := by
    filter_upwards [ae_ne_worldline z hz] with x hx
    obtain ⟨hinj, hsurj⟩ := lw_arrival_bijective z x hc hk hz hx
    have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun s _ => (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).1.hasDerivWithinAt)
      hinj.injOn (fun t => (((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        fderiv ℝ ψ (t, lwSpace x) (1, lwSpace (deriv z (lwRetardedTime z x c t))))
    simp only [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov
    rw [hcov]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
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
    simp only [I, hnorm, lwScalarField]
    rw [lwRetardedTime_arrival z x hc hk hz hx s]
    simp only [lwArrivalTime]
    rw [abs_of_pos hκ, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_comm (_ : ℂ) (fderiv ℝ ψ _ _)]
    congr 2
    rw [hB]
    field_simp
  -- the shear `(s, v) ↦ (s, z s + v)`
  have hσ : MeasurePreserving (fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun s v => zS s + v)
      (((hzS_lip.continuous.comp continuous_fst).add continuous_snd).measurable)
      (Eventually.of_forall fun s => map_add_left_eq_self volume (zS s))
  have hI_meas : AEStronglyMeasurable (Function.uncurry I) (volume.prod volume) := by
    have hc' : Continuous fun p : ℝ × Space 3 => ‖p.2 - zS p.1‖ :=
      (continuous_snd.sub (hzS_lip.continuous.comp continuous_fst)).norm
    have h1 := lw_fderiv_velocity_measurable ψ z
      (f := fun p : ℝ × Space 3 => (p.1 + ‖p.2 - zS p.1‖ / c, p.2))
      ((continuous_fst.add (hc'.div_const c)).prodMk continuous_snd) measurable_fst
    have h2 : Measurable fun p : ℝ × Space 3 =>
        ((((c ^ 2)⁻¹ * B * ‖p.2 - zS p.1‖⁻¹ : ℝ)) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_const.mul hc'.measurable.inv)
    exact (h1.mul h2).aestronglyMeasurable
  obtain ⟨C, M, hC0, hM0, hM, hC⟩ := lw_testField_fderiv_bound ψ
  set S := C + ((c + 1) * C + ‖zS 0‖) / (c - k) with hS
  set Rw := C + ‖zS 0‖ + k * S + 1 with hRw
  have hJeq : ∀ s v, I s (zS s + v) =
      fderiv ℝ ψ (s + ‖v‖ / c, zS s + v) (1, lwSpace (deriv z s)) *
        (((c ^ 2)⁻¹ * B * ‖v‖⁻¹ : ℝ) : ℂ) := by
    intro s v
    simp only [I, add_sub_cancel_left]
  -- integrability on the sheared product
  have hIσ : Integrable (Function.uncurry I ∘ fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2))
      (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × Space 3 =>
        (Set.Icc (-S) S).indicator (fun _ => M * (1 + k) * |(c ^ 2)⁻¹ * B|) p.1 *
          (Metric.ball (0 : Space 3) Rw).indicator (fun v => ‖v‖⁻¹ • (1 : ℝ)) p.2)
        (volume.prod volume) :=
      Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
        continuous_const.integrableOn_Icc) (Sphere3.integrable_inv_norm_mul continuous_const Rw)
    refine hb.mono' (hI_meas.comp_measurePreserving hσ) (Eventually.of_forall fun p => ?_)
    obtain ⟨s, v⟩ := p
    simp only [Function.comp_apply, Function.uncurry_apply_pair]
    rw [hJeq]
    by_cases hG0 : fderiv ℝ ψ (s + ‖v‖ / c, zS s + v) (1, lwSpace (deriv z s)) = 0
    · rw [hG0, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
    · obtain ⟨h1, h2⟩ := hC _ (Or.inr fun hD0 => hG0 (by rw [hD0]; rfl))
      obtain ⟨hs, hv⟩ := lw_shear_support_bound_c hc hk hzS_lip hC0 h1 h2
      rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hs)),
        Set.indicator_of_mem (mem_ball_zero_iff.2 (by linarith)), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, smul_eq_mul, mul_one]
      calc ‖fderiv ℝ ψ (s + ‖v‖ / c, zS s + v) (1, lwSpace (deriv z s))‖ *
            (|(c ^ 2)⁻¹ * B| * ‖v‖⁻¹)
          ≤ M * (1 + k) * (|(c ^ 2)⁻¹ * B| * ‖v‖⁻¹) :=
            mul_le_mul_of_nonneg_right (lw_fderiv_velocity_norm_le ψ hM hM0 z hz _ _)
              (by positivity)
        _ = M * (1 + k) * |(c ^ 2)⁻¹ * B| * ‖v‖⁻¹ := by ring
  have hIint : Integrable (Function.uncurry I) (volume.prod volume) :=
    (hσ.integrable_comp hI_meas).1 hIσ
  have hJint : Integrable (Function.uncurry fun s v => I s (zS s + v)) (volume.prod volume) := by
    have hfun : (Function.uncurry fun s v => I s (zS s + v)) =
        Function.uncurry I ∘ fun p : ℝ × Space 3 => (p.1, zS p.1 + p.2) := by
      funext p
      rfl
    rw [hfun]
    exact hIσ
  -- assemble
  calc _ = ∫ x : EuclideanSpace ℝ (Fin 3), ∫ s, I s (lwSpace x) := by
        refine integral_congr_ae ?_
        filter_upwards [hstep1] with x hx
        rw [← hx]
        exact integral_congr_ae (Eventually.of_forall fun t => lw_gauge_integrand_eq z c ε₀ q ψ x t)
    _ = ∫ y, ∫ s, I s y :=
        lwSpace.measurePreserving.integral_comp lwSpace.toHomeomorph.measurableEmbedding
          (fun y => ∫ s, I s y)
    _ = ∫ s, ∫ y, I s y := (integral_integral_swap hIint).symm
    _ = ∫ s, ∫ v, I s (zS s + v) :=
        integral_congr_ae (Eventually.of_forall fun s =>
          (integral_add_left_eq_self (fun y => I s y) (zS s)).symm)
    _ = ∫ v, ∫ s, I s (zS s + v) := integral_integral_swap hJint
    _ = ∫ v : Space 3, (0 : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [hJeq]
        rw [integral_mul_const, show (∫ s, fderiv ℝ ψ (s + ‖v‖ / c, zS s + v)
          (1, lwSpace (deriv z s))) = 0 from lw_gauge_line_integral z hc hk hz hd ψ v, zero_mul]
    _ = 0 := integral_zero _ _

end Coelestis.Electromagnetism
