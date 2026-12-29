import Coelestis.Elasticity.HertzBoussinesqPolarReduction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-42 · Boussinesq potential at the Hertz disk edge

For the prescribed semi-ellipsoidal pressure on a disk of radius a > 0, evaluate
the Boussinesq integral at (a,0). The polar Jacobian cancels the singular denominator
away from the polar origin. The resulting integrand is continuous and bounded by a
on the fixed radial box [0,2a] × [-π,π]. Dominated convergence identifies the edge
value with the limit of the interior formula from EA-67. This concerns the potential
at the rim, without imposing any exterior gap condition. Writer GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion
  Filter Topology

namespace Coelestis.Elasticity

-- Proof-only: the Boussinesq integrand of the Hertz pressure at the field point `(r, 0)`.
private noncomputable def boussinesqIntegrand (p₀ a r : ℝ) (q : ℝ × ℝ) : ℝ :=
  hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)

-- Proof-only: the radial integrand in polar coordinates `(s, θ)` centred at `(r, 0)`.
private noncomputable def chordIntegrand (a r : ℝ) (z : ℝ × ℝ) : ℝ :=
  √(a ^ 2 - r ^ 2 - 2 * (r * cos z.2) * z.1 - z.1 ^ 2)

private lemma chordIntegrand_continuous (a r : ℝ) : Continuous (chordIntegrand a r) := by
  unfold chordIntegrand
  fun_prop

/-- Beyond `s = 2a` the radicand is negative, since `|x + s e_θ| ≥ s − r > a`. -/
private lemma chordIntegrand_eq_zero_of_far (a r s θ : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hra : r ≤ a) (hs : 2 * a < s) : chordIntegrand a r (s, θ) = 0 := by
  unfold chordIntegrand
  apply sqrt_eq_zero'.mpr
  have hcos := neg_one_le_cos θ
  have hrs : 0 ≤ r * s := mul_nonneg hr (by linarith)
  nlinarith [mul_nonneg hrs (by linarith : (0 : ℝ) ≤ cos θ + 1)]

/-- On the polar target, `s · (Boussinesq integrand) = (p₀/a) √(a² − |x + s e_θ|²)`. -/
private lemma polar_integrand_eq (p₀ a r : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (hp : p ∈ polarCoord.target) :
    p.1 • boussinesqIntegrand p₀ a r (polarCoord.symm p + ((r, 0) : ℝ × ℝ)) =
      p₀ / a * chordIntegrand a r p := by
  obtain ⟨s, θ⟩ := p
  have hs : 0 < s := hp.1
  have hPt : polarCoord.symm (s, θ) + ((r, 0) : ℝ × ℝ) = (s * cos θ + r, s * sin θ) := by
    simp [polarCoord_symm_apply]
  rw [hPt]
  show s * (p₀ * √(1 - ((s * cos θ + r) ^ 2 + (s * sin θ) ^ 2) / a ^ 2) /
      √((s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2)) =
    p₀ / a * √(a ^ 2 - r ^ 2 - 2 * (r * cos θ) * s - s ^ 2)
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have hDen : √((s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2) = s := by
    rw [show (s * cos θ + r - r) ^ 2 + (s * sin θ) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * cos_sq_add_sin_sq θ,
      sqrt_sq hs.le]
  have hNum : 1 - ((s * cos θ + r) ^ 2 + (s * sin θ) ^ 2) / a ^ 2 =
      (a ^ 2 - r ^ 2 - 2 * (r * cos θ) * s - s ^ 2) / a ^ 2 := by
    rw [eq_div_iff ha2, sub_mul, div_mul_cancel₀ _ ha2]
    linear_combination (-s ^ 2) * cos_sq_add_sin_sq θ
  rw [hDen, hNum, sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le]
  field_simp

/-- The polar integral on a fixed box, including the endpoint r = a. -/
private lemma edge_box_eq (p₀ a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r ≤ a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      p₀ / a * ∫ z in Ioc (0 : ℝ) (2 * a) ×ˢ Ioo (-π) π, chordIntegrand a r z := by
  show ∫ q in disk a, boussinesqIntegrand p₀ a r q = _
  -- the integrand vanishes off the disk
  have hOff : ∀ q, q ∉ disk a → boussinesqIntegrand p₀ a r q = 0 := by
    intro q hq
    have hq' : ¬ (q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2) := hq
    have hNeg : 1 - (q.1 ^ 2 + q.2 ^ 2) / a ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      linarith
    simp only [boussinesqIntegrand, hertzPressure, sqrt_eq_zero'.mpr hNeg, mul_zero, zero_div]
  -- the polar integrand vanishes beyond `s = 2a`
  have hCut : ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, chordIntegrand a r z =
      ∫ z in Ioc (0 : ℝ) (2 * a) ×ˢ Ioo (-π) π, chordIntegrand a r z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self subset_rfl) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, _⟩, hNot⟩
    have hFar : 2 * a < s := by
      by_contra hle
      exact hNot ⟨⟨hs, not_lt.mp hle⟩, ‹θ ∈ Ioo (-π) π›⟩
    exact chordIntegrand_eq_zero_of_far a r s θ ha hr hra hFar
  calc ∫ q in disk a, boussinesqIntegrand p₀ a r q
      = ∫ q, boussinesqIntegrand p₀ a r q :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hOff
    _ = ∫ y, boussinesqIntegrand p₀ a r (y + ((r, 0) : ℝ × ℝ)) :=
        (integral_add_right_eq_self (boussinesqIntegrand p₀ a r) ((r, 0) : ℝ × ℝ)).symm
    _ = ∫ p in polarCoord.target,
          p.1 • boussinesqIntegrand p₀ a r (polarCoord.symm p + ((r, 0) : ℝ × ℝ)) :=
        (integral_comp_polarCoord_symm fun y => boussinesqIntegrand p₀ a r
          (y + ((r, 0) : ℝ × ℝ))).symm
    _ = ∫ p in polarCoord.target, p₀ / a * chordIntegrand a r p :=
        setIntegral_congr_fun polarCoord.open_target.measurableSet
          (polar_integrand_eq p₀ a r ha)
    _ = p₀ / a * ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, chordIntegrand a r z := by
        rw [integral_const_mul]
        rfl
    _ = _ := by rw [hCut]

/-- The Boussinesq integral of the prescribed Hertz pressure at the disk rim. -/
theorem hertz_boussinesq_integral_edge (p₀ a : ℝ) (ha : 0 < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - a) ^ 2 + q.2 ^ 2) =
      π ^ 2 * p₀ * a / 4 := by
  let box := Ioc (0 : ℝ) (2 * a) ×ˢ Ioo (-π) π
  have hlim : Tendsto (fun r => ∫ z in box, chordIntegrand a r z) (𝓝[<] a)
      (𝓝 (∫ z in box, chordIntegrand a a z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => a)
    · exact Eventually.of_forall fun r => (chordIntegrand_continuous a r).aestronglyMeasurable
    · refine Eventually.of_forall fun r => ae_of_all _ fun z => ?_
      unfold chordIntegrand
      rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      apply (sqrt_le_left ha.le).mpr
      nlinarith [sq_nonneg (r + cos z.2 * z.1),
        mul_nonneg (sq_nonneg z.1) (sub_nonneg.mpr (cos_sq_le_one z.2))]
    · refine integrableOn_const ?_
      exact ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_ne_top
        (measure_mono (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self))
    · exact ae_of_all _ fun z =>
        (show Continuous fun r => chordIntegrand a r z by unfold chordIntegrand; fun_prop
          ).continuousWithinAt
  have hpoly : Tendsto (fun r : ℝ => π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a))
      (𝓝[<] a) (𝓝 (π ^ 2 * p₀ * (2 * a ^ 2 - a ^ 2) / (4 * a))) :=
    (show Continuous fun r : ℝ => π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a) by
      fun_prop).continuousWithinAt
  have hEq := (hlim.const_mul (p₀ / a)).congr' (f₂ := fun r =>
    π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with r
        (hr : r < a) (hpos : 0 < r)
      rw [← edge_box_eq p₀ a r ha hpos.le hr.le, hertz_boussinesq_integral_eq p₀ a r ha hpos.le hr])
  rw [edge_box_eq p₀ a a ha ha.le le_rfl, tendsto_nhds_unique hEq hpoly]
  field_simp <;> ring

end Coelestis.Elasticity
