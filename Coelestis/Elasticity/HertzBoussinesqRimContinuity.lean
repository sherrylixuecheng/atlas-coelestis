import Coelestis.Elasticity.HertzBoussinesqEdge

/-!
# EA-42 · Radial Boussinesq potential through the Hertz rim

For positive radius `a` and peak pressure `p₀`, use the prescribed semi-ellipsoidal Hertz pressure
on the disk and evaluate its Boussinesq potential along the ray `(r, 0)`. Outside the disk each
source point is no closer as `r` increases. The integrand at the rim dominates the exterior
integrands and is integrable by the positive rim value from EA-68. Dominated convergence from
the exterior, together with the interior polynomial from EA-67, gives continuity at `r = a`.

This result treats the prescribed potential. The exterior nonpenetration inequality and the
selection or uniqueness of the contact pressure are outside its scope.
Source model: Hertz (1882), DOI `10.1515/crll.1882.92.156`.
Catalogue id: EA-42. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion Filter Topology

namespace Coelestis.Elasticity

/-- Boussinesq potential of the Hertz pressure at the point `(r, 0)`. -/
noncomputable def hertzRadialPotential (p₀ a r : ℝ) : ℝ :=
  ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)

private noncomputable def radialKernel (p₀ a r : ℝ) (q : ℝ × ℝ) : ℝ :=
  hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)

private theorem radialKernel_measurable (p₀ a r : ℝ) : Measurable (radialKernel p₀ a r) := by
  unfold radialKernel hertzPressure
  fun_prop

private theorem disk_fst_le {a : ℝ} (ha : 0 < a) {q : ℝ × ℝ} (hq : q ∈ disk a) : q.1 ≤ a := by
  by_contra! h
  have hqSq : q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2 := hq
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < q.1 + a by linarith), sq_nonneg q.2]

private theorem pressure_eq_zero_of_zero_distance (p₀ : ℝ) {a r : ℝ} (ha : 0 < a) (hr : a ≤ r)
    {q : ℝ × ℝ} (hq : q ∈ disk a) (hZero : √((q.1 - r) ^ 2 + q.2 ^ 2) = 0) :
    hertzPressure p₀ a q = 0 := by
  have hSq := sqrt_eq_zero'.mp hZero
  have hX : q.1 = r := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg q.2]) (sq_nonneg (q.1 - r))))
  have hY : q.2 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg (q.1 - r)]) (sq_nonneg q.2))
  have hqLeft := disk_fst_le ha hq
  rw [hX] at hqLeft
  have hR : r = a := le_antisymm hqLeft hr
  simp [hertzPressure, hX, hY, hR, pow_ne_zero 2 ha.ne']

private theorem radialKernel_nonneg {p₀ : ℝ} (hp : 0 < p₀) (a r : ℝ) (q : ℝ × ℝ) :
    0 ≤ radialKernel p₀ a r q := by
  unfold radialKernel hertzPressure
  positivity

private theorem radialKernel_antitone {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) {q : ℝ × ℝ}
    (hq : q ∈ disk a) {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) :
    radialKernel p₀ a s q ≤ radialKernel p₀ a r q := by
  by_cases hPressure : hertzPressure p₀ a q = 0
  · simp [radialKernel, hPressure]
  have hPositive : 0 < √((q.1 - r) ^ 2 + q.2 ^ 2) := by
    by_contra! h
    exact hPressure (pressure_eq_zero_of_zero_distance p₀ ha hr hq
      (le_antisymm h (sqrt_nonneg _)))
  have hSq : (r - q.1) ^ 2 ≤ (s - q.1) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ((disk_fst_le ha hq).trans hr)) (sub_le_sub_right hrs _) 2
  unfold radialKernel
  apply div_le_div_of_nonneg_left (by unfold hertzPressure; positivity) hPositive
  apply sqrt_le_sqrt
  nlinarith only [hSq]

private theorem radialKernel_integrable_exterior {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a)
    {r : ℝ} (hr : a ≤ r) : IntegrableOn (radialKernel p₀ a r) (disk a) := by
  have hRim : IntegrableOn (radialKernel p₀ a a) (disk a) := by
    by_contra hNot
    have hValue := hertz_boussinesq_integral_edge p₀ a ha
    change (∫ q in disk a, radialKernel p₀ a a q) = _ at hValue
    rw [integral_undef hNot] at hValue
    exact (ne_of_gt (show 0 < π ^ 2 * p₀ * a / 4 by positivity)) hValue.symm
  refine hRim.mono_nonneg (radialKernel_measurable p₀ a r).aestronglyMeasurable
    (Eventually.of_forall (radialKernel_nonneg hp a r)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_disk a)] with q hq
  exact radialKernel_antitone hp ha hq le_rfl hr

/-- The radial potential is nonincreasing on the exterior ray, including the rim. -/
theorem hertz_radialPotential_antitone_exterior {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    AntitoneOn (hertzRadialPotential p₀ a) (Ici a) := by
  intro r hr s hs hrs
  change (∫ q in disk a, radialKernel p₀ a s q) ≤ ∫ q in disk a, radialKernel p₀ a r q
  refine integral_mono_ae (radialKernel_integrable_exterior hp ha hs)
    (radialKernel_integrable_exterior hp ha hr) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_disk a)] with q hq
  exact radialKernel_antitone hp ha hq hr hrs

/-- The radial potential has the same limit at the rim from either side. -/
theorem hertz_radialPotential_continuousAt_rim {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    ContinuousAt (hertzRadialPotential p₀ a) a := by
  have hExterior : Tendsto (hertzRadialPotential p₀ a) (𝓝[≥] a)
      (𝓝 (hertzRadialPotential p₀ a a)) := by
    change Tendsto (fun r => ∫ q in disk a, radialKernel p₀ a r q) (𝓝[≥] a)
      (𝓝 (∫ q in disk a, radialKernel p₀ a a q))
    apply tendsto_integral_filter_of_dominated_convergence (radialKernel p₀ a a)
    · exact Eventually.of_forall fun r => (radialKernel_measurable p₀ a r).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : a ≤ r)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_disk a)] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (radialKernel_nonneg hp a r q)]
      exact radialKernel_antitone hp ha hq le_rfl hr
    · exact radialKernel_integrable_exterior hp ha le_rfl
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_disk a)] with q hq
      by_cases hPressure : hertzPressure p₀ a q = 0
      · simpa [radialKernel, hPressure] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≥] a) (𝓝 0))
      · have hDen : √((q.1 - a) ^ 2 + q.2 ^ 2) ≠ 0 := fun h =>
          hPressure (pressure_eq_zero_of_zero_distance p₀ ha le_rfl hq h)
        have hCont : Continuous (fun r : ℝ => √((q.1 - r) ^ 2 + q.2 ^ 2)) := by fun_prop
        have hKernel : ContinuousAt (fun r => radialKernel p₀ a r q) a := by
          unfold radialKernel
          exact continuousAt_const.div hCont.continuousAt hDen
        exact hKernel.continuousWithinAt
  let interior (r : ℝ) := π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)
  have hRim : hertzRadialPotential p₀ a a = interior a := by
    unfold hertzRadialPotential interior
    rw [hertz_boussinesq_integral_edge p₀ a ha]
    field_simp [ha.ne'] <;> ring
  have hInterior : Tendsto (hertzRadialPotential p₀ a) (𝓝[<] a)
      (𝓝 (hertzRadialPotential p₀ a a)) := by
    rw [hRim]
    have hCont : Continuous interior := by unfold interior; fun_prop
    apply hCont.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with r
      (hr : r < a) (hpos : 0 < r)
    exact (hertz_boussinesq_integral_eq p₀ a r ha hpos.le hr).symm
  change Tendsto (hertzRadialPotential p₀ a) (𝓝 a) (𝓝 (hertzRadialPotential p₀ a a))
  rw [← nhdsLT_sup_nhdsGE a, tendsto_sup]
  exact ⟨hInterior, hExterior⟩

end Coelestis.Elasticity
