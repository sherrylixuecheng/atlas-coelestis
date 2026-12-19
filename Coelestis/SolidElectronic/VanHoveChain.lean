import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# BS-06 · Van Hove singularities of a nearest-neighbour chain

Use the angular wavevector `θ = ka` on `(-π, π]` and normalized Lebesgue measure. This
absorbs the positive lattice spacing into the variable. The dispersion is `-2t cos θ`
with positive hopping `t`. The angular sublevel set is symmetric up to the missing
zone endpoint. Its width gives the integrated density. Differentiating its arccosine
formula yields the density, and the positive denominator tends to zero at each edge.
The fundamental theorem of calculus gives one state per site. Higher-dimensional
critical points and additional bands are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Set MeasureTheory Filter
open scoped Topology

/-- Integrated states per site in a single spinless nearest-neighbour band. -/
noncomputable def chainIntegratedDOS (t E : ℝ) : ℝ :=
  (volume {θ ∈ Ioc (-Real.pi) Real.pi | -2 * t * Real.cos θ ≤ E}).toReal / (2 * Real.pi)

/-- Density on the interior of the chain band. Endpoint values are irrelevant to integration. -/
noncomputable def chainDOS (t E : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (4 * t ^ 2 - E ^ 2))

/-- The normalized sublevel measure is the inverse cosine of the scaled energy. -/
theorem chainIntegratedDOS_eq {t E : ℝ} (ht : 0 < t)
    (hlo : -2 * t ≤ E) (hhi : E ≤ 2 * t) :
    chainIntegratedDOS t E = Real.arccos (-E / (2 * t)) / Real.pi := by
  let α := Real.arccos (-E / (2 * t))
  have ht2 : 0 < 2 * t := by positivity
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos α = -E / (2 * t) :=
    Real.cos_arccos (by rw [le_div_iff₀ ht2]; linarith)
      (by rw [div_le_iff₀ ht2]; linarith)
  have hset : {θ ∈ Ioc (-Real.pi) Real.pi | -2 * t * Real.cos θ ≤ E} =
      Icc (-α) α ∩ Ioc (-Real.pi) Real.pi := by
    ext θ
    change θ ∈ Ioc (-Real.pi) Real.pi ∧ -2 * t * Real.cos θ ≤ E ↔
      θ ∈ Icc (-α) α ∧ θ ∈ Ioc (-Real.pi) Real.pi
    by_cases hθ : θ ∈ Ioc (-Real.pi) Real.pi
    · have habs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have horder : Real.cos α ≤ Real.cos |θ| ↔ |θ| ≤ α :=
        Real.strictAntiOn_cos.le_iff_ge ⟨hα0, hαπ⟩ ⟨abs_nonneg _, habs⟩
      rw [Real.cos_abs, hcos, div_le_iff₀ ht2] at horder
      simp only [hθ, true_and, and_true, mem_Icc, ← abs_le]
      rw [← horder]
      constructor <;> intro h <;> linarith
    · simp [hθ]
  have hae : Icc (-α) α ∩ Ioc (-Real.pi) Real.pi =ᵐ[(volume : Measure ℝ)] Icc (-α) α := by
    have hev := (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := -Real.pi) (b := Real.pi))
    filter_upwards [hev] with θ hθ
    rw [mem_inter_iff, hθ]
    exact and_iff_left_of_imp fun h => ⟨by linarith [h.1], h.2.trans hαπ⟩
  rw [chainIntegratedDOS, hset, measure_congr hae, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  change (α - -α) / (2 * Real.pi) = α / Real.pi
  ring

/-- The inverse-square-root density is the derivative of the integrated states. -/
theorem hasDerivAt_chainIntegratedDOS {t E : ℝ} (ht : 0 < t)
    (hlo : -2 * t < E) (hhi : E < 2 * t) :
    HasDerivAt (chainIntegratedDOS t) (chainDOS t E) E := by
  have ht2 : 0 < 2 * t := by positivity
  have hlo' : -1 < -E / (2 * t) := by rw [lt_div_iff₀ ht2]; linarith
  have hhi' : -E / (2 * t) < 1 := by rw [div_lt_iff₀ ht2]; linarith
  have hlin : HasDerivAt (fun x : ℝ => -x / (2 * t)) (-1 / (2 * t)) E :=
    (hasDerivAt_id E).neg.div_const _
  have hder := ((Real.hasDerivAt_arccos hlo'.ne' hhi'.ne).comp E hlin).div_const Real.pi
  have hsq : 0 < 4 * t ^ 2 - E ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)]
  have hsqrt : Real.sqrt (1 - (-E / (2 * t)) ^ 2) = Real.sqrt (4 * t ^ 2 - E ^ 2) / (2 * t) := by
    calc
      _ = Real.sqrt ((4 * t ^ 2 - E ^ 2) / (2 * t) ^ 2) := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [Real.sqrt_div hsq.le, Real.sqrt_sq ht2.le]
  rw [hsqrt] at hder
  convert hder.congr_of_eventuallyEq ?_ using 1
  · unfold chainDOS
    field_simp [ht.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hsq).ne']
  · filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    exact chainIntegratedDOS_eq ht hx.1.le hx.2.le

/-- The continuous integrated count increases from zero to one, normalizing the density. -/
theorem integral_chainDOS {t : ℝ} (ht : 0 < t) :
    ∫ E in (-2 * t)..(2 * t), chainDOS t E = 1 := by
  let F := fun E : ℝ => Real.arccos (-E / (2 * t)) / Real.pi
  have hle : -2 * t ≤ 2 * t := by linarith
  have hcont : Continuous F := by unfold F; fun_prop
  have hder : ∀ E ∈ Ioo (-2 * t) (2 * t), HasDerivAt F (chainDOS t E) E := by
    intro E hE
    apply (hasDerivAt_chainIntegratedDOS ht hE.1 hE.2).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hE.1 hE.2] with x hx
    exact (chainIntegratedDOS_eq ht hx.1.le hx.2.le).symm
  have hint : IntervalIntegrable (chainDOS t) volume (-2 * t) (2 * t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn hder
      (fun E _ => by unfold chainDOS; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont.continuousOn hder hint]
  have habove : -(2 * t) / (2 * t) = (-1 : ℝ) := by field_simp
  have hbelow : -(-2 * t) / (2 * t) = (1 : ℝ) := by field_simp
  dsimp only [F]
  rw [habove, hbelow, Real.arccos_neg_one, Real.arccos_one, zero_div, sub_zero,
    div_self Real.pi_ne_zero]

/-- The density diverges along the band interior at either of its two edges. -/
theorem tendsto_chainDOS_at_edge {t edge : ℝ} (_ht : 0 < t)
    (hedge : edge = -2 * t ∨ edge = 2 * t) :
    Tendsto (chainDOS t) (𝓝[Ioo (-2 * t) (2 * t)] edge) atTop := by
  let D := fun E : ℝ => Real.pi * Real.sqrt (4 * t ^ 2 - E ^ 2)
  have hcont : Continuous D := by unfold D; fun_prop
  have hzero : D edge = 0 := by
    have hsq : 4 * t ^ 2 - edge ^ 2 = 0 := by rcases hedge with rfl | rfl <;> ring
    simp [D, hsq]
  have hnear : Tendsto D (𝓝[Ioo (-2 * t) (2 * t)] edge) (𝓝 (0 : ℝ)) :=
    hzero ▸ hcont.continuousAt.continuousWithinAt
  have hpos : ∀ᶠ E in 𝓝[Ioo (-2 * t) (2 * t)] edge, D E ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with E hE
    have hsq : 0 < 4 * t ^ 2 - E ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hE.2) (sub_pos.mpr hE.1)]
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hsq)
  change Tendsto (fun E => 1 / D E) _ _
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hnear, hpos⟩)

end Coelestis.SolidElectronic
