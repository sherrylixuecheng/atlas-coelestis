import Coelestis.SoftMatter.OnsagerGlobalThreshold
import Coelestis.SoftMatter.OnsagerWeakCompactness

/-!
# PS-89 · Gain separation from a local isotropic stability bound

An entropy lower bound in terms of squared distance prevents favorable
competitors from having vanishing interaction gain when a supplied local
stability bound excludes a fixed neighborhood of isotropy. The resulting
positive gain floor gives threshold attainment if the corresponding gain
sublevel is compact and the entropy-to-gain ratio is lower semicontinuous.
For finite-entropy densities, the existing entropy control gives this floor
in L¹. Their matching probability measures lie in a weakly compact sublevel
of the continuous entropy tests. This argument uses a local stability input
and makes no general claim about a physical two-concentration transition.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.SoftMatter

/-- Local stability at the comparison coupling and quadratic entropy control
give strict distance and gain floors for any competitor winning below it. -/
theorem onsager_gain_floor_of_local_stability {A : Type*} (entropy gain deviation : A → ℝ)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hSquare : ∀ x, deviation x ^ 2 ≤ 4 * entropy x)
    (hLocal : ∀ x, deviation x ≤ δ → C * gain x ≤ entropy x)
    (x : A) (c : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C)
    (hBetter : entropy x < c * gain x) : δ < deviation x ∧ δ ^ 2 / (4 * C) < gain x := by
  have hEntropy : 0 ≤ entropy x := by
    linarith only [hSquare x, sq_nonneg (deviation x)]
  have hGain : 0 < gain x :=
    lt_of_not_ge fun hg =>
      (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hc hg).trans hEntropy)) hBetter
  have hCap : entropy x < C * gain x :=
    hBetter.trans_le (mul_le_mul_of_nonneg_right hcC hGain.le)
  have hDist : δ < deviation x :=
    lt_of_not_ge fun hNear => (not_lt_of_ge (hLocal x hNear)) hCap
  refine ⟨hDist, (div_lt_iff₀ (by positivity : 0 < 4 * C)).mpr ?_⟩
  calc
    δ ^ 2 < deviation x ^ 2 := sq_lt_sq' (by linarith only [hDist, hδ]) hDist
    _ ≤ 4 * entropy x := hSquare x
    _ < 4 * (C * gain x) := mul_lt_mul_of_pos_left hCap (by norm_num)
    _ = gain x * (4 * C) := by ring

/-- Compactness and lower semicontinuity on the explicit positive-gain
sublevel give a positively separated threshold minimizer and identify the exact global
isotropic-minimality interval in the centered functional. -/
theorem onsager_coexistence_from_local_gain_separation {A : Type*} [TopologicalSpace A]
    (entropy gain deviation : A → ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hSquare : ∀ x, deviation x ^ 2 ≤ 4 * entropy x)
    (hLocal : ∀ x, deviation x ≤ δ → C * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < C * gain x) :
    let S := {x | δ ^ 2 / (4 * C) ≤ gain x ∧ entropy x ≤ C * gain x}
    IsCompact S → LowerSemicontinuousOn (fun x => entropy x / gain x) S →
    ∃ (threshold : ℝ) (y : A), 0 ≤ threshold ∧ threshold < C ∧
      δ < deviation y ∧ δ ^ 2 / (4 * C) < gain y ∧
      entropy y - threshold * gain y = 0 ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x, 0 ≤ entropy x - c * gain x) ↔ c ≤ threshold) := by
  let S := {x | δ ^ 2 / (4 * C) ≤ gain x ∧ entropy x ≤ C * gain x}
  change IsCompact S → LowerSemicontinuousOn (fun x => entropy x / gain x) S → _
  intro hCompact hRatio
  have hEntropy (x : A) : 0 ≤ entropy x := by
    linarith only [hSquare x, sq_nonneg (deviation x)]
  have hGain (x : A) (hx : x ∈ S) : 0 < gain x := (by positivity : 0 < δ ^ 2 / (4 * C)).trans_le hx.1
  have hOutside (x : A) (hx : x ∉ S) : C * gain x ≤ entropy x := by
    by_contra! h
    have hFloor := (onsager_gain_floor_of_local_stability entropy gain deviation C δ hC hδ
      hSquare hLocal x C hC.le le_rfl h).2
    exact hx ⟨hFloor.le, h.le⟩
  obtain ⟨threshold, y, hy, hZero, hLess, hTie, hAll, _⟩ :=
    onsager_coexistence_of_compact_gain entropy gain S C hEntropy hCompact hGain hRatio hOutside hBetter
  have hBetterY : entropy y < C * gain y :=
    (sub_eq_zero.mp hTie).trans_lt (mul_lt_mul_of_pos_right hLess (hGain y hy))
  obtain ⟨hDist, hFloor⟩ :=
    onsager_gain_floor_of_local_stability entropy gain deviation C δ hC hδ
      hSquare hLocal y C hC.le le_rfl hBetterY
  refine ⟨threshold, y, hZero, hLess, hDist, hFloor, hTie, fun c hc => ⟨?_, ?_⟩⟩
  · intro h
    apply le_of_not_gt
    intro hLt
    exact (not_lt_of_ge (sub_nonneg.mp (h y)))
      ((sub_eq_zero.mp hTie).trans_lt (mul_lt_mul_of_pos_right hLt (hGain y hy)))
  · intro h x
    apply sub_nonneg.mpr
    by_cases hx : 0 ≤ gain x
    · exact (mul_le_mul_of_nonneg_right h hx).trans (sub_nonneg.mp (hAll x))
    · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hx)).trans (hEntropy x)

/-- Favorable density competitors give members of a single weakly compact
positive-gain sublevel when their centered gain agrees with the pair gain of
their associated probability measure. Only the upper bound on dual entropy
tests by the actual density entropy is needed for this inclusion. -/
theorem onsager_favorable_densities_in_weak_gain_sublevel
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (K : C(X × X, ℝ)) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    let E := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      ∫ x, f.val x * Real.log (f.val x) - f.val x + 1 ∂μ.toMeasure
    let D := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      ∫ x, |f.val x - 1| ∂μ.toMeasure
    let G := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
      -(∫ z, K z * ((f.val z.1 - 1) * (f.val z.2 - 1)) ∂(μ.prod μ).toMeasure)
    let S := {ν | δ ^ 2 / (4 * C) ≤ onsagerWeakPairGain μ K ν ∧
      ∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ C * onsagerWeakPairGain μ K ν}
    (∀ f, D f ≤ δ → C * G f ≤ E f) →
    IsCompact S ∧ ∀ (f : OnsagerFiniteEntropyDensity μ.toMeasure) (ν : ProbabilityMeasure X),
      ν.toMeasure = μ.toMeasure.withDensity (fun x => ENNReal.ofReal (f.val x)) →
      G f = onsagerWeakPairGain μ K ν →
      ∀ c : ℝ, 0 ≤ c → c ≤ C → E f < c * G f → ν ∈ S := by
  dsimp only
  let E := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
    ∫ x, f.val x * Real.log (f.val x) - f.val x + 1 ∂μ.toMeasure
  let D := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
    ∫ x, |f.val x - 1| ∂μ.toMeasure
  let G := fun f : OnsagerFiniteEntropyDensity μ.toMeasure =>
    -(∫ z, K z * ((f.val z.1 - 1) * (f.val z.2 - 1)) ∂(μ.prod μ).toMeasure)
  intro hLocal
  refine ⟨onsager_weak_gain_sublevel_compact μ K _ C, ?_⟩
  intro f ν hDensity hG c hc hcC hBetter
  have hSquare (g : OnsagerFiniteEntropyDensity μ.toMeasure) : D g ^ 2 ≤ 4 * E g :=
    onsager_entropy_controls_l1 μ.toMeasure g.val g.property.1 g.property.2.1
      g.property.2.2.1 g.property.2.2.2
  have hFloor := (onsager_gain_floor_of_local_stability E G D C δ hC hδ
    hSquare hLocal f c hc hcC hBetter).2
  have hPos : 0 < G f := (by positivity : 0 < δ ^ 2 / (4 * C)).trans hFloor
  refine ⟨hFloor.le.trans_eq hG, fun φ => ?_⟩
  have hMeas : AEMeasurable (fun x => ENNReal.ofReal (f.val x)) μ.toMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable f.property.2.1.aemeasurable
  have hProd : Integrable (fun x => f.val x * φ x) μ.toMeasure :=
    f.property.2.1.mul_bdd φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm φ))
  have hExp : Integrable (fun x => Real.exp (φ x) - 1) μ.toMeasure :=
    ((Real.continuous_exp.comp φ.continuous).sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTest : onsagerWeakEntropyTest μ ν φ ≤ E f := by
    rw [onsagerWeakEntropyTest, hDensity, integral_withDensity_eq_integral_toReal_smul₀ hMeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (f.property.1 _), smul_eq_mul]
    rw [← integral_sub hProd hExp]
    apply integral_mono (hProd.sub hExp) f.property.2.2.2
    intro x
    change f.val x * φ x - (Real.exp (φ x) - 1) ≤ f.val x * Real.log (f.val x) - f.val x + 1
    by_cases hx : f.val x = 0
    · rw [hx]
      simp only [zero_mul, zero_sub, zero_add, sub_zero]
      linarith only [Real.exp_nonneg (φ x)]
    have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (φ x - Real.log (f.val x))) (f.property.1 x)
    rw [Real.exp_sub, Real.exp_log (lt_of_le_of_ne (f.property.1 x) (Ne.symm hx)),
      div_mul_cancel₀ _ hx] at h
    linarith only [h]
  exact (hTest.trans hBetter.le).trans
    ((mul_le_mul_of_nonneg_right hcC hPos.le).trans_eq (congrArg (C * ·) hG))

end Coelestis.SoftMatter
